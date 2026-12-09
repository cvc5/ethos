//! Memoization over arena-local handles. Every stored result is the result of
//! a completed pure evaluation on these exact arguments. Growing the arena
//! preserves that invariant; errors and unfinished evaluations are never stored.

use crate::Term;

#[derive(Copy, Clone)]
pub(crate) struct ProgramId(pub(crate) u32);

#[derive(Copy, Clone)]
pub(crate) enum TypeCacheKind {
    Eunoia,
    #[allow(dead_code)] // Signatures without SMT semantics only query EO types.
    Smt,
}

/// Cumulative counters for measuring memoization. Clearing caches resets them.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct CacheStats {
    pub type_hits: u64,
    pub type_misses: u64,
    pub program_hits: u64,
    pub program_misses: u64,
    pub type_entries: usize,
    pub program_entries: usize,
}

struct TypeEntry {
    eo: Option<Term>,
    smt: Option<Term>,
}

impl TypeEntry {
    fn empty() -> Self {
        Self {
            eo: None,
            smt: None,
        }
    }
}

struct ProgramEntry {
    program: ProgramId,
    /// The key's arguments are `keys[start..start + len]`.
    start: u32,
    len: u32,
    result: Term,
}

/// An open-addressed table. A slot holds the low 32 bits of its key's hash
/// and the entry index plus one; an index of zero is empty. A probe compares
/// the hashes first, then the keys in full, including program and arity.
/// The keys are kept in one vector, `keys`, rather than one per entry.
struct ProgramCache {
    entries: Vec<ProgramEntry>,
    /// The arguments of all keys, one after the other.
    keys: Vec<Term>,
    slots: Vec<(u32, u32)>,
    max_entries: usize,
}

impl ProgramCache {
    fn new(max_entries: usize) -> Self {
        Self {
            entries: Vec::new(),
            keys: Vec::new(),
            slots: Vec::new(),
            max_entries,
        }
    }

    #[inline(always)]
    fn hash(program: ProgramId, args: &[Term]) -> u64 {
        let mut hash = 0xcbf2_9ce4_8422_2325_u64 ^ u64::from(program.0);
        let mut i = 0;
        while i < args.len() {
            hash = (hash ^ u64::from(args[i].0)).wrapping_mul(0x100_0000_01b3);
            i += 1;
        }
        hash ^= args.len() as u64;
        hash = (hash ^ (hash >> 32)).wrapping_mul(0xd6e8_feb8_6659_fd93);
        hash ^ (hash >> 32)
    }

    #[inline(always)]
    fn matches(&self, entry: &ProgramEntry, program: ProgramId, args: &[Term]) -> bool {
        if entry.program.0 != program.0 || entry.len as usize != args.len() {
            return false;
        }
        let start = entry.start as usize;
        let key = &self.keys[start..start + args.len()];
        let mut i = 0;
        while i < args.len() {
            if key[i].0 != args[i].0 {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The table is nonempty, has a power-of-two length, and is at most half
    /// full, so probing always reaches an empty slot.
    #[inline(always)]
    fn find(&self, program: ProgramId, args: &[Term], hash: u64) -> usize {
        let mask = self.slots.len() - 1;
        // (the probe starts from the hash's low 32 bits, which the slots
        // keep, so that `grow` places an entry without hashing its key)
        let h = hash as u32;
        let mut slot = (h as usize) & mask;
        loop {
            let (sh, index) = self.slots[slot];
            if index == 0
                || (sh == h && self.matches(&self.entries[(index - 1) as usize], program, args))
            {
                return slot;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn get(&self, program: ProgramId, args: &[Term]) -> Option<Term> {
        if self.slots.is_empty() {
            return None;
        }
        let slot = self.find(program, args, Self::hash(program, args));
        let index = self.slots[slot].1;
        if index == 0 {
            None
        } else {
            Some(self.entries[(index - 1) as usize].result)
        }
    }

    fn grow(&mut self) -> bool {
        let size = if self.slots.is_empty() {
            16
        } else {
            let Some(size) = self.slots.len().checked_mul(2) else {
                return false;
            };
            size
        };
        let mut slots = vec![(0u32, 0u32); size];
        let mut i = 0;
        while i < self.slots.len() {
            let (h, index) = self.slots[i];
            if index != 0 {
                let mut slot = (h as usize) & (size - 1);
                while slots[slot].1 != 0 {
                    slot = (slot + 1) & (size - 1);
                }
                slots[slot] = (h, index);
            }
            i += 1;
        }
        self.slots = slots;
        true
    }

    fn insert(&mut self, program: ProgramId, args: &[Term], result: Term) {
        if self.entries.len() >= self.max_entries || self.entries.len() >= u32::MAX as usize {
            return;
        }
        // An entry's key, `keys[start..start + len]`, is within a `u32`.
        if args.len() > u32::MAX as usize || self.keys.len() > u32::MAX as usize - args.len() {
            return;
        }
        if self.entries.len() >= self.slots.len() / 2 && !self.grow() {
            return;
        }
        let hash = Self::hash(program, args);
        let slot = self.find(program, args, hash);
        if self.slots[slot].1 != 0 {
            return;
        }
        let start = self.keys.len() as u32;
        let mut i = 0;
        while i < args.len() {
            self.keys.push(args[i]);
            i += 1;
        }
        self.entries.push(ProgramEntry {
            program,
            start,
            len: args.len() as u32,
            result,
        });
        self.slots[slot] = (hash as u32, self.entries.len() as u32);
    }

    fn clear(&mut self) {
        self.entries = Vec::new();
        self.keys = Vec::new();
        let mut i = 0;
        while i < self.slots.len() {
            self.slots[i] = (0, 0);
            i += 1;
        }
    }
}

/// All evaluation caches live here. A type row is allocated with each arena
/// node, with distinct EO/SMT slots because these are different pure functions.
pub(crate) struct Caches {
    types: Vec<TypeEntry>,
    programs: ProgramCache,
    enabled: bool,
    stats: CacheStats,
}

impl Caches {
    pub(crate) fn new(program_limit: usize) -> Self {
        Self {
            types: vec![TypeEntry::empty()], // the initial Stuck handle
            programs: ProgramCache::new(program_limit),
            enabled: true,
            stats: CacheStats::default(),
        }
    }

    pub(crate) fn push_term(&mut self) {
        self.types.push(TypeEntry::empty());
    }

    pub(crate) fn stats(&self) -> CacheStats {
        let mut stats = self.stats;
        stats.program_entries = self.programs.entries.len();
        stats
    }

    pub(crate) fn set_enabled(&mut self, enabled: bool) {
        self.enabled = enabled;
    }

    pub(crate) fn clear(&mut self) {
        let mut i = 0;
        while i < self.types.len() {
            self.types[i] = TypeEntry::empty();
            i += 1;
        }
        self.programs.clear();
        self.stats = CacheStats::default();
    }

    pub(crate) fn type_get(&mut self, which: TypeCacheKind, term: Term) -> Option<Term> {
        if !self.enabled {
            return None;
        }
        let i = term.0 as usize;
        if i >= self.types.len() {
            return None;
        }
        let entry = &self.types[i];
        let result = match which {
            TypeCacheKind::Eunoia => entry.eo,
            TypeCacheKind::Smt => entry.smt,
        };
        if result.is_some() {
            self.stats.type_hits = self.stats.type_hits.saturating_add(1);
        } else {
            self.stats.type_misses = self.stats.type_misses.saturating_add(1);
        }
        result
    }

    pub(crate) fn type_insert(&mut self, which: TypeCacheKind, term: Term, result: Term) {
        if !self.enabled {
            return;
        }
        let Some(entry) = self.types.get_mut(term.0 as usize) else {
            return;
        };
        let slot = match which {
            TypeCacheKind::Eunoia => &mut entry.eo,
            TypeCacheKind::Smt => &mut entry.smt,
        };
        if slot.is_none() {
            self.stats.type_entries += 1;
        }
        *slot = Some(result);
    }

    pub(crate) fn program_get(&mut self, program: ProgramId, args: &[Term]) -> Option<Term> {
        if !self.enabled {
            return None;
        }
        let result = self.programs.get(program, args);
        if result.is_some() {
            self.stats.program_hits = self.stats.program_hits.saturating_add(1);
        } else {
            self.stats.program_misses = self.stats.program_misses.saturating_add(1);
        }
        result
    }

    pub(crate) fn program_insert(&mut self, program: ProgramId, args: &[Term], result: Term) {
        if self.enabled {
            self.programs.insert(program, args, result);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collisions_growth_program_ids_arity_and_stuck_results() {
        let mut table = ProgramCache::new(1000);
        // All these keys initially hash to slot zero, forcing collisions.
        let mut keys = Vec::new();
        let mut n = 0;
        while keys.len() < 100 {
            let args = [Term(n)];
            if ProgramCache::hash(ProgramId(1), &args) & 15 == 0 {
                keys.push(Term(n));
            }
            n += 1;
        }
        let mut i = 0;
        while i < keys.len() {
            table.insert(ProgramId(1), &[keys[i]], Term(i as u32));
            i += 1;
        }
        i = 0;
        while i < keys.len() {
            assert_eq!(table.get(ProgramId(1), &[keys[i]]), Some(Term(i as u32)));
            i += 1;
        }
        assert_eq!(table.get(ProgramId(2), &[keys[0]]), None);
        assert_eq!(table.get(ProgramId(1), &[keys[0], Term(0)]), None);
        table.insert(ProgramId(2), &[keys[0]], Term(500));
        assert_eq!(table.get(ProgramId(2), &[keys[0]]), Some(Term(500)));
        table.insert(ProgramId(1), &[], Term(0));
        assert_eq!(table.get(ProgramId(1), &[]), Some(Term(0)));
        table.clear();
        assert_eq!(table.get(ProgramId(1), &[keys[0]]), None);
        table.insert(ProgramId(1), &[keys[0]], Term(7));
        assert_eq!(table.get(ProgramId(1), &[keys[0]]), Some(Term(7)));
    }

    #[test]
    fn entries_are_found_again_across_each_grow() {
        let mut table = ProgramCache::new(100_000);
        let key = |i: u32| -> Vec<Term> { (0..=i % 4).map(|j| Term(i * 7 + j)).collect() };
        let mut grows = 0;
        let mut size = table.slots.len();
        for i in 0..5000u32 {
            table.insert(ProgramId(i % 3), &key(i), Term(i));
            if table.slots.len() != size {
                grows += 1;
                size = table.slots.len();
                // after each grow, every entry so far is found, and its
                // slot keeps its hash's low bits
                for j in 0..=i {
                    assert_eq!(table.get(ProgramId(j % 3), &key(j)), Some(Term(j)));
                }
                for &(h, index) in &table.slots {
                    if index != 0 {
                        let e = &table.entries[(index - 1) as usize];
                        let k = &table.keys[e.start as usize..(e.start + e.len) as usize];
                        assert_eq!(h, ProgramCache::hash(e.program, k) as u32);
                    }
                }
            }
        }
        assert!(grows >= 8, "{grows}");
        assert_eq!(table.entries.len(), 5000);
        assert_eq!(table.get(ProgramId(3), &key(1)), None);
    }

    #[test]
    fn bounded_optional_cache_and_type_domains() {
        let mut caches = Caches::new(1);
        caches.push_term();
        caches.type_insert(TypeCacheKind::Eunoia, Term(1), Term(0));
        assert_eq!(
            caches.type_get(TypeCacheKind::Eunoia, Term(1)),
            Some(Term(0))
        );
        assert_eq!(caches.type_get(TypeCacheKind::Smt, Term(1)), None);
        caches.type_insert(TypeCacheKind::Smt, Term(1), Term(1));
        assert_eq!(caches.type_get(TypeCacheKind::Smt, Term(1)), Some(Term(1)));
        caches.program_insert(ProgramId(1), &[Term(1)], Term(0));
        caches.program_insert(ProgramId(2), &[Term(1)], Term(1));
        assert_eq!(caches.program_get(ProgramId(1), &[Term(1)]), Some(Term(0)));
        assert_eq!(caches.program_get(ProgramId(2), &[Term(1)]), None);
        assert_eq!(caches.stats().program_entries, 1);
        caches.set_enabled(false);
        assert_eq!(caches.type_get(TypeCacheKind::Eunoia, Term(1)), None);
        assert_eq!(caches.program_get(ProgramId(1), &[Term(1)]), None);
        caches.set_enabled(true);
        caches.clear();
        assert_eq!(caches.stats(), CacheStats::default());
        assert_eq!(caches.type_get(TypeCacheKind::Eunoia, Term(1)), None);
        assert_eq!(caches.type_get(TypeCacheKind::Smt, Term(1)), None);
    }
}

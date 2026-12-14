//! The part of the runtime that works on text: the names of constructors
//! and operations, the reading of constants written as text, and the
//! printing of errors. It is for the program that builds the checker's
//! input and reports its result, and it is the one part of this crate that
//! is not meant to be translated for verification. The checking functions
//! take nothing from it. Its module `numtext` (`numtext.rs`) parses and
//! prints numbers (`num_malachite.rs` does it itself, with the feature
//! `malachite`).

#[path = "names.rs"]
mod names;
#[cfg(not(feature = "malachite"))]
#[path = "numtext.rs"]
mod numtext;

use crate::{
    BitVec, CHECKER_STACK_SIZE, CheckError, CheckResult, Constructor, EoString, Limits, Lit,
    MAX_CODE_POINT, Store, Term, TermData, Verdict,
};
use std::fmt::{self, Write};

impl CheckError {
    /// The name of the operation or constant of `UnsupportedNative`.
    pub fn unsupported_name(&self) -> Option<&'static str> {
        match self {
            CheckError::UnsupportedNative(name) => Some(native_text(*name)),
            _ => None,
        }
    }
}
impl fmt::Debug for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CheckError::InvalidHandle => f.write_str("InvalidHandle"),
            CheckError::InvalidConstructor => f.write_str("InvalidConstructor"),
            CheckError::InvalidNative => f.write_str("InvalidNative"),
            CheckError::UnsupportedNative(name) => {
                write!(f, "UnsupportedNative({:?})", native_text(*name))
            }
            CheckError::Limit => f.write_str("Limit"),
            CheckError::Worker => f.write_str("Worker"),
        }
    }
}
impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

/// The text a number stands for in `CheckError::UnsupportedNative` and
/// in the calls for native constants: the generator numbers the names and
/// constants it passes to the runtime.
fn native_text(code: u32) -> &'static str {
    names::NATIVE_TEXTS.get(code as usize).copied().unwrap_or("")
}

impl Store {
    pub fn is_named(&self, t: Term, name: &str) -> CheckResult<bool> {
        Ok(match self.view(t)? {
            TermData::Node(c, _) => c.name() == name,
            _ => false,
        })
    }
    pub fn named(&mut self, name: &str, args: &[Term]) -> CheckResult<Term> {
        let c = Constructor::from_name(name).ok_or(CheckError::InvalidConstructor)?;
        self.construct(c, args)
    }
}

// The checker's thread, and the entry points that start it.

/// Keep recursive rule code on a deliberately sized stack. Errors and worker
/// failures remain values. Resource limits are checked before recursive calls.
pub fn with_checker_stack<T: Send>(f: impl FnOnce() -> CheckResult<T> + Send) -> CheckResult<T> {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(CHECKER_STACK_SIZE)
            .spawn_scoped(scope, f)
            .map_err(|_| CheckError::Worker)?
            .join()
            .map_err(|_| CheckError::Worker)?
    })
}

impl Store {
    /// Check the entire proof state machine, including typing, assumptions,
    /// step-pop, premise lookup and the final closed refutation test.
    pub fn check_refutation(&mut self, assumptions: Term, commands: Term) -> CheckResult<bool> {
        with_checker_stack(|| self.check_refutation_inner(assumptions, commands))
    }
    /// The verdict on a proof: `check_refutation` and Logos's translation
    /// side conditions.
    pub fn check_proof(&mut self, assumptions: Term, commands: Term) -> CheckResult<Verdict> {
        with_checker_stack(|| self.check_proof_inner(assumptions, commands))
    }
}

impl Limits {
    /// Whether the number written `s` in `base` (2, 10 or 16, after an
    /// optional sign) surely has more binary digits than `bits`, so that
    /// the store would refuse it: from its number of digits, leading zeros
    /// aside. A program that reads numbers from untrusted text asks this
    /// before `Integer::parse`, whose time is quadratic in the length.
    pub fn digits_past_bits(&self, s: &str, base: u8) -> bool {
        let digits = s.trim_start_matches(['-', '+']).trim_start_matches('0');
        // a number of `n > 0` digits is at least `base^(n - 1)`, which has
        // more than `(n - 1) * log2(base)` binary digits: in tenths of a
        // digit, `log2(10) > 3.3`
        let tenths: u64 = match base {
            2 => 10,
            16 => 40,
            _ => 33,
        };
        match (digits.len() as u64).checked_sub(1) {
            None => false,
            Some(n) => n.saturating_mul(tenths) / 10 + 1 > self.bits,
        }
    }
}

// A handle as a key of the hash maps of the program that builds the
// checker's input.
impl std::hash::Hash for Term {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u32(self.0);
    }
}

// Strings, bit-vectors and literals as text.

fn is_hex_digit(c: char) -> bool {
    c.is_ascii_hexdigit()
}

/// Characters outside printable ASCII are dropped, as in Ethos, whose
/// `addCharToInternal` builds an error message for them and then discards it.
fn add_char(c: char, out: &mut Vec<u32>) {
    let code = u32::from(c);
    if (32..=127).contains(&code) {
        out.push(code);
    }
}

/// The most hexadecimal digits of an escape sequence in braces: five, as in
/// SMT-LIB, or six if that many are needed for [`MAX_CODE_POINT`].
const MAX_ESCAPE_DIGITS: usize = if MAX_CODE_POINT > 0xF_FFFF { 6 } else { 5 };

impl EoString {
    /// Converts text to a string. With `use_escapes`, the SMT-LIB escape
    /// sequences `폒d1d0` and `\u{d0}` to `\u{d4d3d2d1d0}` denote single
    /// code points, as does `\u{d5d4d3d2d1d0}` if [`MAX_CODE_POINT`] has six
    /// hexadecimal digits; malformed sequences, and those above
    /// [`MAX_CODE_POINT`], are kept verbatim.
    pub fn parse(s: &str, use_escapes: bool) -> EoString {
        let chars: Vec<char> = s.chars().collect();
        let mut out = Vec::with_capacity(chars.len());
        let mut i = 0;
        while i < chars.len() {
            let mut si = chars[i];
            if si != '\\' || !use_escapes {
                add_char(si, &mut out);
                i += 1;
                continue;
            }
            // The characters read so far, in case this is not an escape.
            let mut non_esc = Vec::new();
            add_char(si, &mut non_esc);
            i += 1;
            let mut is_escape = true;
            let mut hex = String::new();
            if i >= chars.len() || chars[i] != 'u' {
                is_escape = false;
            } else {
                add_char(chars[i], &mut non_esc);
                i += 1;
                let mut is_start = true;
                let mut is_end = false;
                let mut has_brace = false;
                while i < chars.len() {
                    si = chars[i];
                    if is_start {
                        is_start = false;
                        if si == '{' {
                            has_brace = true;
                            add_char(si, &mut non_esc);
                            i += 1;
                            continue;
                        }
                    } else if si == '}' {
                        // only ends an escape opened by a brace, with a digit
                        is_escape = has_brace && !hex.is_empty();
                        is_end = true;
                        add_char(si, &mut non_esc);
                        i += 1;
                        break;
                    }
                    if !is_hex_digit(si) {
                        is_escape = false;
                        break;
                    }
                    hex.push(si);
                    add_char(si, &mut non_esc);
                    i += 1;
                    if !has_brace && hex.len() == 4 {
                        is_end = true;
                        break;
                    } else if has_brace && hex.len() > MAX_ESCAPE_DIGITS {
                        is_escape = false;
                        break;
                    }
                }
                if !is_end {
                    is_escape = false;
                }
            }
            if is_escape {
                match u32::from_str_radix(&hex, 16) {
                    Ok(val) if val <= MAX_CODE_POINT => out.push(val),
                    _ => is_escape = false,
                }
            }
            if !is_escape {
                out.extend_from_slice(&non_esc);
            }
        }
        EoString::from_code_points(out)
    }
}

impl fmt::Display for EoString {
    /// Printable ASCII is printed as is, except the backslash; everything
    /// else is printed as `\u{<hex>}`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for &c in self.code_points() {
            if (32..=126).contains(&c) && c != u32::from(b'\\') {
                f.write_char(char::from_u32(c).unwrap_or('?'))?;
            } else {
                write!(f, "\\u{{{c:x}}}")?;
            }
        }
        Ok(())
    }
}

impl BitVec {
    /// Parses a string of binary (base 2) or hexadecimal (base 16) digits;
    /// the width follows from the number of digits. (For the tests here and
    /// in lit.rs: the compiled checker reads no bit-vector from text.)
    #[cfg(test)]
    pub fn parse(num: &str, base: u8) -> Option<BitVec> {
        let value = crate::Integer::parse(num, base)?;
        let digits = u32::try_from(num.len()).ok()?;
        let size = if base == 16 {
            digits.checked_mul(4)?
        } else {
            digits
        };
        Some(BitVec { size, value })
    }

    /// The digits in `base`. Binary and hexadecimal output is padded to the
    /// number of digits the width asks for, so that `#x0f` and `#x00f`
    /// print differently.
    pub fn to_string_base(&self, base: u8) -> String {
        let s = self.value.to_string_base(base);
        let ndigits = match base {
            2 => self.size as usize,
            // in Ethos's 32-bit arithmetic
            16 => (self.size.wrapping_add(3) / 4) as usize,
            _ => 0,
        };
        if ndigits > s.len() {
            let mut out = "0".repeat(ndigits - s.len());
            out.push_str(&s);
            out
        } else if self.size == 0 {
            String::new()
        } else {
            s
        }
    }
}

impl fmt::Display for Lit {
    /// The text of the literal without any decoration: no `#b` prefix and no
    /// quotes. This is `Literal::toString` in Ethos.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Lit::Boolean(b) => f.write_str(if *b { "true" } else { "false" }),
            Lit::Numeral(i) => write!(f, "{i}"),
            Lit::Decimal(r) | Lit::Rational(r) => write!(f, "{r}"),
            Lit::Hex(b) => f.write_str(&b.to_string_base(16)),
            Lit::Binary(b) => f.write_str(&b.to_string_base(2)),
            Lit::Str(s) => write!(f, "{s}"),
        }
    }
}

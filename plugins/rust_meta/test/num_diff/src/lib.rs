//! A differential test of the runtime's `num.rs` (and `numtext.rs`, the
//! text of numbers) against `num_malachite.rs`, the `num.rs` the runtime
//! had when it computed with malachite (the feature `malachite` of the
//! checker). Every operation of the API is run on
//! edge cases and on random operands, negative ones included, and the
//! results must be the same numbers. The test also checks the
//! representation itself: the limbs of a number are the bijective digits
//! that the module's documentation describes, which this file computes with
//! malachite, independently of the conversions of `num.rs`.
//!
//!   cargo test --release --locked

#![allow(dead_code)]

#[path = "../../../runtime/num.rs"]
mod num;
#[path = "../../../runtime/numtext.rs"]
mod numtext;
#[path = "../../../runtime/num_malachite.rs"]
mod reference;

#[cfg(test)]
mod tests {
    use crate::num::{self, Integer, Limbs, Rational};
    use crate::reference as r;
    use malachite_base::num::basic::traits::{One, Zero};
    use malachite_base::num::conversion::traits::ExactFrom;
    use malachite_base::num::logic::traits::SignificantBits;
    use malachite_nz::integer::Integer as MInt;
    use malachite_nz::natural::Natural;
    use malachite_q::Rational as MRat;

    /// xorshift64*: a small deterministic generator.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
        fn limb(&mut self) -> u32 {
            match self.below(8) {
                0 => 0,
                1 => 1,
                2 => u32::MAX,
                3 => 1 << 31,
                4 => (1 << 31) - 1,
                _ => self.next() as u32,
            }
        }
        /// A number of `0..=max` limbs, either sign.
        fn int(&mut self, max: u64) -> MInt {
            let n = self.below(max + 1);
            let mut v = Natural::ZERO;
            for _ in 0..n {
                v = (v << 32u64) + Natural::from(self.limb());
            }
            let v = MInt::from(v);
            if self.below(2) == 0 { -v } else { v }
        }
        /// Mostly small sizes, sometimes many limbs.
        fn operand(&mut self) -> MInt {
            match self.below(10) {
                0 => self.int(40),
                1 | 2 => self.int(6),
                _ => self.int(3),
            }
        }
    }

    fn two_pow(k: u64) -> MInt {
        MInt::ONE << k
    }

    /// The edge cases: 0, ±1, ±2, ±(2^32 ± 1), ±2^32, ±2^31, ±(2^64 ± 1),
    /// ±2^64, ±2^127 (± 1), ±2^128 and numbers of many limbs.
    fn edges() -> Vec<MInt> {
        let mut base = vec![MInt::ZERO, MInt::ONE, MInt::from(2u32)];
        for k in [31u64, 32, 33, 63, 64, 65, 96, 127, 128, 160, 1000] {
            let p = two_pow(k);
            base.push(&p - MInt::ONE);
            base.push(p.clone());
            base.push(&p + MInt::ONE);
        }
        base.push(MInt::from(3u32).pow_ref(200));
        base.push(MInt::from(u64::MAX) * MInt::from(u64::MAX) * MInt::from(u64::MAX));
        let mut all = Vec::new();
        for v in base {
            all.push(-v.clone());
            all.push(v);
        }
        all
    }

    trait PowRef {
        fn pow_ref(&self, e: u64) -> MInt;
    }
    impl PowRef for MInt {
        fn pow_ref(&self, e: u64) -> MInt {
            use malachite_base::num::arithmetic::traits::Pow;
            self.pow(e)
        }
    }

    // Conversions, independent of those of num.rs.

    /// The limbs of a list, least significant first.
    fn limbs_of(a: &Limbs) -> Vec<u32> {
        let mut out = Vec::new();
        let mut cur = a;
        while let Limbs::Cons(d, rest) = cur {
            out.push(*d);
            cur = rest;
        }
        out
    }

    fn list(ds: &[u32]) -> Limbs {
        let mut l = Limbs::Nil;
        for d in ds.iter().rev() {
            l = num::cons(*d, l);
        }
        l
    }

    /// The bijective digits of `n`.
    fn bij_digits(n: &Natural) -> Vec<u32> {
        let mut n = n.clone();
        let mut out = Vec::new();
        while n != 0u32 {
            n -= Natural::ONE;
            out.push(u32::exact_from(&(&n % Natural::from(1u64 << 32))));
            n >>= 32u64;
        }
        out
    }

    /// The number a value of `num.rs` stands for, read from its fields.
    fn to_m(a: &Integer) -> MInt {
        let mut v = Natural::ZERO;
        for d in limbs_of(&a.mag).iter().rev() {
            v = (v << 32u64) + Natural::from(*d) + Natural::ONE;
        }
        let v = MInt::from(v);
        if a.negative { -v - MInt::ONE } else { v }
    }

    /// The value of `num.rs` for a number, built as `num.rs` builds it (from
    /// the ordinary limbs of its absolute value), and checked against the
    /// bijective digits computed here.
    fn of_m(x: &MInt) -> Integer {
        let abs = x.unsigned_abs_ref();
        let mut ds = Vec::new();
        for l in abs.to_limbs_asc() {
            ds.push(l as u32);
            ds.push((l >> 32) as u32);
        }
        let a = num::int_of_abs(*x < 0, &list(&ds));
        let n = if *x < 0 {
            abs - Natural::ONE
        } else {
            abs.clone()
        };
        assert_eq!(limbs_of(&a.mag), bij_digits(&n), "the limbs of {x}");
        assert_eq!(a.negative, *x < 0);
        assert_eq!(&to_m(&a), x);
        a
    }

    fn ref_of(x: &MInt) -> r::Integer {
        r::Integer(x.clone())
    }

    fn check(label: &str, ours: &Integer, theirs: &r::Integer) {
        assert_eq!(to_m(ours), theirs.0, "{label}");
    }

    fn rat_m(q: &Rational) -> MRat {
        MRat::from_integers(to_m(&q.numer), to_m(&q.denom))
    }

    fn check_rat(label: &str, ours: &Rational, theirs: &r::Rational) {
        // In lowest terms with a positive denominator, as the fields.
        assert_eq!(rat_m(ours), theirs.0, "{label}");
        assert_eq!(
            to_m(&ours.numer),
            to_m(&ours.numerator()),
            "{label}: lowest terms"
        );
        assert_eq!(
            to_m(&ours.denom),
            to_m(&ours.denominator()),
            "{label}: lowest terms"
        );
        check(
            &format!("{label}: numerator"),
            &ours.numerator(),
            &theirs.numerator(),
        );
        check(
            &format!("{label}: denominator"),
            &ours.denominator(),
            &theirs.denominator(),
        );
        assert_eq!(ours.to_string(), theirs.to_string(), "{label}: text");
        assert_eq!(ours.bits(), theirs.bits(), "{label}: bits");
    }

    /// Runs every binary and unary operation on `x` and `y`.
    fn integer_pair(x: &MInt, y: &MInt, rng: &mut Rng) {
        let (a, b) = (of_m(x), of_m(y));
        let (ra, rb) = (ref_of(x), ref_of(y));
        let l = format!("{x} {y}");
        check(&format!("add {l}"), &a.add(&b), &ra.add(&rb));
        check(&format!("mul {l}"), &a.mul(&b), &ra.mul(&rb));
        check(&format!("or {l}"), &a.bitwise_or(&b), &ra.bitwise_or(&rb));
        check(
            &format!("and {l}"),
            &a.bitwise_and(&b),
            &ra.bitwise_and(&rb),
        );
        check(
            &format!("xor {l}"),
            &a.bitwise_xor(&b),
            &ra.bitwise_xor(&rb),
        );
        assert_eq!(a.cmp(&b), x.cmp(y), "cmp {l}");
        assert_eq!(a.partial_cmp(&b), Some(x.cmp(y)), "partial_cmp {l}");
        assert_eq!(a == b, x == y, "eq {l}");
        // Equal numbers made in two ways are equal values with equal hashes.
        let c = a.add(&b).add(&b.neg());
        assert!(c == a && c.hash_code() == a.hash_code(), "hash {l}");
        if *y != 0 {
            let (q, rem) = a.euclidean_qr(&b);
            let (rq, rrem) = ra.euclidean_qr(&rb);
            check(&format!("euclidean q {l}"), &q, &rq);
            check(&format!("euclidean r {l}"), &rem, &rrem);
            check(
                &format!("floor q {l}"),
                &a.floor_div_quotient(&b),
                &ra.floor_div_quotient(&rb),
            );
            check(
                &format!("floor r {l}"),
                &a.floor_div_remainder(&b),
                &ra.floor_div_remainder(&rb),
            );
            let qo = Rational::from_integers(&a, &b).unwrap();
            let qt = r::Rational::from_integers(&ra, &rb).unwrap();
            check_rat(&format!("from_integers {l}"), &qo, &qt);
        } else {
            assert!(Rational::from_integers(&a, &b).is_none());
        }
        let _ = rng;
    }

    fn integer_single(x: &MInt, rng: &mut Rng) {
        let a = of_m(x);
        let ra = ref_of(x);
        let l = format!("{x}");
        check(&format!("neg {l}"), &a.neg(), &ra.neg());
        check(&format!("not {l}"), &a.bitwise_not(), &ra.bitwise_not());
        assert_eq!(a.sgn(), ra.sgn(), "sgn {l}");
        assert_eq!(a.fits_u32(), ra.fits_u32(), "fits_u32 {l}");
        assert_eq!(a.to_u32(), ra.to_u32(), "to_u32 {l}");
        assert_eq!(a.bits(), ra.bits(), "bits {l}");
        for base in [2u8, 10, 16] {
            let text = a.to_string_base(base);
            assert_eq!(text, ra.to_string_base(base), "text in base {base} of {l}");
            check(
                &format!("parse {text}"),
                &Integer::parse(&text, base).unwrap(),
                &ra,
            );
        }
        assert_eq!(a.to_string(), ra.to_string());
        let big = x.unsigned_abs_ref().significant_bits() > 96;
        let exps: Vec<u32> = if big {
            vec![0, 1, 2, 3]
        } else {
            (0..=12).chain([31, 32, 33, 40]).collect()
        };
        for e in exps {
            check(&format!("pow {l} {e}"), &a.pow(e), &ra.pow(e));
        }
        for _ in 0..4 {
            let k = rng.below(200) as u32;
            check(
                &format!("shl {l} {k}"),
                &a.multiply_by_pow2(k),
                &ra.multiply_by_pow2(k),
            );
            check(
                &format!("mod2 {l} {k}"),
                &a.mod_by_pow2(k),
                &ra.mod_by_pow2(k),
            );
            let (c, lo) = (rng.below(100) as u32, rng.below(200) as u32);
            check(
                &format!("extract {l} {c} {lo}"),
                &a.extract_bit_range(c, lo),
                &ra.extract_bit_range(c, lo),
            );
            let (s, m) = (rng.below(100) as u32, rng.below(100) as u32);
            check(
                &format!("one_extend {l} {s} {m}"),
                &a.one_extend(s, m),
                &ra.one_extend(s, m),
            );
        }
        for k in [0u32, 1, 31, 32, 33, 63, 64, 65, 128] {
            check(
                &format!("mod2 {l} {k}"),
                &a.mod_by_pow2(k),
                &ra.mod_by_pow2(k),
            );
        }
        let q = Rational::from_integer(&a);
        check_rat(
            &format!("from_integer {l}"),
            &q,
            &r::Rational::from_integer(&ra),
        );
    }

    #[test]
    fn integers_on_edge_cases() {
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let edges = edges();
        for x in &edges {
            integer_single(x, &mut rng);
            for y in &edges {
                integer_pair(x, y, &mut rng);
            }
        }
    }

    #[test]
    fn integers_at_random() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for _ in 0..20_000 {
            let x = rng.operand();
            let y = rng.operand();
            integer_pair(&x, &y, &mut rng);
            integer_single(&x, &mut rng);
        }
    }

    /// Long division: divisors of many limbs, and quotients near a limb.
    #[test]
    fn long_division() {
        let mut rng = Rng(0x0bad_cafe_dead_beef);
        for _ in 0..20_000 {
            let y = rng.int(5);
            if y == 0 {
                continue;
            }
            let q = rng.int(4);
            let rem = rng.int(1);
            let x = &y * &q + rem;
            integer_pair(&x, &y, &mut rng);
        }
    }

    /// The number an ordinary list stands for.
    fn nat_val(a: &Limbs) -> Natural {
        let mut v = Natural::ZERO;
        for d in limbs_of(a).iter().rev() {
            v = (v << 32u64) + Natural::from(*d);
        }
        v
    }

    /// The ordinary limbs of `|x|`, and `extra` zero limbs after them.
    fn abs_list(x: &MInt, extra: u64) -> Limbs {
        let mut ds = Vec::new();
        for l in x.unsigned_abs_ref().to_limbs_asc() {
            ds.push(l as u32);
            ds.push((l >> 32) as u32);
        }
        while ds.last() == Some(&0) {
            ds.pop();
        }
        for _ in 0..extra {
            ds.push(0);
        }
        list(&ds)
    }

    /// The gcd (the binary one past `2^64`), by `nat_gcd` itself, on lists
    /// with zero limbs at the end too, and through `from_integers`: common
    /// factors of two of whole limbs and of bits, consecutive Fibonacci
    /// numbers (Euclid's worst case), multiples of a common factor, equal
    /// numbers and zero.
    #[test]
    fn gcd_of_long_numbers() {
        use malachite_base::num::arithmetic::traits::Gcd;
        let mut rng = Rng(0x0067_cd00);
        let mut pairs: Vec<(MInt, MInt)> = Vec::new();
        let (mut f0, mut f1) = (MInt::ZERO, MInt::ONE);
        for i in 0..3000 {
            let f2 = &f0 + &f1;
            f0 = f1;
            f1 = f2;
            if i % 250 == 0 {
                pairs.push((f0.clone(), f1.clone()));
                pairs.push((&f0 << 100u64, &f1 << 37u64));
            }
        }
        for _ in 0..3000 {
            let g = rng.int(3);
            let a = (&g * rng.int(4)) << rng.below(200);
            let b = (&g * rng.int(4)) << rng.below(200);
            pairs.push((a, b));
        }
        let big = two_pow(300) + MInt::ONE;
        pairs.push((big.clone(), big.clone()));
        pairs.push((big.clone(), MInt::ZERO));
        pairs.push((two_pow(1000), two_pow(999)));
        for (a, b) in pairs {
            for (x, y) in [(&a, &b), (&b, &a)] {
                let want = x.unsigned_abs_ref().gcd(y.unsigned_abs_ref());
                for extra in [0, 2] {
                    let g = num::nat_gcd(&abs_list(x, extra), &abs_list(y, 1));
                    assert_eq!(nat_val(&g), want, "gcd {x} {y}");
                    assert_ne!(limbs_of(&g).last(), Some(&0), "gcd {x} {y}: trimmed");
                }
                if *y != 0 {
                    let ours = Rational::from_integers(&of_m(x), &of_m(y)).unwrap();
                    let theirs = r::Rational::from_integers(&ref_of(x), &ref_of(y)).unwrap();
                    check_rat(&format!("{x}/{y}"), &ours, &theirs);
                }
            }
        }
    }

    #[test]
    fn conversions() {
        let mut rng = Rng(42);
        for v in [0u32, 1, 2, u32::MAX - 1, u32::MAX] {
            check(
                &format!("from u32 {v}"),
                &Integer::from(v),
                &r::Integer::from(v),
            );
        }
        for v in [
            0u64,
            1,
            u64::from(u32::MAX),
            1 << 32,
            u64::MAX - 1,
            u64::MAX,
        ] {
            check(
                &format!("from u64 {v}"),
                &Integer::from(v),
                &r::Integer::from(v),
            );
            let v = v as usize;
            check(
                &format!("from usize {v}"),
                &Integer::from(v),
                &r::Integer::from(v),
            );
        }
        for _ in 0..10_000 {
            let v = rng.next();
            check("from u64", &Integer::from(v), &r::Integer::from(v));
            let w = v as u32;
            check("from u32", &Integer::from(w), &r::Integer::from(w));
        }
        assert!(Integer::zero() == of_m(&MInt::ZERO));
        assert!(Integer::one() == of_m(&MInt::ONE));
    }

    /// Strings of digits, signs, letters and spaces, parsed by both.
    #[test]
    fn parsing() {
        let mut rng = Rng(7);
        let alphabet: Vec<char> = "-+0123456789abcdefABCDEFgxz /".chars().collect();
        for _ in 0..100_000 {
            let n = rng.below(14) as usize;
            let s: String = (0..n)
                .map(|_| alphabet[rng.below(alphabet.len() as u64) as usize])
                .collect();
            for base in [2u8, 10, 16] {
                match (Integer::parse(&s, base), r::Integer::parse(&s, base)) {
                    (Some(a), Some(b)) => check(&format!("parse {s:?} {base}"), &a, &b),
                    (None, None) => {}
                    (a, b) => panic!(
                        "parse {s:?} in base {base}: {:?} and {:?}",
                        a.map(|v| v.to_string()),
                        b.map(|v| v.to_string())
                    ),
                }
            }
            match (Rational::parse(&s), r::Rational::parse(&s)) {
                (Some(a), Some(b)) => check_rat(&format!("parse {s:?}"), &a, &b),
                (None, None) => {}
                (a, b) => panic!(
                    "parse {s:?}: {:?} and {:?}",
                    a.map(|v| v.to_string()),
                    b.map(|v| v.to_string())
                ),
            }
        }
        // Long literals.
        for digits in [30usize, 300, 3000] {
            let s: String = (0..digits)
                .map(|i| char::from(b'0' + ((i * 7 + 3) % 10) as u8))
                .collect();
            for t in [s.clone(), format!("-{s}")] {
                check(
                    "long literal",
                    &Integer::parse(&t, 10).unwrap(),
                    &r::Integer::parse(&t, 10).unwrap(),
                );
                assert_eq!(
                    Integer::parse(&t, 10).unwrap().to_string(),
                    r::Integer::parse(&t, 10).unwrap().to_string()
                );
            }
        }
    }

    /// A rational from fields that need not be in lowest terms (any sign,
    /// a zero denominator), as the proofs allow.
    fn raw_rat(n: &MInt, d: &MInt) -> (Rational, r::Rational) {
        let ours = Rational {
            numer: of_m(n),
            denom: of_m(d),
        };
        let theirs = if *d == 0 {
            r::Rational::from_integer(&r::Integer::zero())
        } else {
            r::Rational::from_integers(&ref_of(n), &ref_of(d)).unwrap()
        };
        (ours, theirs)
    }

    fn rational_ops(a: &Rational, ra: &r::Rational, b: &Rational, rb: &r::Rational, l: &str) {
        check(&format!("numerator {l}"), &a.numerator(), &ra.numerator());
        check(
            &format!("denominator {l}"),
            &a.denominator(),
            &ra.denominator(),
        );
        assert_eq!(a.sgn(), ra.sgn(), "sgn {l}");
        // the bits of the fields, which are those in lowest terms when the
        // fields are (as `check_rat` checks of every result), and no fewer
        // when they are not (but `n/0`, which stands for `0/1`)
        if a.denom.sgn() != 0 {
            assert!(a.bits() >= ra.bits(), "bits {l}");
        }
        check(&format!("floor {l}"), &a.floor(), &ra.floor());
        check_rat(&format!("neg {l}"), &a.neg(), &ra.neg());
        check_rat(&format!("add {l}"), &a.add(b), &ra.add(rb));
        check_rat(&format!("mul {l}"), &a.mul(b), &ra.mul(rb));
        if rb.sgn() != 0 {
            check_rat(&format!("div {l}"), &a.div(b), &ra.div(rb));
        }
        for e in [0u32, 1, 2, 3, 7] {
            check_rat(&format!("pow {l} {e}"), &a.pow(e), &ra.pow(e));
        }
        assert_eq!(a.cmp(b), ra.0.cmp(&rb.0), "order {l}");
    }

    #[test]
    fn rationals_at_random() {
        let mut rng = Rng(0x5eed);
        for i in 0..20_000 {
            let small = i % 4 != 0;
            let pick = |rng: &mut Rng| if small { rng.int(1) } else { rng.int(4) };
            let (n1, d1, n2, d2) = (
                pick(&mut rng),
                pick(&mut rng),
                pick(&mut rng),
                pick(&mut rng),
            );
            let (a, ra) = raw_rat(&n1, &d1);
            let (b, rb) = raw_rat(&n2, &d2);
            rational_ops(&a, &ra, &b, &rb, &format!("{n1}/{d1} {n2}/{d2}"));
            if d1 != 0 {
                let q = Rational::from_integers(&of_m(&n1), &of_m(&d1)).unwrap();
                let again = Rational::from_integers(&q.numerator(), &q.denominator()).unwrap();
                assert!(q == again && q.hash_code() == again.hash_code());
            }
        }
    }

    #[test]
    fn rationals_on_edge_cases() {
        let edges = edges();
        let small: Vec<MInt> = edges
            .iter()
            .filter(|x| x.unsigned_abs_ref().significant_bits() <= 130)
            .cloned()
            .collect();
        for n in &small {
            for d in &small {
                let (a, ra) = raw_rat(n, d);
                let (b, rb) = raw_rat(d, n);
                rational_ops(&a, &ra, &b, &rb, &format!("{n}/{d}"));
            }
        }
    }
}

//! Arbitrary-precision integers and rationals, on lists of 32-bit limbs.
//!
//! The API is that of `crates/pathos-term/src/num.rs` of pathos (as of its
//! commit acae6aa), without what the compiled checker does not use, with
//! `hash_code` added. Every operation computes what Ethos computes with GMP
//! in `util/integer.cpp` and `util/rational.h`, including rounding
//! directions. This file has no dependency: Charon and Aeneas translate it,
//! and the proofs of pathos are about what they write. It is written for
//! that rather than for speed: recursion over linked lists of limbs,
//! schoolbook multiplication, division bit by bit (by a single limb, with
//! the machine's division), the binary gcd; with the machine's division and
//! gcd on 64-bit words when the numbers are less than `2^64`. The text of numbers (parsing,
//! printing) is in `numtext.rs`, which is not translated.
//!
//! # Representation
//!
//! A [`Limbs`] list is a natural number written in base `2^32`, least
//! significant limb first, in one of two ways:
//!
//! * ordinary: `d0 :: ds` stands for `d0 + 2^32 * ds`, and the empty list
//!   for zero. Zero limbs at the end are allowed. The arithmetic (`nat_*`)
//!   works on these.
//! * bijective: `d0 :: ds` stands for `(d0 + 1) + 2^32 * ds`. Every natural
//!   number has exactly one such list.
//!
//! An [`Integer`] holds a bijective list `mag` and a sign: it stands for
//! `mag` when `negative` is false and for `-mag - 1` when it is true (Lean's
//! `Int.ofNat` and `Int.negSucc`). So every value of the type is the only
//! form of one integer: the derived `==` is equality of numbers, with no
//! invariant to keep.
//!
//! A [`Rational`] is a numerator and a denominator. The functions here make
//! them in lowest terms with a positive denominator, and every function that
//! reads one is right for any pair (`n/0` stands for zero, as in Lean).
//!
//! Every function ends and none panics, except division by zero where the
//! documentation says the divisor must not be zero.

use std::cmp::Ordering;

/// A list of 32-bit limbs, least significant first (see the module's text
/// for the two ways a list stands for a number).
#[derive(Clone, Eq)]
pub(crate) enum Limbs {
    Nil,
    Cons(u32, Box<Limbs>),
}

/// Equality of the lists, written out: the derived one compares the boxes
/// with `Box`'s `PartialEq`, which Aeneas has no model of.
impl PartialEq for Limbs {
    fn eq(&self, other: &Limbs) -> bool {
        limbs_eq(self, other)
    }
}

fn limbs_eq(a: &Limbs, b: &Limbs) -> bool {
    match a {
        Limbs::Nil => is_nil(b),
        Limbs::Cons(x, xs) => match b {
            Limbs::Nil => false,
            Limbs::Cons(y, ys) => *x == *y && limbs_eq(xs, ys),
        },
    }
}

pub(crate) fn cons(d: u32, rest: Limbs) -> Limbs {
    Limbs::Cons(d, Box::new(rest))
}

fn is_nil(a: &Limbs) -> bool {
    match a {
        Limbs::Nil => true,
        Limbs::Cons(_, _) => false,
    }
}

// Natural numbers as ordinary lists.

/// Whether `a` is zero.
pub(crate) fn nat_is_zero(a: &Limbs) -> bool {
    match a {
        Limbs::Nil => true,
        Limbs::Cons(d, rest) => {
            if *d == 0 {
                nat_is_zero(rest)
            } else {
                false
            }
        }
    }
}

/// `a` without its zero limbs at the end.
pub(crate) fn nat_trim(a: &Limbs) -> Limbs {
    match a {
        Limbs::Nil => Limbs::Nil,
        Limbs::Cons(d, rest) => {
            let t = nat_trim(rest);
            if *d == 0 && is_nil(&t) {
                Limbs::Nil
            } else {
                cons(*d, t)
            }
        }
    }
}

/// `a + b + carry`.
pub(crate) fn nat_add(a: &Limbs, b: &Limbs, carry: u32) -> Limbs {
    match a {
        Limbs::Nil => match b {
            Limbs::Nil => {
                if carry == 0 {
                    Limbs::Nil
                } else {
                    cons(carry, Limbs::Nil)
                }
            }
            Limbs::Cons(y, ys) => {
                let s = (*y as u64) + (carry as u64);
                cons(s as u32, nat_add(a, ys, (s >> 32) as u32))
            }
        },
        Limbs::Cons(x, xs) => {
            let (y, ys) = match b {
                Limbs::Nil => (0, b),
                Limbs::Cons(y, ys) => (*y, &**ys),
            };
            let s = (*x as u64) + (y as u64) + (carry as u64);
            cons(s as u32, nat_add(xs, ys, (s >> 32) as u32))
        }
    }
}

/// `a - b - borrow`, for `borrow` 0 or 1 and `a >= b + borrow`.
pub(crate) fn nat_sub(a: &Limbs, b: &Limbs, borrow: u32) -> Limbs {
    match a {
        Limbs::Nil => Limbs::Nil,
        Limbs::Cons(x, xs) => {
            let (y, ys) = match b {
                Limbs::Nil => (0, b),
                Limbs::Cons(y, ys) => (*y, &**ys),
            };
            let x = *x as u64;
            let need = (y as u64) + (borrow as u64);
            if x >= need {
                cons((x - need) as u32, nat_sub(xs, ys, 0))
            } else {
                cons((x + (1u64 << 32) - need) as u32, nat_sub(xs, ys, 1))
            }
        }
    }
}

/// The order of `a` and `b`.
pub(crate) fn nat_cmp(a: &Limbs, b: &Limbs) -> Ordering {
    match a {
        Limbs::Nil => {
            if nat_is_zero(b) {
                Ordering::Equal
            } else {
                Ordering::Less
            }
        }
        Limbs::Cons(x, xs) => match b {
            Limbs::Nil => {
                if nat_is_zero(a) {
                    Ordering::Equal
                } else {
                    Ordering::Greater
                }
            }
            Limbs::Cons(y, ys) => match nat_cmp(xs, ys) {
                Ordering::Equal => limb_cmp(*x, *y),
                order => order,
            },
        },
    }
}

/// Whether `a < b`.
pub(crate) fn nat_lt(a: &Limbs, b: &Limbs) -> bool {
    match nat_cmp(a, b) {
        Ordering::Less => true,
        Ordering::Equal | Ordering::Greater => false,
    }
}

fn limb_cmp(x: u32, y: u32) -> Ordering {
    if x < y {
        Ordering::Less
    } else if x == y {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

/// `a * y + carry`.
pub(crate) fn nat_mul_limb(a: &Limbs, y: u32, carry: u32) -> Limbs {
    match a {
        Limbs::Nil => {
            if carry == 0 {
                Limbs::Nil
            } else {
                cons(carry, Limbs::Nil)
            }
        }
        Limbs::Cons(x, xs) => {
            let t = (*x as u64) * (y as u64) + (carry as u64);
            cons(t as u32, nat_mul_limb(xs, y, (t >> 32) as u32))
        }
    }
}

/// `a * b`, by schoolbook multiplication.
pub(crate) fn nat_mul(a: &Limbs, b: &Limbs) -> Limbs {
    match a {
        Limbs::Nil => Limbs::Nil,
        Limbs::Cons(x, xs) => {
            let high = nat_mul(xs, b);
            nat_add(&nat_mul_limb(b, *x, 0), &cons(0, high), 0)
        }
    }
}

/// `a ^ e`, by squaring.
pub(crate) fn nat_pow(a: &Limbs, e: u32) -> Limbs {
    if e == 0 {
        cons(1, Limbs::Nil)
    } else {
        let h = nat_pow(a, e / 2);
        let h2 = nat_trim(&nat_mul(&h, &h));
        if e % 2 == 1 {
            nat_trim(&nat_mul(&h2, a))
        } else {
            h2
        }
    }
}

/// The quotient and the remainder of `a` divided by the limb `y`, which
/// must not be zero.
pub(crate) fn nat_divmod_limb(a: &Limbs, y: u32) -> (Limbs, u32) {
    match a {
        Limbs::Nil => (Limbs::Nil, 0),
        Limbs::Cons(x, xs) => {
            let (q, r) = nat_divmod_limb(xs, y);
            let t = (r as u64) * (1u64 << 32) + (*x as u64);
            (cons((t / (y as u64)) as u32, q), (t % (y as u64)) as u32)
        }
    }
}

/// A limb of a long division: for `n < 2^k * b`, the `q < 2^k` and the
/// `r < b` with `n = q * b + r`, found bit by bit from bit `k - 1` down
/// (and done once `n < b`), `q` added to `acc`.
fn nat_div_bits(n: Limbs, b: &Limbs, k: u32, acc: u32) -> (u32, Limbs) {
    if k == 0 || nat_lt(&n, b) {
        (acc, n)
    } else {
        let i = k - 1;
        let shifted = nat_mul_limb(b, 1u32 << i, 0);
        if nat_lt(&n, &shifted) {
            nat_div_bits(n, b, i, acc)
        } else {
            nat_div_bits(nat_sub(&n, &shifted, 0), b, i, acc + (1u32 << i))
        }
    }
}

/// Long division by `b`, which must not be zero: the quotient and the
/// remainder, a limb of the quotient at a time from the most significant.
fn nat_divmod_long(a: &Limbs, b: &Limbs) -> (Limbs, Limbs) {
    match a {
        Limbs::Nil => (Limbs::Nil, Limbs::Nil),
        Limbs::Cons(x, xs) => {
            let (q, r) = nat_divmod_long(xs, b);
            let (d, r2) = nat_div_bits(cons(*x, nat_trim(&r)), b, 32, 0);
            (cons(d, q), r2)
        }
    }
}

/// `a` when it is less than `2^32`, with no allocation.
fn nat_limb(a: &Limbs) -> Option<u32> {
    match a {
        Limbs::Nil => Some(0),
        Limbs::Cons(d, rest) => {
            if nat_is_zero(rest) {
                Some(*d)
            } else {
                None
            }
        }
    }
}

/// `a` when it is less than `2^64`, with no allocation.
fn nat_word(a: &Limbs) -> Option<u64> {
    match a {
        Limbs::Nil => Some(0),
        Limbs::Cons(d, rest) => match nat_limb(rest) {
            Some(h) => Some((h as u64) * (1u64 << 32) + (*d as u64)),
            None => None,
        },
    }
}

/// The list of `v`, without zero limbs.
fn word_list(v: u64) -> Limbs {
    let hi = (v / (1u64 << 32)) as u32;
    let lo = (v % (1u64 << 32)) as u32;
    if hi != 0 {
        cons(lo, cons(hi, Limbs::Nil))
    } else if lo != 0 {
        cons(lo, Limbs::Nil)
    } else {
        Limbs::Nil
    }
}

/// The greatest common divisor of two words, by Euclid's algorithm.
fn word_gcd(x: u64, y: u64) -> u64 {
    if y == 0 {
        x
    } else {
        word_gcd(y, x % y)
    }
}

/// The greatest common divisor of two limbs, by Euclid's algorithm.
fn limb_gcd(x: u32, y: u32) -> u32 {
    if y == 0 {
        x
    } else {
        limb_gcd(y, x % y)
    }
}

/// The quotient and the remainder of the word `x` divided by the word
/// `y`, which must not be zero.
fn word_divmod(x: u64, y: u64) -> (Limbs, Limbs) {
    (word_list(x / y), word_list(x % y))
}

/// `nat_divmod` on words, when `a` and `b` are less than `2^64` and `b` is
/// not zero; else `None`.
fn small_divmod(a: &Limbs, b: &Limbs) -> Option<(Limbs, Limbs)> {
    match nat_word(b) {
        Some(y) => {
            if y == 0 {
                None
            } else {
                match nat_word(a) {
                    Some(x) => Some(word_divmod(x, y)),
                    None => None,
                }
            }
        }
        None => None,
    }
}

/// The quotient and the remainder of `a` divided by `b`, which must not be
/// zero: by the machine's division when `a` and `b` are less than `2^64`
/// or `b` is one limb.
pub(crate) fn nat_divmod(a: &Limbs, b: &Limbs) -> (Limbs, Limbs) {
    match small_divmod(a, b) {
        Some(p) => p,
        None => {
            let bt = nat_trim(b);
            match &bt {
                Limbs::Cons(y, ys) => {
                    if is_nil(ys) {
                        let (q, r) = nat_divmod_limb(a, *y);
                        (q, cons(r, Limbs::Nil))
                    } else {
                        nat_divmod_long(a, &bt)
                    }
                }
                Limbs::Nil => nat_divmod_long(a, &bt),
            }
        }
    }
}

/// `nat_gcd` on words, when `a` and `b` are less than `2^64`; else `None`.
fn small_gcd(a: &Limbs, b: &Limbs) -> Option<Limbs> {
    match nat_word(a) {
        Some(x) => match nat_word(b) {
            Some(y) => Some(word_list(word_gcd(x, y))),
            None => None,
        },
        None => None,
    }
}

/// The greatest common divisor: on words when `a` and `b` are less than
/// `2^64`, else by the binary algorithm (`nat_binary_gcd`).
pub(crate) fn nat_gcd(a: &Limbs, b: &Limbs) -> Limbs {
    match small_gcd(a, b) {
        Some(g) => g,
        None => nat_binary_gcd(a, b),
    }
}

/// The greatest common divisor by the binary algorithm: the factors of two
/// `a` and `b` have in common are set aside (a limb of zeros at a time,
/// then the bits of a limb), and the rest is `nat_odd_gcd`'s. Its time is
/// quadratic in the length of the numbers, where Euclid's with this
/// division is cubic, and it recurses once per limb of zeros at most.
fn nat_binary_gcd(a: &Limbs, b: &Limbs) -> Limbs {
    if nat_is_zero(a) {
        nat_trim(b)
    } else if nat_is_zero(b) {
        nat_trim(a)
    } else {
        match a {
            Limbs::Nil => nat_trim(b),
            Limbs::Cons(x, xs) => match b {
                Limbs::Nil => nat_trim(a),
                Limbs::Cons(y, ys) => {
                    if *x == 0 && *y == 0 {
                        cons(0, nat_binary_gcd(xs, ys))
                    } else {
                        nat_gcd_twos(a, b, limb_common_twos(*x, *y))
                    }
                }
            },
        }
    }
}

/// The greatest common divisor of `a` and `b`, for `2^s` dividing both and
/// not `2^(s + 1)`: `2^s` times that of `a / 2^s` and `b / 2^s`, one of
/// which is odd.
fn nat_gcd_twos(a: &Limbs, b: &Limbs, s: u32) -> Limbs {
    let a2 = nat_shr(a, s);
    let b2 = nat_shr(b, s);
    let g = if nat_is_odd(&b2) {
        nat_odd_gcd(a2, b2)
    } else {
        nat_odd_gcd(b2, a2)
    };
    nat_trim(&nat_shl(&g, s))
}

/// The greatest common divisor of `a` and `b`, for `b` odd: Stein's
/// algorithm, a loop whose every turn takes the factors of two out of `a`
/// (which leaves the gcd as it is, `b` being odd) and then subtracts the
/// smaller of the two odd numbers from the greater.
fn nat_odd_gcd(a: Limbs, b: Limbs) -> Limbs {
    let mut a = a;
    let mut b = b;
    loop {
        if nat_is_zero(&a) {
            return nat_trim(&b);
        }
        let o = nat_odd_part(&a);
        match nat_cmp(&o, &b) {
            Ordering::Equal => return nat_trim(&b),
            Ordering::Less => {
                a = nat_sub(&b, &o, 0);
                b = o;
            }
            Ordering::Greater => {
                a = nat_sub(&o, &b, 0);
            }
        }
    }
}

/// Whether `a` is odd.
fn nat_is_odd(a: &Limbs) -> bool {
    match a {
        Limbs::Nil => false,
        Limbs::Cons(x, _) => *x % 2 == 1,
    }
}

/// `a` divided by the greatest power of two that divides it, for `a` not
/// zero (zero for zero).
fn nat_odd_part(a: &Limbs) -> Limbs {
    match a {
        Limbs::Nil => Limbs::Nil,
        Limbs::Cons(x, xs) => {
            if *x == 0 {
                nat_odd_part(xs)
            } else {
                nat_shr(a, limb_twos(*x))
            }
        }
    }
}

/// The factors of two of the limb `x`, which must not be zero (its
/// trailing zeros, less than 32).
fn limb_twos(x: u32) -> u32 {
    if x == 0 || x % 2 == 1 {
        0
    } else {
        limb_twos(x / 2) + 1
    }
}

/// The factors of two the limbs `x` and `y` have in common, for `x` and
/// `y` not both zero (less than 32).
fn limb_common_twos(x: u32, y: u32) -> u32 {
    if x == 0 {
        limb_twos(y)
    } else if y == 0 {
        limb_twos(x)
    } else {
        let p = limb_twos(x);
        let q = limb_twos(y);
        if p < q { p } else { q }
    }
}

/// `n` zero limbs, then `a`: `a * 2^(32 n)`.
fn nat_shift_limbs(n: u32, a: Limbs) -> Limbs {
    if n == 0 {
        a
    } else {
        cons(0, nat_shift_limbs(n - 1, a))
    }
}

/// `a` without its `n` lowest limbs: `a / 2^(32 n)`.
fn nat_drop_limbs(n: u32, a: &Limbs) -> Limbs {
    if n == 0 {
        a.clone()
    } else {
        match a {
            Limbs::Nil => Limbs::Nil,
            Limbs::Cons(_, xs) => nat_drop_limbs(n - 1, xs),
        }
    }
}

/// `a * 2^k`.
pub(crate) fn nat_shl(a: &Limbs, k: u32) -> Limbs {
    nat_shift_limbs(k / 32, nat_mul_limb(a, 1u32 << (k % 32), 0))
}

/// `a / 2^k`, rounded down.
pub(crate) fn nat_shr(a: &Limbs, k: u32) -> Limbs {
    let (q, _) = nat_divmod_limb(&nat_drop_limbs(k / 32, a), 1u32 << (k % 32));
    q
}

/// `a mod 2^k`.
pub(crate) fn nat_low_bits(a: &Limbs, k: u64) -> Limbs {
    if k == 0 {
        Limbs::Nil
    } else {
        match a {
            Limbs::Nil => Limbs::Nil,
            Limbs::Cons(x, xs) => {
                if k >= 32 {
                    cons(*x, nat_low_bits(xs, k - 32))
                } else {
                    cons(*x & ((1u32 << (k as u32)) - 1), Limbs::Nil)
                }
            }
        }
    }
}

/// `2^k - 1`.
pub(crate) fn nat_ones(k: u64) -> Limbs {
    if k == 0 {
        Limbs::Nil
    } else if k >= 32 {
        cons(u32::MAX, nat_ones(k - 32))
    } else {
        cons((1u32 << (k as u32)) - 1, Limbs::Nil)
    }
}

/// The bitwise operation `op` of `a` and `b`, limb by limb: 0 is and, 1 is
/// or, 2 is xor, and any other is `a` and not `b`.
pub(crate) fn nat_bitwise(op: u8, a: &Limbs, b: &Limbs) -> Limbs {
    match a {
        Limbs::Nil => match b {
            Limbs::Nil => Limbs::Nil,
            Limbs::Cons(y, ys) => cons(limb_bitwise(op, 0, *y), nat_bitwise(op, a, ys)),
        },
        Limbs::Cons(x, xs) => {
            let (y, ys) = match b {
                Limbs::Nil => (0, b),
                Limbs::Cons(y, ys) => (*y, &**ys),
            };
            cons(limb_bitwise(op, *x, y), nat_bitwise(op, xs, ys))
        }
    }
}

fn limb_bitwise(op: u8, x: u32, y: u32) -> u32 {
    if op == 0 {
        x & y
    } else if op == 1 {
        x | y
    } else if op == 2 {
        x ^ y
    } else {
        x & !y
    }
}

// Between the two ways of writing a natural number.

/// The ordinary list of `n + carry`, for a bijective list `n` and `carry`
/// 0 or 1.
pub(crate) fn bij_to_nat(n: &Limbs, carry: u32) -> Limbs {
    match n {
        Limbs::Nil => {
            if carry == 0 {
                Limbs::Nil
            } else {
                cons(carry, Limbs::Nil)
            }
        }
        Limbs::Cons(d, ds) => {
            let t = (*d as u64) + 1 + (carry as u64);
            cons(t as u32, bij_to_nat(ds, (t >> 32) as u32))
        }
    }
}

/// The bijective list of `a - borrow`, for an ordinary list `a` without
/// zero limbs at the end, `borrow` 0 or 1, and `a >= borrow`.
pub(crate) fn nat_to_bij(a: &Limbs, borrow: u32) -> Limbs {
    match a {
        Limbs::Nil => Limbs::Nil,
        Limbs::Cons(d, ds) => {
            if is_nil(ds) && *d == borrow {
                Limbs::Nil
            } else if *d > borrow {
                cons(*d - borrow - 1, nat_to_bij(ds, 0))
            } else {
                let t = (*d as u64) + (1u64 << 32) - (borrow as u64) - 1;
                cons(t as u32, nat_to_bij(ds, 1))
            }
        }
    }
}

/// An arbitrary-precision integer (see the module's text).
#[derive(Clone, PartialEq, Eq)]
pub struct Integer {
    pub(crate) negative: bool,
    pub(crate) mag: Limbs,
}

/// The integer `-a` if `negative`, else `a`, for an ordinary list `a`.
pub(crate) fn int_of_abs(negative: bool, a: &Limbs) -> Integer {
    let t = nat_trim(a);
    if negative && !is_nil(&t) {
        Integer {
            negative: true,
            mag: nat_to_bij(&t, 1),
        }
    } else {
        Integer {
            negative: false,
            mag: nat_to_bij(&t, 0),
        }
    }
}

/// The integer `-a - 1` if `negative`, else `a`, for an ordinary list `a`.
fn int_of_nat(negative: bool, a: &Limbs) -> Integer {
    Integer {
        negative,
        mag: nat_to_bij(&nat_trim(a), 0),
    }
}

/// The absolute value, as an ordinary list.
pub(crate) fn int_abs(a: &Integer) -> Limbs {
    bij_to_nat(&a.mag, if a.negative { 1 } else { 0 })
}

/// The `n` of `n` or of `-n - 1`, as an ordinary list.
fn int_nat(a: &Integer) -> Limbs {
    bij_to_nat(&a.mag, 0)
}

fn hash_limbs(a: &Limbs, h: u64) -> u64 {
    match a {
        Limbs::Nil => h,
        Limbs::Cons(x, xs) => hash_limbs(
            xs,
            (h.rotate_left(5) ^ (*x as u64)).wrapping_mul(0x517c_c1b7_2722_0a95),
        ),
    }
}

/// `x + y` on lists.
fn int_add_big(x: &Integer, y: &Integer) -> Integer {
    let a = int_abs(x);
    let b = int_abs(y);
    if x.negative == y.negative {
        int_of_abs(x.negative, &nat_add(&a, &b, 0))
    } else if nat_lt(&a, &b) {
        int_of_abs(y.negative, &nat_sub(&b, &a, 0))
    } else {
        int_of_abs(x.negative, &nat_sub(&a, &b, 0))
    }
}

/// `x * y` on lists.
fn int_mul_big(x: &Integer, y: &Integer) -> Integer {
    int_of_abs(
        x.negative != y.negative,
        &nat_mul(&int_abs(x), &int_abs(y)),
    )
}

/// `(-a if an else a) + (-b if bn else b)`, on words.
fn int_add_small(an: bool, a: u32, bn: bool, b: u32) -> Integer {
    if an == bn {
        int_of_word(an, (a as u64) + (b as u64))
    } else if a < b {
        int_of_word(bn, (b - a) as u64)
    } else {
        int_of_word(an, (a - b) as u64)
    }
}

impl Integer {
    /// A hash of the number: equal numbers have equal hashes.
    pub fn hash_code(&self) -> u64 {
        hash_limbs(&self.mag, if self.negative { 0x9e37_79b9 } else { 0 })
    }

    pub fn zero() -> Integer {
        Integer {
            negative: false,
            mag: Limbs::Nil,
        }
    }

    pub fn one() -> Integer {
        Integer {
            negative: false,
            mag: cons(0, Limbs::Nil),
        }
    }

    /// The sign: -1, 0 or 1.
    pub fn sgn(&self) -> i32 {
        if self.negative {
            -1
        } else if is_nil(&self.mag) {
            0
        } else {
            1
        }
    }

    pub fn neg(&self) -> Integer {
        int_of_abs(!self.negative, &int_abs(self))
    }

    pub fn add(&self, y: &Integer) -> Integer {
        match int_small(self) {
            Some(a) => match int_small(y) {
                Some(b) => int_add_small(self.negative, a, y.negative, b),
                None => int_add_big(self, y),
            },
            None => int_add_big(self, y),
        }
    }

    pub fn mul(&self, y: &Integer) -> Integer {
        match int_small(self) {
            Some(a) => match int_small(y) {
                Some(b) => int_of_word(self.negative != y.negative, (a as u64) * (b as u64)),
                None => int_mul_big(self, y),
            },
            None => int_mul_big(self, y),
        }
    }

    pub fn pow(&self, exp: u32) -> Integer {
        int_of_abs(self.negative && exp % 2 == 1, &nat_pow(&int_abs(self), exp))
    }

    /// The bitwise operations are those of two's complement with infinitely
    /// many sign bits, as `mpz_ior`, `mpz_and`, `mpz_xor` and `mpz_com`.
    /// With a negative number written `-m - 1`, which is `!m`, they follow
    /// from De Morgan's laws (as Lean's `Int.lor`, `Int.land` and `Int.xor`
    /// are defined).
    pub fn bitwise_or(&self, y: &Integer) -> Integer {
        let m = int_nat(self);
        let n = int_nat(y);
        if !self.negative && !y.negative {
            int_of_nat(false, &nat_bitwise(1, &m, &n))
        } else if !self.negative {
            int_of_nat(true, &nat_bitwise(3, &n, &m))
        } else if !y.negative {
            int_of_nat(true, &nat_bitwise(3, &m, &n))
        } else {
            int_of_nat(true, &nat_bitwise(0, &m, &n))
        }
    }

    pub fn bitwise_and(&self, y: &Integer) -> Integer {
        let m = int_nat(self);
        let n = int_nat(y);
        if !self.negative && !y.negative {
            int_of_nat(false, &nat_bitwise(0, &m, &n))
        } else if !self.negative {
            int_of_nat(false, &nat_bitwise(3, &m, &n))
        } else if !y.negative {
            int_of_nat(false, &nat_bitwise(3, &n, &m))
        } else {
            int_of_nat(true, &nat_bitwise(1, &m, &n))
        }
    }

    pub fn bitwise_xor(&self, y: &Integer) -> Integer {
        let m = int_nat(self);
        let n = int_nat(y);
        int_of_nat(self.negative != y.negative, &nat_bitwise(2, &m, &n))
    }

    /// Two's complement negation of all bits, as `mpz_com`: `-a - 1`.
    pub fn bitwise_not(&self) -> Integer {
        Integer {
            negative: !self.negative,
            mag: self.mag.clone(),
        }
    }

    pub fn multiply_by_pow2(&self, pow: u32) -> Integer {
        int_of_abs(self.negative, &nat_shl(&int_abs(self), pow))
    }

    /// The remainder of the floor division by `2^exp`; never negative.
    pub fn mod_by_pow2(&self, exp: u32) -> Integer {
        int_mod_pow2(self, exp as u64)
    }

    /// Bits `low .. low + bit_count` of the value, as a non-negative integer.
    pub fn extract_bit_range(&self, bit_count: u32, low: u32) -> Integer {
        let rem = int_mod_pow2(self, (low as u64) + (bit_count as u64));
        int_of_abs(false, &nat_shr(&int_abs(&rem), low))
    }

    /// The value `2^amount - 1` shifted left by `size`, or-ed into `self`.
    pub fn one_extend(&self, size: u32, amount: u32) -> Integer {
        self.bitwise_or(&int_of_abs(false, &nat_shl(&nat_ones(amount as u64), size)))
    }

    /// The quotient rounded towards negative infinity. `y` must be non-zero.
    pub fn floor_div_quotient(&self, y: &Integer) -> Integer {
        int_floor_div(self, y).0
    }

    /// The remainder of the floor division. `y` must be non-zero.
    pub fn floor_div_remainder(&self, y: &Integer) -> Integer {
        int_floor_div(self, y).1
    }

    /// Euclidean division: the remainder is never negative. `y` must be
    /// non-zero.
    pub fn euclidean_qr(&self, y: &Integer) -> (Integer, Integer) {
        let a = int_abs(self);
        let b = int_abs(y);
        let (q, r) = nat_divmod(&a, &b);
        if !self.negative || nat_is_zero(&r) {
            (
                int_of_abs(self.negative != y.negative, &q),
                int_of_abs(false, &r),
            )
        } else {
            (
                int_of_abs(!y.negative, &nat_add(&q, &Limbs::Nil, 1)),
                int_of_abs(false, &nat_sub(&b, &r, 0)),
            )
        }
    }

    pub fn fits_u32(&self) -> bool {
        if self.negative {
            false
        } else {
            match &self.mag {
                Limbs::Nil => true,
                Limbs::Cons(d, ds) => is_nil(ds) && *d < u32::MAX,
            }
        }
    }

    /// The value as a `u32`; 0 when it is not one.
    pub fn to_u32(&self) -> u32 {
        if self.negative {
            0
        } else {
            match &self.mag {
                Limbs::Nil => 0,
                Limbs::Cons(d, ds) => {
                    if is_nil(ds) && *d < u32::MAX {
                        *d + 1
                    } else {
                        0
                    }
                }
            }
        }
    }

    /// The number of binary digits of `|self|` (0 for zero). The checker
    /// bounds its numbers by it (`Limits::bits`).
    pub fn bits(&self) -> u64 {
        match int_small(self) {
            Some(a) => limb_bits(a),
            None => nat_bits(&int_abs(self)),
        }
    }
}

/// The number of binary digits of `d` (0 for zero), which is at most `d`.
fn limb_bits(d: u32) -> u64 {
    if d == 0 { 0 } else { limb_bits(d / 2) + 1 }
}

/// The number of binary digits of the ordinary list `a` (0 for zero), or
/// `u64::MAX` if it has more (which no list in memory has).
fn nat_bits(a: &Limbs) -> u64 {
    match a {
        Limbs::Nil => 0,
        Limbs::Cons(d, rest) => {
            let r = nat_bits(rest);
            if r == 0 {
                limb_bits(*d)
            } else if r > u64::MAX - 32 {
                u64::MAX
            } else {
                r + 32
            }
        }
    }
}

/// `a mod 2^k`, the remainder of the floor division, which is never
/// negative.
fn int_mod_pow2(a: &Integer, k: u64) -> Integer {
    let low = nat_low_bits(&int_abs(a), k);
    if !a.negative || nat_is_zero(&low) {
        int_of_abs(false, &low)
    } else {
        // 2^k - low = (2^k - 1) - (low - 1), for 0 < low < 2^k.
        int_of_abs(
            false,
            &nat_sub(&nat_ones(k), &nat_sub(&low, &Limbs::Nil, 1), 0),
        )
    }
}

/// Floor division: the quotient rounded towards negative infinity, and the
/// remainder, which has the sign of `y`. `y` must be non-zero.
fn int_floor_div(x: &Integer, y: &Integer) -> (Integer, Integer) {
    let a = int_abs(x);
    let b = int_abs(y);
    let (q, r) = nat_divmod(&a, &b);
    if x.negative == y.negative || nat_is_zero(&r) {
        (
            int_of_abs(x.negative != y.negative, &q),
            int_of_abs(y.negative, &r),
        )
    } else {
        (
            int_of_abs(true, &nat_add(&q, &Limbs::Nil, 1)),
            int_of_abs(y.negative, &nat_sub(&b, &r, 0)),
        )
    }
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, other: &Integer) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Integer) -> Ordering {
        int_cmp(self, other)
    }
}

/// The order of the numbers.
fn int_cmp(a: &Integer, b: &Integer) -> Ordering {
    if a.negative != b.negative {
        if a.negative {
            Ordering::Less
        } else {
            Ordering::Greater
        }
    } else if a.negative {
        bij_cmp(&b.mag, &a.mag)
    } else {
        bij_cmp(&a.mag, &b.mag)
    }
}

/// The order of two bijective lists: a longer list is a larger number, and
/// lists of one length compare from the most significant limb.
fn bij_cmp(a: &Limbs, b: &Limbs) -> Ordering {
    match a {
        Limbs::Nil => {
            if is_nil(b) {
                Ordering::Equal
            } else {
                Ordering::Less
            }
        }
        Limbs::Cons(x, xs) => match b {
            Limbs::Nil => Ordering::Greater,
            Limbs::Cons(y, ys) => match bij_cmp(xs, ys) {
                Ordering::Equal => limb_cmp(*x, *y),
                order => order,
            },
        },
    }
}

impl From<u32> for Integer {
    fn from(v: u32) -> Integer {
        if v == 0 {
            Integer::zero()
        } else {
            Integer {
                negative: false,
                mag: cons(v - 1, Limbs::Nil),
            }
        }
    }
}

impl From<u64> for Integer {
    fn from(v: u64) -> Integer {
        int_of_abs(false, &cons(v as u32, cons((v >> 32) as u32, Limbs::Nil)))
    }
}

impl From<usize> for Integer {
    fn from(v: usize) -> Integer {
        Integer::from(v as u64)
    }
}

/// An arbitrary-precision rational (see the module's text).
#[derive(Clone, PartialEq, Eq)]
pub struct Rational {
    pub(crate) numer: Integer,
    pub(crate) denom: Integer,
}

/// `|a|` when it is less than `2^32`, with no allocation.
fn int_small(a: &Integer) -> Option<u32> {
    match &a.mag {
        Limbs::Nil => Some(if a.negative { 1 } else { 0 }),
        Limbs::Cons(m, rest) => {
            if !is_nil(rest) {
                None
            } else if a.negative {
                if *m < u32::MAX - 1 {
                    Some(*m + 2)
                } else {
                    None
                }
            } else if *m < u32::MAX {
                Some(*m + 1)
            } else {
                None
            }
        }
    }
}

/// The bijective list of `w`.
fn word_bij(w: u64) -> Limbs {
    if w == 0 {
        Limbs::Nil
    } else {
        let p = w - 1;
        let hi = p / (1u64 << 32);
        let lo = (p % (1u64 << 32)) as u32;
        if hi == 0 {
            cons(lo, Limbs::Nil)
        } else {
            cons(lo, cons((hi - 1) as u32, Limbs::Nil))
        }
    }
}

/// The integer `-v` if `negative`, else `v`.
fn int_of_word(negative: bool, v: u64) -> Integer {
    if v == 0 {
        Integer {
            negative: false,
            mag: Limbs::Nil,
        }
    } else if negative {
        Integer {
            negative: true,
            mag: word_bij(v - 1),
        }
    } else {
        Integer {
            negative: false,
            mag: word_bij(v),
        }
    }
}

/// The sign, the absolute value of the numerator and the denominator of
/// `n / d` in lowest terms, on limbs, when `|n|` and `|d|` are less than
/// `2^32` and `d` is not zero; else `None`.
fn rat_small_parts(n: &Integer, d: &Integer) -> Option<(bool, u32, u32)> {
    match int_small(n) {
        Some(x) => match int_small(d) {
            Some(y) => {
                if y == 0 {
                    None
                } else {
                    let g = limb_gcd(x, y);
                    Some((n.negative != d.negative, x / g, y / g))
                }
            }
            None => None,
        },
        None => None,
    }
}

/// `n / d` in lowest terms, on limbs, when `|n|` and `|d|` are less than
/// `2^32` and `d` is not zero; else `None`.
fn rat_small(n: &Integer, d: &Integer) -> Option<Rational> {
    match rat_small_parts(n, d) {
        Some((s, a, b)) => Some(Rational {
            numer: int_of_word(s, a as u64),
            denom: int_of_word(false, b as u64),
        }),
        None => None,
    }
}

/// `n / d` in lowest terms, for `d` not zero.
fn rat_big(n: &Integer, d: &Integer) -> Rational {
    let a = int_abs(n);
    let b = int_abs(d);
    let g = nat_gcd(&a, &b);
    let (qa, _) = nat_divmod(&a, &g);
    let (qb, _) = nat_divmod(&b, &g);
    Rational {
        numer: int_of_abs(n.negative != d.negative, &qa),
        denom: int_of_abs(false, &qb),
    }
}

/// `n / d` in lowest terms, or zero when `d` is zero.
fn rat_of(n: &Integer, d: &Integer) -> Rational {
    match Rational::from_integers(n, d) {
        Some(r) => r,
        None => Rational {
            numer: Integer::zero(),
            denom: Integer::one(),
        },
    }
}

impl Rational {
    /// A hash of the number: equal numbers have equal hashes.
    pub fn hash_code(&self) -> u64 {
        let h = hash_limbs(
            &self.numer.mag,
            if self.numer.negative { 0x9e37_79b9 } else { 0 },
        );
        hash_limbs(&self.denom.mag, h ^ 0x7f4a_7c15)
    }

    /// `n / d`, or `None` when `d` is zero.
    pub fn from_integers(n: &Integer, d: &Integer) -> Option<Rational> {
        if d.sgn() == 0 {
            None
        } else {
            match rat_small(n, d) {
                Some(r) => Some(r),
                None => Some(rat_big(n, d)),
            }
        }
    }

    /// The numerator of the number in lowest terms, with its sign.
    pub fn numerator(&self) -> Integer {
        match rat_small_parts(&self.numer, &self.denom) {
            Some((s, a, _)) => int_of_word(s, a as u64),
            None => rat_of(&self.numer, &self.denom).numer,
        }
    }

    /// The denominator of the number in lowest terms, which is positive.
    pub fn denominator(&self) -> Integer {
        match rat_small_parts(&self.numer, &self.denom) {
            Some((_, _, b)) => int_of_word(false, b as u64),
            None => rat_of(&self.numer, &self.denom).denom,
        }
    }

    /// The bits of the numerator and of the denominator added up
    /// (`Integer::bits`). They are the ones in lowest terms, which the
    /// functions here keep: measuring does not reduce again (else a gcd).
    pub fn bits(&self) -> u64 {
        let n = self.numer.bits();
        let d = self.denom.bits();
        if n > u64::MAX - d { u64::MAX } else { n + d }
    }

    pub fn from_integer(n: &Integer) -> Rational {
        Rational {
            numer: n.clone(),
            denom: Integer::one(),
        }
    }

    pub fn sgn(&self) -> i32 {
        self.numer.sgn() * self.denom.sgn()
    }

    pub fn floor(&self) -> Integer {
        let r = rat_of(&self.numer, &self.denom);
        int_floor_div(&r.numer, &r.denom).0
    }

    pub fn neg(&self) -> Rational {
        rat_of(&self.numer.neg(), &self.denom)
    }

    pub fn add(&self, y: &Rational) -> Rational {
        let a = rat_of(&self.numer, &self.denom);
        let b = rat_of(&y.numer, &y.denom);
        rat_of(
            &a.numer.mul(&b.denom).add(&b.numer.mul(&a.denom)),
            &a.denom.mul(&b.denom),
        )
    }

    pub fn mul(&self, y: &Rational) -> Rational {
        rat_of(&self.numer.mul(&y.numer), &self.denom.mul(&y.denom))
    }

    /// `self / y`. `y` must be non-zero.
    pub fn div(&self, y: &Rational) -> Rational {
        rat_of(&self.numer.mul(&y.denom), &self.denom.mul(&y.numer))
    }

    pub fn pow(&self, exp: u32) -> Rational {
        rat_of(&self.numer.pow(exp), &self.denom.pow(exp))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(s: &str) -> Integer {
        Integer::parse(s, 10).unwrap()
    }

    #[test]
    fn parse_and_print() {
        assert_eq!(int("-0012").to_string(), "-12");
        assert_eq!(Integer::parse("ff", 16).unwrap().to_string(), "255");
        assert_eq!(Integer::parse("FF", 16).unwrap().to_string_base(16), "ff");
        assert!(Integer::parse("", 10).is_none());
        assert!(Integer::parse("1a", 10).is_none());
    }

    #[test]
    fn division_matches_gmp() {
        // floor division, as mpz_fdiv_q / mpz_fdiv_r
        assert_eq!(int("-7").floor_div_quotient(&int("2")), int("-4"));
        assert_eq!(int("-7").floor_div_remainder(&int("2")), int("1"));
        assert_eq!(int("7").floor_div_quotient(&int("-2")), int("-4"));
        assert_eq!(int("7").floor_div_remainder(&int("-2")), int("-1"));
        // Euclidean division: the remainder is never negative
        for (x, y, q, r) in [
            ("7", "2", "3", "1"),
            ("-7", "2", "-4", "1"),
            ("7", "-2", "-3", "1"),
            ("-7", "-2", "4", "1"),
            ("6", "-3", "-2", "0"),
        ] {
            assert_eq!(int(x).euclidean_qr(&int(y)), (int(q), int(r)), "{x} / {y}");
        }
    }

    #[test]
    fn bits() {
        assert_eq!(int("-1").mod_by_pow2(4), int("15"));
        assert_eq!(int("5").bitwise_not(), int("-6"));
        assert_eq!(int("182").extract_bit_range(3, 2), int("5"));
        assert_eq!(int("1").one_extend(1, 3), int("15"));
        assert!(int("4294967295").fits_u32());
        assert!(!int("4294967296").fits_u32());
        assert!(!int("-1").fits_u32());
    }

    #[test]
    fn rationals() {
        assert_eq!(Rational::parse("6/4").unwrap().to_string(), "3/2");
        assert_eq!(Rational::parse("-6/3").unwrap().to_string(), "-2/1");
        assert_eq!(Rational::parse("5").unwrap().to_string(), "5/1");
        assert!(Rational::parse("1/0").is_none());
        assert_eq!(Rational::parse("-7/2").unwrap().floor(), int("-4"));
        assert_eq!(Rational::parse("7/2").unwrap().floor(), int("3"));
        assert_eq!(Rational::parse("2/3").unwrap().pow(2).to_string(), "4/9");
    }
}

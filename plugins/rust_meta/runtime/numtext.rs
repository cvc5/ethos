//! The text of numbers: parsing and printing integers and rationals.
//!
//! A part of `front.rs` (it is a module of it), so that Charon and Aeneas
//! do not translate it: what the checking functions call is in `num.rs`.
//! The arithmetic is `num.rs`'s, on ordinary lists of limbs.

use std::fmt;

use crate::num::{
    Integer, Limbs, Rational, cons, int_abs, int_of_abs, nat_divmod_limb, nat_is_zero,
};

/// How many digits of `base` fit in a limb, and `base` to that power.
fn chunk(base: u32) -> (usize, u32) {
    let mut count = 1;
    let mut power = base;
    while let Some(next) = power.checked_mul(base) {
        count += 1;
        power = next;
    }
    (count, power)
}

impl Integer {
    /// Parses an optionally negated string of digits in `base` (2, 10 or 16).
    /// Returns `None` where GMP would reject the string.
    ///
    /// The limbs are worked out in a vector and made a list once, but the
    /// time is still quadratic in the number of digits, and the list is
    /// dropped by a recursion once per limb: a program that reads numbers
    /// from untrusted text bounds their length before it parses them, by
    /// the limit of the store it gives them to (`Limits::bits`), which
    /// refuses a longer number anyway. (pathos refuses a number of more than
    /// `Limits::bits` digits.)
    pub fn parse(s: &str, base: u8) -> Option<Integer> {
        let base = u32::from(base);
        // As malachite, which the runtime parsed with before: a `-`, or a
        // `+` for a number that is not negative.
        let (negative, digits) = match s.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, s.strip_prefix('+').unwrap_or(s)),
        };
        if digits.is_empty() {
            return None;
        }
        let values = digits
            .chars()
            .map(|c| c.to_digit(base))
            .collect::<Option<Vec<u32>>>()?;
        let (size, _) = chunk(base);
        // least significant limb first
        let mut limbs: Vec<u32> = Vec::new();
        for group in values.chunks(size) {
            let mut scale = 1u32;
            let mut value = 0u32;
            for d in group {
                scale *= base;
                value = value * base + d;
            }
            // limbs = limbs * scale + value
            let mut carry = u64::from(value);
            for limb in limbs.iter_mut() {
                let t = u64::from(*limb) * u64::from(scale) + carry;
                *limb = t as u32;
                carry = t >> 32;
            }
            if carry != 0 {
                limbs.push(carry as u32);
            }
        }
        let mut acc = Limbs::Nil;
        for limb in limbs.iter().rev() {
            acc = cons(*limb, acc);
        }
        Some(int_of_abs(negative, &acc))
    }

    /// The digits in `base` (2 to 36), lowercase, after a `-` for a
    /// negative number.
    pub fn to_string_base(&self, base: u8) -> String {
        let base = u32::from(base);
        let (size, power) = chunk(base);
        let mut groups = Vec::new();
        let mut rest = int_abs(self);
        while !nat_is_zero(&rest) {
            let (q, r) = nat_divmod_limb(&rest, power);
            groups.push(r);
            rest = q;
        }
        let mut out = String::new();
        if self.negative {
            out.push('-');
        }
        match groups.pop() {
            None => out.push('0'),
            Some(top) => {
                push_digits(&mut out, top, base, 0);
                while let Some(g) = groups.pop() {
                    push_digits(&mut out, g, base, size);
                }
            }
        }
        out
    }
}

/// The digits of `v` in `base`, with zeros before them up to `width`.
fn push_digits(out: &mut String, mut v: u32, base: u32, width: usize) {
    let mut digits = Vec::new();
    while v > 0 || digits.len() < width.max(1) {
        digits.push(char::from_digit(v % base, base).unwrap_or('?'));
        v /= base;
    }
    out.extend(digits.iter().rev());
}

impl fmt::Display for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_string_base(10))
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Integer({self})")
    }
}

impl Rational {
    /// Parses `<integer>` or `<integer>/<integer>`.
    pub fn parse(s: &str) -> Option<Rational> {
        match s.split_once('/') {
            Some((n, d)) => {
                Rational::from_integers(&Integer::parse(n, 10)?, &Integer::parse(d, 10)?)
            }
            None => Some(Rational::from_integer(&Integer::parse(s, 10)?)),
        }
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Rational) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rational {
    /// The order of the numbers (for tests: the checking functions compare
    /// rationals in `lit.rs`).
    fn cmp(&self, other: &Rational) -> std::cmp::Ordering {
        let a = self.numerator().mul(&other.denominator());
        let b = other.numerator().mul(&self.denominator());
        a.cmp(&b)
    }
}

impl fmt::Display for Rational {
    /// Prints `n/d`, with the denominator even when it is 1, as Ethos does.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.numerator(), self.denominator())
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Rational({self})")
    }
}

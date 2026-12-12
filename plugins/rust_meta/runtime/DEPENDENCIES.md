# Dependencies and their unsafe code

The generated checker crate has **no dependency**: its `Cargo.lock` lists
the crate itself and nothing else, and the crate forbids `unsafe` code
(`[lints.rust] unsafe_code = "forbid"` in `Cargo.toml`). The only code in
the checker that is not its own is the Rust standard library, which it
uses through its safe interface.

## History

Until this change the runtime's numbers (`num.rs`) wrapped `malachite`
0.14.0 (`malachite-base`, `malachite-nz`, `malachite-q`), which brought
nine more crates, all with `unsafe` code; of those, the FFT multiplication
of `malachite-nz` and the SIMD crates behind it (`bytemuck`, `wide`,
`safe_arch`) were in the binaries, reached by numbers of about 25,000 bits
and more. That audit is pathos's `docs/dependencies.md` (this file was a
copy of it, from pathos at `f77aff7a457a73fb1708b8867d76f21e50fef081`).

`num.rs` now computes on lists of 32-bit limbs itself (schoolbook
multiplication, division bit by bit, Euclid's gcd), so that Charon and
Aeneas translate it and the proofs of pathos are about it rather than
assuming what it computes. It is slower than `malachite` on large numbers
(quadratic multiplication, no FFT).

## What still uses `malachite`

- `plugins/rust_meta/test/num_diff`, a test crate that is not part of the
  generated checker: it runs `num.rs` and `numtext.rs` against the former
  `num.rs` on `malachite` (`cargo test --release --locked` there, also run
  by `test/run.py`). Its `Cargo.lock` pins the same twelve crates as
  before.
- The front end around the checker in pathos (`crates/pathos-term`,
  `crates/pathos`), which parses proofs and has numbers of its own; it
  hands numbers to the checker as decimal text, which `numtext.rs` (a
  module of `front.rs`, not translated) parses without any dependency.

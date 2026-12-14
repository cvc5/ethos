# Dependencies and their unsafe code

Built as it is by default, the generated checker crate has **no
dependency**: no other crate is compiled into it, and the crate forbids
`unsafe` code (`[lints.rust] unsafe_code = "forbid"` in `Cargo.toml`). The
only code in the checker that is not its own is the Rust standard library,
which it uses through its safe interface.

The crate has one feature, `malachite`, off by default, for comparing the
checker with its numbers before this change: it compiles
`num_malachite.rs`, the former `num.rs` on `malachite` 0.14.0, in place of
`num.rs`. Its dependencies are optional ones, so `Cargo.lock` pins the
twelve crates of `malachite` (see History) for that build; the default build
compiles none of them. For a checker built with the feature, the proofs of
pathos hold with a larger trusted base, as before this change: they assume
that `malachite`'s numbers meet the specifications they use of `num.rs`.

## History

Until this change the runtime's numbers (`num.rs`) wrapped `malachite`
0.14.0 (`malachite-base`, `malachite-nz`, `malachite-q`), which brought
nine more crates, all with `unsafe` code; of those, the FFT multiplication
of `malachite-nz` and the SIMD crates behind it (`bytemuck`, `wide`,
`safe_arch`) were in the binaries, reached by numbers of about 25,000 bits
and more. That audit is pathos's `docs/dependencies.md` (this file was a
copy of it, from pathos at `f77aff7a457a73fb1708b8867d76f21e50fef081`).

`num.rs` now computes on lists of 32-bit limbs itself (schoolbook
multiplication, division bit by bit, the binary gcd), so that Charon and
Aeneas translate it and the proofs of pathos are about it rather than
assuming what it computes. It is slower than `malachite` on large numbers
(quadratic multiplication, no FFT).

## What still uses `malachite`

- The feature `malachite` of the generated crate (above).
- `plugins/rust_meta/test/num_diff`, a test crate that is not part of the
  generated checker: it runs `num.rs` and `numtext.rs` against
  `num_malachite.rs` (`cargo test --release --locked` there, also run
  by `test/run.py`). Its `Cargo.lock` pins the same twelve crates as
  before.
- The front end around the checker in pathos (`crates/pathos-term`,
  `crates/pathos`), which parses proofs and has numbers of its own; it
  hands numbers to the checker as decimal text, which `numtext.rs` (a
  module of `front.rs`, not translated) parses without any dependency.

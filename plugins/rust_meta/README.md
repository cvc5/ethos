# Rust meta backend

`rust-meta` is an **ethos-eoc plugin** that emits a standalone safe-Rust
checker for use by Pathos. It compiles the entire checking loop, including
rule programs, typing, assumptions, premise lookup, `step-pop`, command
invocation and the final closed-refutation test. It emits no proof parser.
The generated crate has no dependency: the runtime, copied into the
artifact, has its own arbitrary-precision numbers (`num.rs`, on lists of
32-bit limbs). `test/num_diff` tests them against Malachite, which the
runtime used before (`cargo test --release --locked` there). The crate's
feature `malachite` builds the checker on Malachite's numbers instead
(`num_malachite.rs`), to compare the two. pathos's proofs then hold with
a larger trusted base: that Malachite's numbers meet the specifications
the proofs use of `num.rs`, as pathos assumed before it proved them.

Generate a checker from a signature:

```sh
python3 tools/eoc/driver.py rust --build-dir build-eoc \
  --final-out-dir build-eoc/compiled tests/Booleans-rules.eo
cargo test --locked --manifest-path build-eoc/compiled/rust/Cargo.toml
```

For CPC with Logos's SMT translation and typing checks:

```sh
python3 tools/eoc/driver.py rust --build-dir build-eoc \
  --final-out-dir build-eoc/compiled-cpc \
  --semantics ../logos/install/defs/Cpc.eos \
  --smt-semantics ../logos/install/defs/smt.eos \
  ../logos/install/defs/Cpc.cached.eo
cargo build --locked --manifest-path build-eoc/compiled-cpc/rust/Cargo.toml
```

The generator needs the usual Ethos C++/CMake/GMP build environment.
Compiling the artifact needs Rust 1.99 or later. No Rust toolchain is needed
to build or run ethos-eoc itself. `--no-build` reuses an existing ethos-eoc.
The raw stage is also available as
`ethos-eoc --plugin.rust-meta <structural-desugar-or-model-smt-output.eo>`;
`--no-parser` is accepted and is redundant for this backend.

The driver uses structural desugaring for the term embedding, signature
metadata and checking loop. Builtin operators call the Rust runtime
directly; their desugared EO implementations are neither compiled nor
interpreted. With `--semantics`, model-smt also supplies the static SMT
translation and typing functions. No model evaluator is emitted.

## Using the artifact in Pathos

Add the emitted crate as a path dependency, or copy its sources into the
desired Pathos crate. It has its own arena and runtime; it does not depend
on Pathos's interpreter or link against C/C++.

The parser/elaborator adapter constructs terms and commands through:

- `Store::literal`, `boolean`, `numeral` and `apply` for object terms;
- `Store::raw` for native constructor fields, including premise indices,
  datatype indices and uninterpreted-symbol identifiers;
- `Store::named(source_name, fields)` or
  `Store::construct(Constructor, fields)` for generated constructors.

`Constructor::from_name` and `constructors.tsv` preserve EO names, including
overload identities. `functions.tsv` maps source programs to Rust functions,
their Lean counterparts and the module each is in (see "Verification
boundary"). `caches.tsv` records which functions are cached
and their artifact-local program IDs. Identifiers escape punctuation and
underscores injectively, so source names cannot collide with Rust keywords
or each other.

Beside the crate, in the build directory's `plugins/rust_meta/`, the stage
writes `rust_meta_trace_gen.json`: a record of what it generated, for tools
that relate the Rust to another rendering of the programs (pathos's
`scripts/proofgen` proves from it that the functions compute what
lean-meta's Lean does). Per program it gives its functions, and per case
the nodes of its patterns and body, each with the Rust variable it
computes; the format is documented with `d_trace` in
`rust_meta_reduce.h`. It names nothing beyond the generated code and the
signature. lean-meta writes the matching `lean_meta_case_defs_gen.lean`
(each case of each program as a Lean function) and
`lean_meta_embedding_gen.json` (the constructors of the embedding).

The public checking entry points take the generated `CArgList` and
`CCmdList` representations as arena handles:

```rust,ignore
let derivable: bool = store.check_refutation(assumptions, commands)?;
let verdict: Verdict = store.check_proof(assumptions, commands)?;
```

`check_refutation` checks derivability. `check_proof` returns `Correct`,
`Incorrect` or `Incomplete`, and includes Logos's assumption/command
translation checks. Those are generated like the rest of the checker: they
are `$eo_translatable_proof` of `plugins/model_smt/translation_checks.eo`,
whose per-rule cases come from the types of each rule's arguments and, for
what no type says, from the semantics (`define-rule <rule> :args
(<kind> ...)` in CPC's `Cpc.eos`), and the Lean backend writes the same
definitions to `CmdTranslation.lean`. Without generated SMT translation
`check_proof` returns `Incomplete` for an accepted refutation.

`Term` is a private `u32` handle local to one monotonically growing,
hash-consed `Store`. Generated constructor arities are checked. Object
literals and native fields are distinguished. Indexed user operators have
the same views as Logos's `UOp<n>` constructors. Handles and raw state must
not be transferred between arenas.

Bad shapes and resource exhaustion are `Result` errors. Calls, recursive
depth and arena size are bounded by `Limits`; tail calls become loops,
including command invocation. Checking runs on a scoped-thread stack of 4 GiB
(256 MiB on a 32-bit target), reserved rather than committed, with a default
depth limit of 262,144 generated calls (16,384 on 32 bits), budgeting 16 KiB
of that stack per call. Measured on terms nested a million deep, a call takes
about 300 bytes in a release build and about 1.2 KiB in a debug one. Every case of a program is a function of its own, the cases
are tried in nested groups of eight, and a case's body goes on in a further
function after twelve statements. A call of a program is therefore a short
chain of small frames (the program, a group function for each level of
nesting, the case and its continuations) rather than one frame with the
temporaries of every case, in unoptimized builds too. The depth limit
counts calls of programs, not these frames. The depth regressions check both
successful deep terms and recovery after exceeding the limit in debug and
release builds. Stack use still depends on the signature, compiler and
target; the limit is configurable, not a universal stack-size proof.

Numbers are bounded too, by `Limits::bits` (2^16 binary digits by default):
the runtime's numbers are lists of 32-bit limbs, and the functions on them,
their drop, clone and printing recurse once per limb, partly on the caller's
thread (when a store is dropped, or a front end parses or prints a number).
At about 320 bytes of stack a limb in a debug build, a number of 2^16 bits
fits in the 2 MiB of a thread Rust starts by default. A number past the limit
is a `Limit` error: the store refuses it, and `eo::pow`, `eo::mul`,
`eo::concat` of binaries, `eo::to_bin` and the natives for powers are
refused before they compute a result that would surely be past it. The
largest number in the proofs of the benchmark has 1,025 bits.

The assumption-list program is recognized by its two-case guarded-fold
shape and compiled to a loop. Guards are evaluated head to tail and saved
with their terms; pushes run tail to head, preserving premise indices,
failed guards and malformed-tail results. One budget tick replaces each
recursive call, without increasing recursive depth. The refinement target
is the original EO function; Logos's `invoke_assume_list_eq_fold` in
`Cpc/ApiChecks.lean` proves the corresponding fold equality for its API.

## Evaluation caches

All memoization lives in `Store`, behind the small interface implemented by
`runtime/cache.rs`. It uses `Vec` tables and explicit loops, with no closures
or `HashMap`. The arena's interner is written the same way, in `Store`
itself: each term's hash is kept beside its data, and an open-addressed
vector of handles with linear probing, at most half full and doubled when
it would be fuller, finds a term from its data. A search compares the
data it finds with the data it looks for, so the hash function
(`runtime/table.rs`) matters only for speed.

Each term handle has one type-cache row with separate EO and SMT slots for
`$eo_typeof` and `$smtx_typeof`. Keeping these slots separate prevents two
different typing functions from sharing a result, including on `Stuck`.
Program applications use an open-addressed table keyed by the generated
program ID and **all** argument handles, including environments and fuel.
Hash collisions are resolved by checking the full key.

The generator caches programs in recursive call-graph cycles, including
mutual recursion, when they have a term or embedded-datatype argument. It
excludes checking-state functions, macros and nonrecursive helpers. This
keeps lookup overhead off ordinary rule dispatch and small helper calls.
`caches.tsv` makes this selection inspectable. Tail-call loops keep their
original arguments as the cache key.

Not every such program pays for its cache: a list walk with one recursive
call whose arguments seldom repeat does a lookup and an insertion for each
element and saves little, and its entries take memory. `ethos-eoc
--rust-no-cache=NAME` (`driver.py rust --no-cache NAME`, either repeatable)
leaves the program `NAME` uncached; naming a program the generator would
not cache is an error. `--rust-cache=NAME` (`--cache NAME`) does the
opposite for a program with a term argument and no checking state that is
in no cycle, such as one called very often on few distinct arguments.
Which programs these are depends on the proofs checked, so it is the
caller's choice, made by measuring. A program called again and again on
shared subterms (a walk with more than one recursive call) can take
exponential time without its cache, so leave those cached.

Only completed `Ok` results are stored; an `Ok(Stuck)` is a legitimate
result, while errors, exhausted budgets and unfinished calls are never
cached. The cache invariant is that each entry equals the pure function's
result on the decoded argument handles. Arena growth preserves that
invariant, so entries survive across proof checks. Program entries are
bounded by `Limits::terms`; reaching that bound stops new insertions without
changing evaluation. Type rows grow with the arena.

`Store::cache_stats()` exposes hits, misses and entry counts for measurement.
`set_caching(false)` bypasses reads and writes; `clear_caches()` clears
entries and resets statistics without changing terms. Cache hits still
consume a generated-function call from the evaluation budget. Memoization
can turn an otherwise budget-exhausting traversal into a successful check;
successful results retain the same meaning.

## Verification boundary

This is an executable backend, **not a completed Rust verification**. The
function manifest supports a subsequent Charon/Aeneas refinement project in
Logos. No generated theorem asserts that this Rust is already sound.

What holds now is that Charon and Aeneas translate the whole checker to
Lean without an error, and that for CPC each module's Lean file compiles.
The generator and the runtime are written in
the subset of Rust the two accept, and the generated functions are in
modules `generated::part<k>` (`src/generated_part<k>.rs`) made from the
call graph: functions that call each other are in one module, and a module
calls only itself, earlier modules and the runtime. The runtime's list
operators and checking entry points, which call generated functions, are
placed in that graph with them. One module can so be translated at a time,
with the others opaque; their Lean files have not been put together into
one development. Aeneas needs two options:

- `-loops-to-rec`, because a loop written with its `loop` combinator does
  not compile in Lean when the function it is in is called again from
  inside the loop;
- `-max-heartbeats` above its default, for large groups of functions that
  call each other, which Lean elaborates as one definition.

One part of the runtime is not translated, and its functions are axioms
of the Lean: `front.rs`, which holds what works on text for the program
around the checker (with the text of numbers, `numtext.rs`). The checking
code calls one pure function of it (`constant_name`). Literals and
numerals are built as values. `num.rs`, the integers and rationals, is
translated (`num_malachite.rs`, of the feature `malachite`, is not: Charon
sees the crate without features).

The intended store relation maps each handle to its Logos term or native
field. Its obligations are constructor/view correctness, monotone extension
and structural equality iff handle equality. The arena's tagged sum also
holds checker states and native fields; the relation is indexed by the
generated type. Per-function proofs then relate the compiled cases to the
functions named in the manifest. Tail-call loops need the corresponding
iteration invariant. Runtime operations need their
own refinement proofs. Cache refinement additionally requires the entry
invariant above; the table's hash layout is irrelevant to decoded results.
Generated code builds the constants it uses and matches against with
`Store::constant`, which first tries the handle the constant had the last
time and checks that it names the constant's node before it answers
it; the table of remembered handles therefore needs no invariant of its
own, and a miss is `construct`.

Literal and list operations follow Ethos/Pathos, with explicit stuck results,
lazy conditionals, ordered nonlinear matching and no fall-through after a
matched case's failed requirement. Rational/decimal and binary/hexadecimal
values are canonicalized to Logos's constructors. Term comparison uses
Logos's structural constructor/field order, including numerator/denominator
order for rationals, rather than Ethos's unspecified hash order. `eo::hash`
is rejected at generation because Logos has no specification for it.

Ethos's partial operations and Logos's totalized natives have different
domains, notably exponent and width bounds. Refinement must establish the
required domain conditions or account for rejection; matching the source
program names alone is insufficient. Unsupported native operations fail
with an error, never an accepting default. The parser and its translation
to this representation remain outside the proof, as requested.

Five files of the runtime (`num.rs`, `lit.rs`, `kind.rs`, `bitvec.rs`,
`eostring.rs`) come from `crates/pathos-term/src` at Pathos
`acae6aa1e2d4525c33c11c6aa74c725566be1ff5`. `eostring.rs` is a byte-for-byte
copy but for its tests of escapes at the edge of the default range, which
depend on the maximum code point the checker is generated for (`MAX_CODE_POINT`,
see `ethos-eoc --max-code-point`). The others are that code without what the compiled checker does not
use (the kinds of symbols and compound terms and the flat `Kind`, the
writing and reading of snapshots, a few functions on numbers), rewritten
in the subset of Rust that the verification tools translate; the header
of each says what it holds. The other runtime files (`cache.rs`,
`table.rs`, `native.rs`, `front.rs` and the `.in` templates) are this
backend's own. The BSD license is in `LICENSE.pathos`.
The artifact includes `Cargo.lock` and the Pathos
dependency audit in `DEPENDENCIES.md`. Its own Rust forbids `unsafe`; the
audited transitive dependencies retain Pathos's existing safety boundary.

## Regression checks

```sh
python3 plugins/rust_meta/test/run.py --build-dir build-eoc

# Optional: compile and check the full CPC from a local Logos checkout.
python3 plugins/rust_meta/test/run.py --build-dir build-eoc \
  --cpc ../logos/install/defs/Cpc.cached.eo --debug-only
```

This generates an independent crate, runs Rustfmt and Clippy with warnings
as errors, and runs debug and release tests. (The runtime allows a few
Clippy lints by name, those that ask for an idiom the verification tools
do not translate.) Coverage includes a complete
refutation, incorrect premises, assumption discharge, open scopes,
ill-typed assumptions, builtin lists and arithmetic, nonlinear matching,
lazy recursion, tail-call argument swapping, long command lists and resource
limits. All six builtin recognizers are checked on `Stuck` and literal/variable
inputs. The existing driver tests and compiler regressions still apply.
Depth regressions include a 15,000-level right-nested `or`, a term beyond the
default depth budget, and 120,000 assumptions with an explicit depth limit
of 128. Fold regressions check failed guards, initial states, input order
and malformed tails.
Cache regressions include a 40-level shared DAG (exponential as a tree),
mutual recursion, distinct program IDs and environments, collisions and
rehashing, arena growth, bounded insertion and cleanup after errors. They
also compare cached and uncached proof results. The shared DAG completes
within a 1,000-call budget with caching and exhausts that budget without it.
The CPC run also tests each argument kind, those the types say and those
`:args` says, and an arity mismatch through the generated
`$eo_translatable_rule_args`, walks argument, command and EO lists far longer
than its depth limit (they are loops), and checks the
`arith_poly_norm` refutation of `(not (= x x))` for a real constant with
caching enabled and disabled.

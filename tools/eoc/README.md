# The Eunoia compiler

`ethos-eoc` takes a proof calculus written in Eunoia and compiles it: into a
proof checker for that calculus, and into the obligations that say the calculus
is sound.

It is experimental work alongside the human-maintained Ethos checker, and any
change in that status is reserved for the human maintainers. It does not prove
the obligations it generates, define the Eunoia language, or establish that a
generated checker agrees with the C++ one. The Ethos
[user manual](../../user_manual.md) is the account of the language.

[Logos](https://github.com/cvc5/logos) uses it to generate the modules of its
Lean checker for CPC, the calculus of cvc5. What the resulting checker
establishes is determined by the specification and the proofs in Logos, which
are written by hand.

- [Targets](#targets)
- [Building](#building)
- [Running](#running)
- [What a run writes](#what-a-run-writes)
- [Describing a calculus](#describing-a-calculus)
- [How it works](#how-it-works)
- [Changing the compiler](#changing-the-compiler)
- [Troubleshooting](#troubleshooting)

The [documentation index](docs/README.md) lists the other pages.

## Targets

A run takes a signature and, separately, a description of what its symbols mean.
Every target is compiled from that one description:

| Target | What it produces | Command |
| --- | --- | --- |
| **Lean** | a proof checker for the calculus, its model semantics, and the statement of a lemma for each proof rule | `driver.py lean` |
| **Rust** | a standalone checker without a proof parser, see the [Rust backend](../../plugins/rust_meta/README.md) | `driver.py rust` |
| **SMT-LIB** | a verification condition for each proof rule, which is unsatisfiable only if the rule is sound in the encoding | `driver.py vc` |
| **SyGuS** | a synthesis query for each proof rule, which searches for a counterexample to it | `driver.py vc --sygus` |
| **Eunoia** | the signature over a small set of primitives, see the [Eunoia backend](../../plugins/eo_meta/README.md) | `driver.py desugar --natives=eo` |

The lemmas still have to be proved, and what a solver says is relative to the
generated encoding and the semantics that was given.

## Building

`ethos-eoc` is Ethos built together with the compiler plugins. It is a CMake
project of its own in `plugins/`, and the default `ethos` build is unaffected by
it. From the repository root:

```bash
cmake -S plugins -B build-eoc
cmake --build build-eoc --target ethos-eoc -j4
```

Pass `-DCMAKE_BUILD_TYPE=Debug` to the first command for a build with assertions
and tracing. The driver builds `ethos-eoc` before each run unless given
`--no-build`, and configures the build directory if it does not exist.

## Running

`tools/eoc/driver.py` is the entry point. The examples run from the repository
root and use the small semantics of the regressions.

```bash
# a verification condition for one rule, and the SyGuS query for it
python3 tools/eoc/driver.py vc --build-dir build-eoc \
  --semantics tools/eoc/test/semantics.eos tests/Booleans-rules.eo and_intro
python3 tools/eoc/driver.py vc --sygus --build-dir build-eoc \
  --semantics tools/eoc/test/semantics.eos tests/Booleans-rules.eo and_intro

# Lean for some rules, and for a whole signature
python3 tools/eoc/driver.py lean --build-dir build-eoc \
  --semantics tools/eoc/test/semantics.eos tests/Booleans-rules.eo and_intro contra
python3 tools/eoc/driver.py lean --all --build-dir build-eoc \
  --semantics tools/eoc/test/propositional.eos tools/eoc/test/propositional.eo
```

To compile CPC, take the signature and both semantics from Logos:

```bash
python3 tools/eoc/driver.py lean --all --build-dir build-eoc \
  --semantics <logos>/install/defs/Cpc.eos \
  --smt-semantics <logos>/install/defs/smt.eos \
  <logos>/install/defs/Cpc.cached.eo
```

### Commands

`driver.py <command> --help` lists every option.

| Command | Arguments | What it does |
| --- | --- | --- |
| `vc` | `INPUT RULE` | a verification condition for one rule, or with `--sygus` a SyGuS query |
| `batch` | `vc` or `sygus`, then `INPUT RULE...` | the same for many rules: the ones named, those of `--rules-file FILE`, or `--all-rules` |
| `lean` | `INPUT RULE...` or `--all INPUT` | Lean for some rules, or for the whole signature |
| `rust` | `INPUT` | a Rust crate for the whole signature |
| `desugar` | `INPUT` | the signature with its Eunoia features compiled away |
| `trim-defs` | `INPUT NAME...` | the part of the signature that the given names need |
| `list-rules` | `INPUT` | the names of the rules, in order; needs neither a build nor a semantics |

### Options

| Option | Meaning |
| --- | --- |
| `--build-dir DIR` | where `ethos-eoc` is built; the current directory if not given |
| `--final-out-dir DIR` | where to write, `tools/eoc/out` if not given; `EOC_FINAL_OUT_DIR` sets it too |
| `--semantics FILE` | what the symbols of the signature mean, see [below](#describing-a-calculus) |
| `--smt-semantics FILE` | the SMT-LIB semantics that is written against, if not [`semantics/smt.eos`](semantics/smt.eos) |
| `--no-build` | use `ethos-eoc` as it is |
| `--max-code-point N` | the value of `eo::max_code_point`, `0x2FFFF` if not given |
| `--cvc5 PATH`, `--skip-cvc5` | the cvc5 that parses what `vc` writes, or none; `$CVC5` and then the one on `PATH` if not given |
| `--solve`, `--solve-args="ARGS"` | for `vc` and `batch`, also run cvc5 on the result; the arguments have to be attached with `=` |
| `--keep-going`, `--clean` | for `batch`, continue after a rule that fails, and remove earlier results first |
| `--calc-name NAME` | for `lean`, what to call the calculus, i.e. the name of the package the Lean is installed into; the name of the input up to its first dot if not given |
| `--no-parser` | for `lean`, leave out `Parser.lean` |

Paths are relative to the directory the driver is run from, not to the build
directory.

A step of a run is a line that begins with `-- `. What went wrong goes to stderr
as `error: ...`, and the run exits non-zero.

## What a run writes

Results and the files between stages are written to `tools/eoc/out/`, or to
`--final-out-dir`. Nothing there is checked in.

```text
vc/final-<input>-<rule>.smt2       verification conditions
sygus/final-<input>-<rule>.sy      SyGuS queries
lean/                              Lean, see below
lean-contents.json                 what that Lean has, see below
rust/                              a Rust crate
desugar.eo, eo.eo                  the output of desugar, with --natives=eo the second
trim_defs/trim_gen.eo              the output of trim-defs
trim*-*.eo, vcm*-*.eo              stage files of vc
lean-*-*.eo, rust-*-*.eo           stage files of lean and of rust
```

What the semantics compiles to is always written to `tools/eoc/out/`, e.g.
`smt_defs.eo` and `user_defs.eo`. Two runs therefore cannot share a checkout at
the same time, whatever `--final-out-dir` says.

### The Lean

`lean/` is written afresh by each run and has the layout of the package it is
installed into, so installing it is a copy of the tree:

| File | What it holds |
| --- | --- |
| `Logos.lean` | the checker: the builtins of Eunoia, the proof rules and the checking loop |
| `LogosTerm.lean`, `LogosTermOrder.lean` | the terms of the calculus, and the order on them |
| `Parser.lean` | the tables with which the proof parser of Logos reads this calculus |
| `SmtSyntax.lean`, `SmtTyping.lean` | SMT-LIB types and terms, and when they are well-formed |
| `SmtTranslate.lean` | the translation of the calculus to SMT-LIB |
| `CmdTranslation.lean` | what a proof has to satisfy for it to [translate](#what-a-rule-asks-of-its-arguments); only with `--all` is it filled in |
| `SmtModelDefs.lean`, `SmtValueOrder.lean`, `SmtModel.lean` | the values of SMT-LIB, the order on them, and models |
| `Spec.lean` | when a term of the calculus is satisfiable |
| `SmtEval.lean`, `SmtReal.lean` | the primitive operations the others use, and the real numbers |
| `Proofs/RuleLemmas.lean`, `Proofs/Rules/<Rule>.lean` | for each rule, the statement of its soundness with `sorry` for its proof, and what combines them |

Only `SmtReal.lean`, `SmtModel.lean` and what imports them need Mathlib, so the
checker can be built without it. The tree is not a package that builds on its
own. The files under `Proofs/` import `Proofs/CheckerCore.lean` and
`Proofs/RuleSupport/Support.lean` of the package, which are written by hand. A
run of the driver does not build the Lean.

With `--all`, the Lean has every symbol and rule of the signature, and those
builtins and helper programs that some rule uses. With some rules named, it has
only what they need.

`lean-contents.json` says what that came to, for whoever installs the Lean:

| Key | Value |
| --- | --- |
| `version` | `1` |
| `excluded_features` | the [features](#what-a-calculus-goes-without) that are left out, e.g. `["datatypes"]` |
| `types`, `values` | the constructors of `SmtType` and of `SmtValue` |
| `operators` | the symbols of the calculus, by the number of indices they take; a number that no symbol takes is not there |
| `step_rules`, `step_pop_rules` | the rules, the second being those that discharge an assumption |
| `premise_list_operators` | what some rule gathers its premises with, by `:premise-list` |

## Describing a calculus

What a symbol means is written once, in a configuration file that ends in
`.eos`, and every target is compiled from it. Almost all work on a calculus is an
edit to such a file rather than to the compiler.

| File | What it says | Option |
| --- | --- | --- |
| the semantics of the calculus, e.g. [`test/propositional.eos`](test/propositional.eos) | how each symbol of the signature translates to SMT-LIB | `--semantics` |
| the SMT-LIB semantics, [`semantics/smt.eos`](semantics/smt.eos) | what each symbol of SMT-LIB means | `--smt-semantics` |

The first is what a new calculus has to write. If a symbol has the meaning of the
SMT-LIB symbol of the same name, its arity is all there is to say:

```lisp
(define-symbol not (x))
(define-symbol or (x y))
```

The language has [a reference](https://github.com/ajreynol/eunoia/blob/main/tools/sapheneia/docs/eos.md),
which is maintained in the eunoia repository.

The shipped `smt.eos` has SMT-LIB and nothing that a particular calculus adds to
it. CPC needs more, e.g. its skolems, so Logos has an SMT-LIB semantics of its
own, which replaces this one. An operation that cannot be expressed in terms of
the SMT-LIB model can require a change to the compiler.

A symbol that the semantics says nothing about is an error. One that SMT-LIB has
no meaning for can be left out of the compilation:

```lisp
(define-symbol lambda (x y) :exclude)
(define-method $beta_reduce :exclude)
(define-rule beta-reduce :exclude)
```

Each name is taken literally. What uses an excluded symbol has to be excluded as
well, and it is not checked that the name exists.

### What a calculus goes without

A calculus gets only what it needs of SMT-LIB, so that a small calculus has a
small checker and small verification conditions.

**Theories are taken by need**, and nothing has to be said about them. A run takes
from the SMT-LIB semantics:

- what the symbols of the signature translate to;
- the literals that the signature gives a type to with `declare-consts`, since a
  proof may write one that no symbol mentions;
- the entries that say `:keep`, e.g. because proofs written by hand name them;

together with everything these use. So a calculus over `Bool` alone has no `Int`
in any target. An operator that is overloaded brings in every type it is over, as
`+` over `Int` brings in `Real`.

**A feature is excluded by name.** A feature is a part of SMT-LIB that a *proof*
can use whatever its signature declares, so the compiler cannot work out whether
it is needed. Datatypes are the only one, since a proof may say
`declare-datatypes`. A calculus whose proofs never do says so in its semantics:

```lisp
(define-feature datatypes :exclude)
```

Datatypes are then absent from every target, and the generated checker does not
accept a proof that declares one. It is an error for the signature to declare a
datatype, to use `eo::dt_constructors` or `eo::dt_selectors`, or to have a symbol
whose meaning needs a datatype. An entry of the SMT-LIB semantics that says
`:keep` and is over datatypes is not kept, so the same `smt.eos` serves calculi
with and without them.

### What a rule asks of its arguments

That a checker accepts a refutation says something of the SMT-LIB formula its
assumptions translate to only if what the proof says translates as well. What a
rule asks of an argument follows from its type:

| An argument | is a | which asks that it be |
| --- | --- | --- |
| of type `@List` | `list` | a list of terms that each have a translation |
| of type `Type` | `type` | a type that translates to a well-formed SMT-LIB type |
| of any other type | `term` | a term that has a translation |

A rule whose proof of soundness needs more says so in the semantics of the
calculus, with one kind for each of its arguments:

```lisp
(define-rule seq-nth-unit :args (wf_elem))
(define-rule distinct-binary-elim :args (wf_term term))
```

The kinds are defined in
[`translation_checks.eo`](../../plugins/model_smt/translation_checks.eo), and a
new one is a program added there. The Lean and the Rust checkers both have these
conditions, see `$eo_translatable_proof` in that file.

### Termination and nil

Two more things can have to be said of a signature:

- Lean has to see that each recursive program terminates. Where it cannot by
  itself, the program is given the Lean text of a termination clause, with
  `:lean`. The compiler does not check whether one is needed; Lean does. A
  semantics that is given as generated signatures rather than as `.eos` has its
  clauses in a file of their own, `--lean-config`.
- An operator whose nil depends on its type, as that of `str.++` does, needs
  `:is-list-nil` to say when a term is its nil, see the
  [design notes](docs/design.md#non-ground-nil-predicates).

## How it works

The driver first compiles the configuration to signatures written in the deep
embedding, and then runs `ethos-eoc` once for each stage. Each stage is a plugin
under `plugins/`:

| Stage | What it does |
| --- | --- |
| `trim-defs` | drops what the rules being compiled do not need |
| `desugar` | rewrites the features of Eunoia into programs over a datatype of terms, and writes the checking loop |
| `model-smt` | adds the SMT-LIB model semantics and the translation to it |
| `smt-meta` | writes SMT-LIB or SyGuS |
| `lean-meta` | writes Lean |
| `rust-meta` | writes Rust |

Each stage can also be run by itself on a stage file, for debugging:

```bash
build-eoc/ethos-eoc --plugin.lean-meta tools/eoc/out/lean-booleans-rules-final.eo
```

What a stage writes by itself is under `<build-dir>/out/plugins/`.

[The proof pipeline](docs/proof-pipeline.md) describes the stages and the known
gaps, and how this relates to checking a proof of cvc5. The
[design notes](docs/design.md) describe what is configuration, what is a
template, and what is open.

## Changing the compiler

`compiler/` has the configuration compiler, `semantics/` the SMT-LIB semantics
and `test/` the regressions. The C++ is under `plugins/`, with the templates of
each stage and the `.eos` files that configure it.

```bash
python3 tools/eoc/compiler/sem_compile.py --check  # the generated signatures are current
python3 tools/eoc/test/driver.py                   # unit tests of the driver and the configuration
python3 tools/eoc/test/regress.py                  # the output has not changed
python3 tools/eoc/test/regress.py --update         # accept a change of the output
```

CI runs the first three. `regress.py` compiles small signatures to each target
and compares the digest of every file with `test/expected.txt`, so a refactoring
has to leave the output as it is, and a change that means to alter it says so
with `--update`. It also checks that cvc5 parses the verification conditions,
that the Lean has no more of SMT-LIB than the calculus uses, and that what has to
be refused is refused. It does not run Lean.

Two things to know about the templates:

- A comment that begins with `$`, i.e. `-- $` in Lean and `; $` elsewhere, is a
  note to whoever edits the template, and is dropped. Every other comment in a
  Lean or SMT-LIB template is published in the output, so it is written for the
  reader of the generated package.
- What belongs to a feature stands between `$begin datatypes` and
  `$end datatypes`, in comments, with `$else datatypes` before what is written
  where it is excluded. The features are listed in `compiler/sem_features.py`.

## Troubleshooting

| What is said | What to do |
| --- | --- |
| `cannot include file ...` | Input paths are relative to the directory the driver is run from, not to `--build-dir`. |
| `cvc5 executable not found` | Pass `--cvc5 PATH` or `--skip-cvc5`, or set `CVC5`. |
| `no model semantics found for ...` | Give the symbol a meaning in the semantics of the calculus, or `:exclude` it. |
| `names ..., which no file of ... writes out` | The semantics is written against another SMT-LIB semantics. For CPC, pass the one of Logos with `--smt-semantics`. |
| The Lean names a definition that does not exist | `eo::hash` has no Lean, so a signature that uses it cannot be compiled to Lean. |

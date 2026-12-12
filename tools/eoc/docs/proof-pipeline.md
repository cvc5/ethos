# The proof pipeline

This page says how the compiler relates to checking a proof, what each of its
stages does, and what its output does not establish. It uses cvc5 and its
calculus CPC as the example. The [compiler README](../README.md) says how to run
it.

```text
input.smt2 -> cvc5 -> proof.cpc -+
                                 +-> ethos -> correct / incorrect
                         Cpc.eo -+
                           |
                           +-> ethos-eoc -> Lean, Rust, SMT-LIB, SyGuS
                                   ^
                                   +-- Cpc.eos, smt.eos
```

There are two uses of a signature here. Ethos checks one proof against it, for
every query. The compiler translates the signature itself, once, into a checker
and into the obligations that its rules are sound. The compiler neither reads a
proof nor runs a solver to obtain one.

| Project | Its part |
| --- | --- |
| cvc5 | solves the query and writes the proof; defines CPC, in `Cpc.eo` |
| Ethos (this repository) | checks proofs against a signature; compiles signatures, with `ethos-eoc` |
| [Logos](https://github.com/cvc5/logos) | says what the symbols of CPC mean, in `Cpc.eos` and `smt.eos`; proves the generated Lean checker correct |

That Ethos answers `correct` relies on the rules of the signature being sound,
see [Checker Response](../../../user_manual.md#responses) in the user manual.
The obligations that the compiler writes are about exactly that.

## The embedding

Every target is written over the same *deep embedding*. The terms of Eunoia
become the values of one datatype, with a constructor for each symbol of the
signature, and a program of the signature becomes a function over that datatype.
Evaluation that gets stuck in Eunoia is a value too, `Stuck`. The types, terms
and values of SMT-LIB are datatypes of their own, and the translation from the
calculus is a function from the first to the second.

That a rule is sound is then a statement about these functions: in no model are
the premises true and the conclusion false.

## The stages

### trim-defs

Drops the commands that the rules being compiled do not need, so that a
verification condition stays manageable. It is run on the input when rules are
named, and again on what `model-smt` writes.

### desugar

Compiles Eunoia to a smaller Eunoia. Afterwards:

- each builtin, such as `eo::add` or `eo::list_concat`, is a program over the
  embedding;
- `eo::typeof`, `eo::nil`, `eo::dt_constructors` and `eo::dt_selectors` are
  programs with a case for each symbol of the signature that needs one;
- `define` has been expanded, and overloaded and ambiguous symbols have been given
  names and arguments that tell them apart;
- each proof rule is a program `$eo_prog_<rule>` from its arguments and premises to
  its conclusion;
- the checking loop is there, for the targets that want a checker.

For a verification condition it also writes `$eovc_<rule>`, which evaluates to
`true` exactly where the rule is unsound.

### model-smt

Adds the model semantics of SMT-LIB and the translation of the calculus to it.
What these are for each symbol comes from the `.eos` configuration, which
`sem_compile.py` has compiled to one block of Eunoia for each symbol. The stage
takes the blocks that the signature needs, and puts the cases they give into
the programs that type, translate and evaluate a term. It is an error if a symbol
of the signature has no meaning.

What is not in the configuration is in the template `model_smt.eo`: the
languages of SMT-LIB types, terms and values, application, and the datatypes that
a proof may declare.

### smt-meta

Writes a verification condition: the programs as SMT-LIB functions, the recursive
ones by quantified axioms, and the conjecture that `$eovc_<rule>` is `true` for
some input. So `unsat` means that the encoding has no counterexample to the rule.
With `--sygus` the search for a counterexample is written as a synthesis problem
instead, with a grammar of well-typed terms.

### lean-meta

Writes Lean: the programs as definitions, and for each rule the statement that it
is sound. Lean takes a recursive definition only if it can see that it
terminates, so some programs need a clause that says why, which the configuration
gives with `:lean`.

Logos proves the statements, and from them that the checker is correct. Its
[README](https://github.com/cvc5/logos#correctness) says what the theorem is and
what it assumes.

### rust-meta

Writes the same checker as a Rust crate, without the model semantics. See the
[Rust backend](../../../plugins/rust_meta/README.md).

## Known gaps

What a target establishes is relative to the encoding and to the semantics that
was given. In particular:

- **Termination is not established for a verification condition.** Its axioms
  assume that each program has a value for each input, so a program that does not
  terminate can make a rule look unsound that is not.
- **A verification condition and the Lean model differ on quantifiers.** In the
  first, `exists`, `forall` and `choice` range over every value of the type that
  is bound, and in Lean only over those that are canonical in the model. The two
  differ where a type has values that are not: an uninterpreted sort that the model
  gives finitely many elements, and a map, set or sequence that is not written
  the one way. For example, `(exists ((x U) (y U)) (not (= x y)))` always holds in
  the first, and is false in a Lean model that gives `U` one element. So a
  verification condition may accept a rule that is unsound in Lean, or reject one
  that is sound. To close this, the SMT-LIB model needs a domain for each
  uninterpreted sort, and the backend has to be able to write
  `$smtx_value_canonical`.
- **`eo::typeof` is approximated.** The generated program has a case for each way
  that the symbols of the signature can be applied, rather than being the type
  checker of Ethos.
- **Parametric datatypes are not modeled.** A datatype of the SMT-LIB model has no
  type parameters, so a signature that Ethos accepts can be outside of it.
- **Nothing relates a generated checker to the C++ one.** That the Lean checker is
  correct says nothing of the parser or the implementation of Ethos. What reads a
  proof for a generated checker is a separate matter as well.
- **Nothing checks that the projects agree**, i.e. that the solver, the signature
  and the semantics are about the same calculus.

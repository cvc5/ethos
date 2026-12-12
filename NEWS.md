This file contains a summary of important user-visible changes.

ethos 0.3.1 (unreleased)
========================

- A single premise `F` of a rule with `:premise-list` is now given as a list of length one if the operator is marked `:right-assoc-non-singleton-nil` or `:left-assoc-non-singleton-nil`, as for other operators with a nil terminator. Previously, it was given as `F` itself, so that a rule could not distinguish one premise `(and F1 F2)` from the two premises `F1` and `F2`. Rules whose conclusion relied on this should now use `eo::list_singleton_elim`.
- The operator given to `:premise-list` must now have a ground nil terminator, e.g. be marked `:right-assoc-nil`. Otherwise, the declaration of the rule is an error. In particular, operators marked e.g. `:right-assoc` or `:chainable` are no longer accepted. The operator must also take formulas as its elements.
- Similarly, the lists constructed for `:arg-list`, `:binder` and `:let-binder` are no longer collapsed if they have length one and their constructor is marked `:right-assoc-non-singleton-nil` or `:left-assoc-non-singleton-nil`.
- The operators given to `:premise-list`, `:chainable`, `:pairwise`, `:arg-list`, `:binder` and `:let-binder` must now be symbols that are not overloaded at the point where they are given.
- The command `define` can no longer overload a symbol, i.e. it is now an error to define a name that is already bound.
- Fixed a bug where a term could be treated as overloaded if the name of a proof step was reused.

ethos 0.3.0
===========

- A signature file (`*.eo`) given on the command line is now read only with the new option `--parse-signature`, and is otherwise an error. This avoids proofs being mistaken for signatures because of their name; proofs should not be named `*.eo`. Files included via `include` or `--include` are unaffected.
- Adds the option `--max-code-point=X` to set the maximum code point of string characters, up to `0x10FFFF` (the full Unicode range), and the builtin constant `eo::max_code_point` denoting it. The default remains `0x2FFFF`, as in SMT-LIB. This impacts the evaluation of `eo::to_str` and which escape sequences in string literals are valid; when the maximum has 6 hexadecimal digits, escape sequences `\u{d5 d4 d3 d2 d1 d0}` with 6 digits are accepted.
- The option `--reference-define-fun` now takes a value `quant`, `ho` or `macro`, which determines how `define-fun` and `define-const` in reference files are interpreted. With `quant`, the new default, a `define-fun` with parameters is the reference assertion `(forall (x1 ... xn) (= (f x1 ... xn) t))`. With `ho`, it is the previous default, the higher-order equality `(= f (lambda (x1 ... xn) t))`. With `macro`, which replaces the previous `--reference-define-fun`, `define-fun` and `define-const` are expanded as macros in the remainder of the reference file, and an expansion now reports an error if an expansion would capture a variable, i.e. if a variable free in an argument is bound in the body of the definition in the scope of the corresponding parameter. Previously, the variable was silently captured. Moreover, a function defined with parameters may only be used as the head of an application to one argument per parameter, e.g. it may not be passed as an argument, and its name may not be overloaded.
- An operator marked `:right-assoc` or `:left-assoc` applied to one argument is now a partial application, as documented, instead of the argument itself.
- An `include` after a `reference` no longer disables the checks that assumptions are among the referenced assertions.
- `(reset)` is no longer permitted in signature (`*.eo`) files. It no longer removes the builtin symbols, and now forgets the included files and the reference, so that both can be given again.
- `eo::extract` requires exactly three arguments.
- Control characters other than whitespace, e.g. NUL, are now errors in string literals and quoted symbols instead of being dropped or causing crashes, as is a backslash in a quoted symbol, following SMT-LIB.
- The value of `set-info` and `set-option` is now optional, e.g. `(set-info :a)`, following SMT-LIB.
- Symbols such as `-.5` and `-/5` are no longer parsed as decimal or rational literals.
- The constructors given by `:binder` and `:let-binder` can no longer depend on the parameters of `declare-parameterized-const`. Documents the attribute `:let-binder`.
- A quoted parameter `(eo::quote x)` in a program signature must now agree with the binding of `x` from the types of earlier arguments.
- Hexadecimal literals are printed with their leading zeros, and in binary if their width is not a positive multiple of 4, e.g. the result of `eo::extract`.
- Missing input, include and reference files, and directories given as such files, are now reported as errors on all platforms.
- The SMT-LIB syntax `as` can now annotate the return type of symbols that are not ambiguous, following SMT-LIB 2.6 qualified identifiers, e.g. `(as c T)` and `((as f T) t1 ... tn)`. If the symbol is overloaded, the annotation chooses the overload. In this case, the type `T` must be ground.
- The datatypes declared in one `declare-datatypes` must have distinct names, following SMT-LIB.
- Fixes crashes on builtin operators applied to too few arguments, and on several malformed literals and inputs.
- Fixes a bug where deleting a term could remove other live terms from the term table, so that syntactically equal terms were treated as distinct.
- The Eunoia builtin symbols beginning with `eo::` (e.g. `eo::add`, `eo::define`) are no longer supported in proofs or reference files, only in signatures. Following SMT-LIB, `:` is not a symbol character in proofs and reference files.
- `let` is no longer supported in proofs, which should use `define` for shared subterms. The option `--no-parse-let` now only applies to reference files.
- Fixes a bug in reference checking where `let` captured bound variables. Binding a variable inside a `let` whose term has that variable free is now an error, instead of possibly capturing the variable. Note that `eo::define` in signatures and `define` in proofs are macros and are not affected: substituting them in the scope of a binder captures the variable as before.
- Fixes a bug where tab, carriage return and newline characters in string literals and quoted symbols were silently dropped, e.g. `"a<TAB>b"` was read as `"ab"`, and bound variables `|a<TAB>b|` and `|ab|` were identified. Following cvc5, these characters are now an error in string literals, where they must be encoded as escape sequences, e.g. `\u{9}` for tab. In quoted symbols, they are now kept.
- Reference files are now required to contain exactly one `check-sat` or `check-sat-assuming` command. The commands after it are parsed, but do not impact the reference assertions, since they are not part of the query.
- `eo::gt` on binaries or hexadecimals now evaluates only if both have the same width.
- The list operators, e.g. `eo::list_concat`, now evaluate only if their arguments are values, i.e. contain no builtin operator or program application that failed to evaluate.
- Fixes `eo::extract` on binaries whose upper index is equal to the width, which is now cut to the last bit, as for strings.
- `eo::concat` of binaries whose widths, or strings whose lengths, add up to more than 2^32 - 1, and `eo::extract` of strings longer than 2^32 - 1 characters, are now errors instead of overflowing.
- Fixes a crash when applying an overloaded operator whose `:right-assoc-nil` terminator depends on its parameters.
- Fixes memory leaks when terms and literals are deleted.

ethos 0.2.5
===========

- Literal types must now be declared with `declare-consts` before type checking literals or builtin operators that return them. Missing rules produce a type error instead of silently assigning a dummy type. Boolean literals have the builtin type `Bool`, and `declare-consts <boolean>` is now rejected rather than accepted and ignored.
- Minor fixes to reference file parsing related to indexed identifiers.
- Reference files now support the SMT-LIB indexed bit-vector constants `(_ bv<numeral> <width>)`, which are read as the corresponding binary literal.
- Minor fixes to avoid crashes on malformed inputs.
- Fixes an issue where applications of an overloaded `define` with parameters were not beta-reduced.

ethos 0.2.4
===========

- Adds the optional `--require-proof-of-false` check, which requires the last proof step to prove `false` at assumption level zero.
- Adds builtin operators `eo::pow` (exponentiation), `eo::log` (integer logarithm), `eo::list_repeat` (repeat a list element a given number of times), and `eo::list_singleton_intro` (turn a term into a singleton list).
- Reference files now add the assumptions of `check-sat-assuming` commands to the set of reference assertions.
- Reference files now support `reset-assertions` and `reset`, which discard the reference assertions read so far, and parse and ignore any command whose name begins with `get-`, e.g. `get-model`.

ethos 0.2.3
===========

- The command `declare-parameterized-const` now forbids return types that contain parameters with non-ground type.
- Updates to the external plugin interface.
- The identifier `Type` is no longer treated as a keyword in proofs and reference files.
- The command `declare-sort` is now allowed in proof files.
- Adds the option `--reference-define-fun` to parse `define-fun` in reference files as Eunoia definitions instead of reference assertions.
- The builtin `eo::to_str` no longer prints rationals, decimals, or bitvectors. It now only evaluates on strings and numeral code points.
- Adds support for an attribute `:is_eq` to test whether a defined term is equal to another.
- Fixes a bug where the character code point `\u{30000}` was incorrectly
  treated as a valid code point.
- Fixes issue in the parser which did not guard for overflow of 32 bit unsigned
  values.
- Fixes an issue where non-ground nil terminators would not be properly computed for list construction operators with types where the element type is different from the return type of the operator.
- Fixes for evaluation of `:left-assoc-nil` and `:left-assoc-non-singleton-nil` operators.
- Variables `(eo::var s T)` are now considered ordinary terms, which are hence allowed in patterns.
- Fixes the implementation of `eo::list_minclude`, which had considered the arguments in opposite order.

ethos 0.2.2
===========

This release of Ethos is associated with the 1.3.2 release of the SMT solver cvc5.

- The attribute `:signature` to specify the argument and return types of programs is now required.
- Evaluation is now forbidden in types of parameters and in the argument types of programs.
- Higher-order applications of the form `(_ f t1 ...tn)` no longer desugar based on the desugaring policy for `f`.
- Adds builtin list operator `eo::list_singleton_elim` which converts singleton lists to their (single) element.
- Adds the operator annotation `:right-assoc-non-singleton-nil` (resp. `:left-assoc-non-singleton-nil`). This annotation is similar to `:right-assoc-nil` but additionally collapses singleton lists to their single elements.

ethos 0.2.1
===========

This release of Ethos is associated with the 1.3.1 release of the SMT solver cvc5.

- Removes support for `eo::match`, which was equivalent to invoking an auxiliary function. These auxiliary functions now should be defined explicitly.
- Adds builtin list operators `eo::list_diff` (difference) and `eo::list_inter` (intersection)
- Adds support for explicit conclusions to proof rules via `:conclusion-explicit`.
- Removes support for oracles and the command `declare-oracle-fun`. Custom extensions are now recommended to be added via the plugin feature, which provides an interface for custom evaluation (Plugin::hasEvaluation).
- Removes support for the commands `declare-type` and `define-type`, which were syntax sugar for declarations and definitions for terms returning types.
- We now reject proof rules whose conclusions contain free parameters *only* occurring in the types of arguments. Furthermore, free parameters in the types of arguments to proof rules are not bound when applying the proof rule.
- Adds `:arg-list` to denote variadic operators that expect a list of arguments passed to another variadic operator.


ethos 0.2.0
===========

This release of Ethos is associated with the 1.3.0 release of the SMT solver cvc5.

- Drops support for `:var`, `:implicit`, `:requires` and `:opaque` as *term* attributes. The recommended way of introducing function symbols with named arguments is via the command `declare-parameterized-const`, which now permits the latter three as parameter annotations. The parameters of a parameterized constants are no longer assumed to be implicit, and are explicit by default.
- Change the execution semantics when a program takes an unevalated term as an argument. In particular, we do not call user provided programs and oracles when at least argument could not be evaluated. This change was made to make errors more intuitive. Note this changes the semantics of programs that previously relied on being called on unevaluated terms.
- Change the semantics of a corner case of `eo::is_eq`. In particular, `eo::is_eq` now returns false if given two syntactically equivalent terms whose evaluation is stuck. This change also impacts the semantics of `eo::requires`, which evaluates to the third argument if and only if the first two arguments are syntactically equivalent *and* are fully evaluated.
- User programs, user oracles, and builtin operators that are unapplied are now considered unevaluated. This makes the type checker more strict and disallows passing them as arguments to other programs, which previously led to undefined behavior.
- In type checking, the free parameters in the types of parameters are now also bound when that parameter is instantiated.
- Changed the semantics of pairwise and chainable operators for a single argument, which now reduces to the neutral element of the combining operator instead of a parse error.
- The operator `eo::typeof` now fails to evaluate if the type of the given term is not ground.

- Adds support for the SMT-LIB `as` annotations for ambiguous functions and constants, i.e. those whose return type cannot be inferred from their argument types. Following SMT-LIB convention, ambiguous functions and constants are expected to be annotated with their *return* type using as.  Eunoia translates this into a type argument to the function. This policy is applied both for ambiguous datatype constructors and ambiguous functions and constants declared with `declare-parameterized-const`.
- The semantics for `eo::dt_constructors` is extended for instantiated parametric datatypes. For example calling `eo::dt_constructors` on `(List Int)` returns the list containing `cons` and `(as nil (List Int))`.
- The semantics for `eo::dt_selectors` is extended for annotated constructors. For example calling `eo::dt_selectors` on `(as nil (List Int))` returns the empty list.
- To support parameteric nil terminators, the operator `eo::nil` now always requires two arguments, the list operator and the desired type for the nil terminator.

- Adds support for dependent types for programs. The argument types of programs can now use `eo::quote` to specify an input parameter to that program.

- Adds builtin operators `eo::eq` and `eo::is_ok`.
- Adds builtin list operators `eo::list_rev`, `eo::list_erase`, `eo::list_erase_all`, `eo::list_setof` (returns the unique elements of the list), `eo::list_minclude` (multiset inclusion) and `eo::list_meq` (multiset equality).
- Added the option `--stats-all` to track the number of times side conditions are invoked.
- The option `--print-let` has been renamed to `--print-dag` and is now enabled by default. The printer is changed to use `eo::define` instead of `let`.
- The option `--binder-fresh`, which specified for fresh variables to be constructed when parsing binders, has been removed.
- Programs and oracles now are explicitly required to have at least one argument.
- Remove support for the explicit parameter annotation `eo::_`, which was used to provide annotations for implicit arguments to parameterized constants.
- Programs are now recommended to use the attribute `:signature` to specify the argument and return types.

ethos 0.1.1
===========

This release of Ethos is associated with the 1.2.1 release of the SMT solver cvc5.

- When parsing Eunoia signatures, decimals and hexidecimals are never normalized, variables in binders are always unique for their name and type, and let is never treated as a builtin way of specifying macros. The options `--no-normalize-dec`, `--no-normalize-hex`, `--binder-fresh`, and `--no-parse-let` now only apply when parsing proofs and reference files.
- Adds a new option `--normalize-num`, which also only applies when reference parsing. This option treats numerals as rationals, which can be used when parsing SMT-LIB inputs in logics where numerals are shorthand for rationals.
- Makes the `set-option` command available in proofs and Eunoia files.
- Adds `--include=X` and `--reference=X` to the command line interface for including (reference) files.
- Fixed the disambiguation of overloaded symbols that are not applied to arguments.
- Fixed the interpretation of operators that combine opaque and ordinary arguments.
- Fixed a bug in the evaluation of `eo::cons` for left associative operators, which would construct erroneous terms.
- Adds support for `eo::dt_constructors` which returns the list of constructors associated with a datatype, and `eo::dt_selectors` which returns the list of selectors associated with a datatype constructor. These operators make use of a type `eo::List`, which is now part of the background signature assumed by Ethos.
- Fixed parser for the singleton case of `declare-datatype`.

ethos 0.1.0
===========

This is the initial release of the Ethos proof checker.  Ethos implements the Eunoia logical framework which is a logical framework targeted at SMT solvers.  It allows users to define proof formats and write proofs.

This release of Ethos is associated with the 1.2.0 release of the SMT solver cvc5.  It can check the proofs generated by cvc5's native proof format `cpc`.  Ethos and Eunoia have reached a certain level of stability, but they are still under active development.

## Development Repository

https://github.com/cvc5/ethos

## Documentation

https://github.com/cvc5/ethos/blob/main/user_manual.md

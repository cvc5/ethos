set(ethos_test_file_list
    Bools.eo
    literals.eo
    simple-pf2.eo
    simple.eo
    bv-dep-type.eo
    quoted.eo
    simple-pf-implicit.eo
    requires.eo
    simple-pf.eo
    evaluate.eo
    simple-include.eo
    simple-program.eo
    generic-swap.eo
    or-list.eo
    or-list-null-term.eo
    or-repl-all.eo
    or-repl-all-basic.eo
    constant-eval.eo
    constant-eval-args.eo
    log.eo
    chainable.eo
    substitution.eo
    pf-substitution.pf
    substitution-binary-only.eo
    beta-reduce-define-fun.eo
    define-const-simple.eo
    naive-nary.eo
    sig-replAll.eo
    pf-sig-replAll.pf
    simple-sig.eo
    pf-simple-sig.eo
    simple-sig-2.eo
    pf-simple-sig-2.eo
    not_and.eo
    scopes.eo
    substitution-over-or.eo
    pf-substitution-over-or.pf
    pf-substitution-large.eo
    pairwise.eo
    overloading.eo
    evaluation.eo
    bv-concat.eo
    mixed-arith.eo
    eval-inc.eo
    arith-eval.eo
    pf-arith-eval.eo
    datatype-simple.eo
    quant.eo
    pf-quant.eo
    bv-type-strict.eo
    bv-literals.eo
    bv-eval.eo
    pf-haniel.eo
    premise-list-cong.eo
    premise-list-nary-cong.eo
    arith-rules-test.eo
    define-fun-dep-type.eo
    nat-type.eo
    use-match.eo
    match-simple.eo
    and-intro-old.eo
    strings-rules-test.eo
    ite-compile-test.eo
    theory-rewrite-native.eo
    par-dt.eo
    right-assoc-variants.eo
    rare-example.eo
    define-fun.alfc.eo
    quant-sk-small.alfc.eo
    Arith-rules.eo
    Arith-theory.eo
    Booleans-rules.eo
    Builtin-rules.eo
    Builtin-theory.eo
    Nary.eo
    Quantifiers-rules.eo
    Quantifiers-theory.eo
    Uf-rules.eo
    Utils.eo
    examples-booleans.pf
    examples-nary.eo
    premise-list-cong-2.eo
    premise-list-nary-cong-2.eo
    simple_uf.eo
    Strings-theory.eo
    Strings-programs.eo
    self-requires.eo
    bv-extract.eo
    Sets-theory.eo
    Datatypes-theory.eo
    str-eval.eo
    define-sort-iarray.eo
    axiom-implicit.eo
    match-variants.eo
    arity-overload.eo
    binder-ex.eo
    typeof.eo
    binder-subterm-share.eo
    or-concat-false.eo
    emptylist.eo
    premise-list-empty.eo
    overloading-as.eo
    conclusion-spec.eo
    var-binders-syntax.eo
    to_string.eo
    nground-nil-v3.eo
    ff-nil.eo
    or-variant.eo
    substitution-opaque.eo
    opaque-inst.eo
    opaque-inst2.eo
    mutual-rec.eo
    bv-extract-smt3.eo
    distinct_value_testers.eo
    gt_eval.eo
    let-binder-ex.eo
    assoc-partial-app.eo
    reset-builtins.cpc
    keyword-one-letter.eo
    quote-param-bound.eo
    expr-trie-prefix.eo
    expr-trie-overload.eo
    reset-reference.cpc
    quoted-symbol-whitespace.eo
    string-whitespace-not-dropped.eo
    define-capture.eo
    let-no-capture-reference.eo
    reference-attribute-no-value.pf
    skolemize-v1.eo
    skolemize-v2.eo
    overloading-arith.eo
    overloading-binder.eo
    sorry.eo
    disamb-arith.eo
    opaque-inline.eo
    implicit-then-var.eo
    is_eq.eo
    simple-reference.eo
    reference-definitions.eo
    reference-definitions-forall.eo
    simple-quant-reference.eo
    simple-lra-reference.eo
    check-sat-assuming-reference.eo
    reference-query-commands.eo
    reference-reset-assertions.eo
    reference-commands-after-check-sat.pf
    reference-indexed-opaque.eo
    reference-bv-constant.eo
    reference-par-dt.eo
    left-cons.eo
    overload-standalone.eo
    datatypes-split-rule.eo
    singular-datatype.eo
    singular-par-datatype.eo
    simul-overload.eo
    bang-lex.eo
    segfault-98.eo
    eo-add-non-first-class.eo
    unstuck-eval-bv-example.eo
    param-dt-parse.eo
    param-dt-parse-amb-fun.eo
    as-return-non-amb.eo
    as-return-overload.eo
    datatypes-split-rule-param.eo
    datatypes-split-rule-param-uinst.eo
    nested-requires.eo
    pairwise-singleton.eo
    quote-opaque.eo
    quote-requires.eo
    set-empty-amb.eo
    const-array.eo
    type-var-exists.eo
    array-ext-implicit-type-infer.eo
    define-scope-attr.eo
    is-eq-tests.eo
    eo-arg-ex.eo
    pow-list-repeat.eo
    list-ops-new.eo
    double-list.eo
    list-param-immediate.eo
    eo-definitions-test.eo
    conclusion-explicit-cases.eo
    rule-all-cases.eo
    nground-nil-ex.eo
    list-nth-non-list.eo
    eo-list-ops.eo
    eo-list-ops-napply.eo
    eval-issue-273.eo
    curry-nary.eo
    arg-list-cong.eo
    arg-list-distinct-elim.eo
    or-no-desugar.eo
    further-notes-attr.eo
    list-non-singleton.eo
    list-non-singleton-left.eo
    premise-list-non-singleton.eo
    premise-list-non-singleton-left.eo
    premise-list-param-op.eo
    premise-list-overload-after.eo
    binder-non-singleton.eo
    arg-list-non-singleton.eo
    arg-list-no-nil.eo
    overload-reuse-step-name.eo
    code-point-oob.eo
    max-code-point-default.eo
    homogeneous-list-ops.eo
    quant-sk-type.eo
    fwd-decl-nground.eo
    require-proof-of-false.eo
    concat-width-max.eo
    overload-param-nil.eo
)

# Signature files (*.eo) are read only with --parse-signature.
macro(ethos_sig_opt file)
  if("${file}" MATCHES "\\.eo$")
    set(ethos_sig_arg --parse-signature)
  else()
    set(ethos_sig_arg)
  endif()
endmacro()

macro(ethos_test file)
  ethos_sig_opt(${file})
  add_test(
    NAME ${file}
    COMMAND $<TARGET_FILE:ethos> ${ethos_sig_arg} ${CMAKE_CURRENT_LIST_DIR}/${file}
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
  )
  set_tests_properties(${file} PROPERTIES TIMEOUT 40)
endmacro()

macro(ethos_fail_test file regex)
  ethos_sig_opt(${file})
  add_test(
    NAME ${file}
    COMMAND
      ${CMAKE_COMMAND}
      "-DTEST_BINARY=$<TARGET_FILE:ethos>"
      "-DTEST_ARGS=${ethos_sig_arg}"
      "-DTEST_FILE=${CMAKE_CURRENT_LIST_DIR}/${file}"
      "-DTEST_WORKDIR=${CMAKE_SOURCE_DIR}"
      "-DEXPECT_REGEX=${regex}"
      -P ${CMAKE_CURRENT_LIST_DIR}/expect_error.cmake
  )
  set_tests_properties(${file} PROPERTIES TIMEOUT 40)
endmacro()

# a test that is expected to fail when run with the given command line options
macro(ethos_fail_test_opts file regex)
  ethos_sig_opt(${file})
  add_test(
    NAME ${file}
    COMMAND
      ${CMAKE_COMMAND}
      "-DTEST_BINARY=$<TARGET_FILE:ethos>"
      "-DTEST_ARGS=${ethos_sig_arg};${ARGN}"
      "-DTEST_FILE=${CMAKE_CURRENT_LIST_DIR}/${file}"
      "-DTEST_WORKDIR=${CMAKE_SOURCE_DIR}"
      "-DEXPECT_REGEX=${regex}"
      -P ${CMAKE_CURRENT_LIST_DIR}/expect_error.cmake
  )
  set_tests_properties(${file} PROPERTIES TIMEOUT 40)
endmacro()

# a test that is run with the given command line options
macro(ethos_test_opts file)
  ethos_sig_opt(${file})
  add_test(
    NAME ${file}
    COMMAND $<TARGET_FILE:ethos> ${ethos_sig_arg} ${ARGN} ${CMAKE_CURRENT_LIST_DIR}/${file}
    WORKING_DIRECTORY ${CMAKE_SOURCE_DIR}
  )
  set_tests_properties(${file} PROPERTIES TIMEOUT 40)
endmacro()

# a signature file is rejected without --parse-signature
add_test(
  NAME no-parse-signature-fail
  COMMAND
    ${CMAKE_COMMAND}
    "-DTEST_BINARY=$<TARGET_FILE:ethos>"
    "-DTEST_FILE=${CMAKE_CURRENT_LIST_DIR}/simple.eo"
    "-DTEST_WORKDIR=${CMAKE_SOURCE_DIR}"
    "-DEXPECT_REGEX=is read only with --parse-signature"
    -P ${CMAKE_CURRENT_LIST_DIR}/expect_error.cmake
)
set_tests_properties(no-parse-signature-fail PROPERTIES TIMEOUT 40)

ethos_test_opts(max-code-point-unicode.eo --max-code-point=0x10FFFF)
ethos_test_opts(max-code-point-ascii.eo --max-code-point=127)
ethos_test_opts(reference-define-fun-macro.eo --reference-define-fun=macro)
ethos_test_opts(reference-define-fun-macro-reset.eo --reference-define-fun=macro)

add_test(
  NAME max-code-point-invalid-fail.eo
  COMMAND
    ${CMAKE_COMMAND}
    "-DTEST_BINARY=$<TARGET_FILE:ethos>"
    "-DTEST_ARGS=--parse-signature;--max-code-point=0x110000"
    "-DTEST_FILE=${CMAKE_CURRENT_LIST_DIR}/max-code-point-invalid-fail.eo"
    "-DTEST_WORKDIR=${CMAKE_SOURCE_DIR}"
    "-DEXPECT_REGEX=invalid value for --max-code-point"
    -P ${CMAKE_CURRENT_LIST_DIR}/expect_error.cmake
)
set_tests_properties(max-code-point-invalid-fail.eo PROPERTIES TIMEOUT 40)
ethos_fail_test_opts(reference-define-fun-invalid-fail.eo
                     "invalid value for --reference-define-fun"
                     --reference-define-fun=lambda)

foreach(file ${ethos_test_file_list})
  ethos_test(${file})
endforeach()

ethos_fail_test(as-return-non-amb-fail.eo
                "Encountered bad type for as")
ethos_fail_test(as-return-overload-fail.eo
                "Encountered bad type for as")
ethos_fail_test(as-return-non-ground-fail.eo
                "Expected a ground type for as")
ethos_fail_test(datatypes-duplicate-name-fail.eo
                "Datatype D is declared more than once")
ethos_fail_test(premise-list-non-singleton-fail.eo
                "A step of rule first failed to check")
ethos_fail_test(premise-list-no-nil-fail.eo
                "Expected an n-ary operator with a ground nil terminator for")
ethos_fail_test(premise-list-overload-fail.eo
                "Expected a symbol that is not overloaded for :premise-list")
ethos_fail_test(premise-list-overload-as-fail.eo
                "Expected a symbol that is not overloaded for :premise-list")
ethos_fail_test(overload-chainable-fail.eo
                "Expected a symbol that is not overloaded for :chainable")
ethos_fail_test(overload-pairwise-fail.eo
                "Expected a symbol that is not overloaded for :pairwise")
ethos_fail_test(overload-arg-list-fail.eo
                "Expected a symbol that is not overloaded for :arg-list")
ethos_fail_test(overload-binder-fail.eo
                "Expected a symbol that is not overloaded for :binder")
ethos_fail_test(overload-binder-as-fail.eo
                "Expected a symbol that is not overloaded for :binder")
ethos_fail_test(overload-define-fail.eo
                "Cannot define g, since the symbol is already bound")
ethos_fail_test(overload-let-binder-fail.eo
                "Expected a symbol that is not overloaded for :let-binder")
ethos_fail_test(premise-list-non-formula-fail.eo
                "Expected an operator that takes formulas as its elements for")
ethos_fail_test(premise-list-non-ground-nil-fail.eo
                "Expected an n-ary operator with a ground nil terminator for")
ethos_fail_test(concat-width-limit-fail.eo
                "eo::concat of binaries whose widths add up to 4294967296")
ethos_fail_test(parser-overflow-declare-sort.eo
                "Numerals must fit into 32-bit unsigned integers")
ethos_fail_test(check-sat-assuming-reference-fail.eo
                "was not part of the referenced assertions")
ethos_fail_test(reference-reset-assertions-fail.eo
                "was not part of the referenced assertions")
ethos_fail_test(reference-define-fun-equation-fail.pf
                "was not part of the referenced assertions")
ethos_fail_test(reference-define-fun-forall-fail.eo
                "was not part of the referenced assertions")
ethos_fail_test(reference-define-fun-capture-fail.eo
                "The assumption @captured was not part of the referenced assertions")
ethos_fail_test(reference-assert-after-check-sat-fail.pf
                "The assumption @p1 was not part of the referenced assertions")
ethos_fail_test(let-proof-fail.cpc
                "let is not supported in proofs")
ethos_fail_test(eo-proof-fail.cpc
                "Eunoia builtin symbols .eo::. are not supported in proofs")
ethos_fail_test(eo-define-proof-fail.cpc
                "Eunoia builtin symbols .eo::. are not supported in proofs")
ethos_fail_test(eo-reference-fail.eo
                "Eunoia builtin symbols .eo::. are not supported in reference files")
ethos_fail_test(eo-declared-proof-fail.cpc
                "Eunoia builtin symbols .eo::. are only supported in signatures")
ethos_fail_test(eo-declare-proof-fail.cpc
                "Eunoia builtin symbols .eo::. are only supported in signatures")
ethos_fail_test(eo-declare-reference-fail.eo
                "Eunoia builtin symbols .eo::. are only supported in signatures")
ethos_fail_test(program-proof-fail.cpc
                "The command program is only supported in signatures")
ethos_fail_test(declare-rule-proof-fail.cpc
                "The command declare-rule is only supported in signatures")
ethos_fail_test(define-reference-fail.eo
                "Expected Eunoia command, got `define`")
ethos_fail_test_opts(let-reference-fail.eo
                     "let is not supported in reference files when the option --no-parse-let is set"
                     --no-parse-let)
ethos_fail_test_opts(reference-define-fun-macro-capture-fail.eo
                     "Expanding the definition of P would capture the variable"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-nested-capture-fail.eo
                     "Expanding the definition of S would capture the variable"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-ho-fail.eo
                     "The definition of P is used as an argument"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-partial-fail.eo
                     "The definition of Q is applied to 1 arguments, but has 2"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-overload-fail.eo
                     "The symbol P has the name of a definition"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-overload-decl-fail.eo
                     "The definition of P has the name of another symbol"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-reset-query-fail.eo
                     "The symbol P has the name of a definition"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-binder-args-fail.eo
                     "Expanding the definition of M would capture the variable"
                     --reference-define-fun=macro)
ethos_fail_test_opts(reference-define-fun-macro-binder-param-fail.eo
                     "Expanding the definition of M would capture the variable"
                     --reference-define-fun=macro)
ethos_fail_test(let-capture-reference-fail.eo
                "is bound in the scope of a let whose term has it as a free variable")
ethos_fail_test(let-binder-capture-reference-fail.eo
                "is bound in the scope of a let whose term has it as a free variable")
ethos_fail_test(let-unary-apply-reference-fail.eo
                "Non-function b as head of APPLY")
ethos_fail_test(paren-mismatch-fail.eo
                "Mismatched parentheses in SMT-LIBv2 term")
ethos_fail_test(reference-no-query-fail.pf
                "Expected check-sat or check-sat-assuming in reference file")
ethos_fail_test(reference-multiple-query-fail.pf
                "Reference files with multiple check-sat or check-sat-assuming commands are not supported")
ethos_fail_test(reference-define-fun-no-binder-fail.eo
                "Expected symbol 'forall' to be defined as a binder")
ethos_fail_test(reference-define-const-equation-fail.pf
                "was not part of the referenced assertions")
ethos_fail_test(reference-push-pop.eo
                "Expected Eunoia command, got .push.")
ethos_fail_test(reference-define-fun-rec.eo
                "Expected Eunoia command, got .define-fun-rec.")
ethos_fail_test(reference-define-funs-rec.eo
                "Expected Eunoia command, got .define-funs-rec.")
ethos_fail_test(check-sat-assuming-non-bool.eo
                "Expression of unexpected type")
ethos_fail_test(require-proof-of-false-last-step.eo
                "last proof step did not prove false at assumption level zero")
ethos_fail_test(require-proof-of-false-no-step.eo
                "last proof step did not prove false at assumption level zero")
ethos_fail_test(require-proof-of-false-nested.eo
                "last proof step did not prove false at assumption level zero")
ethos_fail_test(nullary-arrow-type.eo
                "Error: .*nullary-arrow-type.eo:[0-9]+.[0-9]+: Expected a return type")
ethos_fail_test(apply-no-operator.eo
                "Error: .*apply-no-operator.eo:[0-9]+.[0-9]+: Expected an operator for _")
ethos_fail_test(reference-apply-no-operator.eo
                "Error: .*reference-apply-no-operator.smt2:[0-9]+.[0-9]+: Expected an operator for _")
ethos_fail_test(reference-apply-no-operator-head.eo
                "Error: .*reference-apply-no-operator-head.smt2:[0-9]+.[0-9]+: Expected an operator for _")
ethos_fail_test(assume-push-unclosed.pf
                "Error: .*assume-push-unclosed.pf:[0-9]+.[0-9]+: This file did not preserve assumption scope")
ethos_fail_test(declare-consts-twice.eo
                "Error: .*declare-consts-twice.eo:[0-9]+.[0-9]+: Cannot set type rule for kind NUMERAL")
ethos_fail_test(declare-consts-missing-numeral.eo
                "Message: No type rule declared for literal kind NUMERAL; use declare-consts")
ethos_fail_test(declare-consts-missing-string.eo
                "Message: No type rule declared for literal kind STRING; use declare-consts")
ethos_fail_test(declare-consts-missing-numeral-result.eo
                "Message: No type rule declared for literal kind NUMERAL; use declare-consts")
ethos_fail_test(declare-consts-missing-string-result.eo
                "Message: No type rule declared for literal kind STRING; use declare-consts")
ethos_fail_test(declare-consts-boolean.eo
                "Error: .*declare-consts-boolean.eo:[0-9]+.[0-9]+: Cannot set a type rule for kind BOOLEAN")
ethos_fail_test(requires-arity-fail.eo
                "Error: .*requires-arity-fail.eo:[0-9]+.[0-9]+: A step of rule r failed to check")
ethos_fail_test(list-op-arity-fail.eo
                "Error: .*list-op-arity-fail.eo:[0-9]+.[0-9]+: A step of rule r failed to check")
ethos_fail_test(reference-include-fail.pf
                "was not part of the referenced assertions")
ethos_fail_test(string-control-char-fail.eo
                "Control characters other than whitespace are not permitted in string literals")
ethos_fail_test(string-literal-whitespace-fail.eo
                "Illegal string character, whitespace other than space must be encoded")
ethos_fail_test(string-nul-fail.eo
                "Control characters other than whitespace are not permitted in string literals")
ethos_fail_test(quoted-symbol-nul-fail.eo
                "Illegal character in quoted symbol")
ethos_fail_test(quoted-symbol-control-char-fail.eo
                "Illegal character in quoted symbol")
ethos_fail_test(quoted-symbol-backslash-fail.eo
                "Illegal character in quoted symbol")
ethos_fail_test(rational-no-digits-fail.eo
                "Could not find symbol -/5")
ethos_fail_test(decimal-no-digits-fail.eo
                "Could not find symbol -.5")
ethos_fail_test(reference-bv-zero-width-fail.eo
                "Error: .*reference-bv-zero-width-fail.smt2:[0-9]+.[0-9]+: Bit-vector literals must have positive width")
ethos_fail_test(include-missing-fail.eo
                "Error: .*include-missing-fail.eo:[0-9]+.[0-9]+: Cannot include file")
ethos_fail_test(let-binder-param-fail.eo
                "The constructors given by :let-binder cannot depend on parameters")
ethos_fail_test(quote-param-bound-fail.eo
                "Unexpected value of quoted child #2")
ethos_fail_test(var-one-arg-fail.eo
                "Expected two arguments to eo::var")
ethos_fail_test(var-unchecked-fail.eo
                "Expected two arguments to eo::var")
ethos_fail_test(extract-arity-fail.eo
                "Error: .*extract-arity-fail.eo:[0-9]+.[0-9]+: A step of rule r failed to check")
ethos_fail_test(hex-extract-print-fail.eo
                "Expression: .f #b01111.")
ethos_fail_test(include-dir-fail.eo
                "Error: .*include-dir-fail.eo:[0-9]+.[0-9]+: Cannot include file")
ethos_fail_test(reset-signature-fail.eo
                "Error: .*reset-signature-fail.eo:[0-9]+.[0-9]+: Cannot use reset in signature files")

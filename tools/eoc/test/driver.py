#!/usr/bin/env python3
"""Exercise rule listing and selection of semantics across builds."""

from pathlib import Path
import contextlib
import importlib.util
import io
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


EOC = Path(__file__).resolve().parents[1]


def load_eoc_driver():
    """tools/eoc/driver.py, loaded under a name of its own.

    This file is itself named driver.py, so `import driver` is not the way to
    reach it: under unittest discovery this module is already cached under that
    name by the time a test runs, and the import would hand back the tests.
    Loading the driver from its path under another name is what keeps the two
    apart whichever way the suite is started -- as a script, as CI does, or
    discovered. Importing it is also what puts compiler/ on sys.path, which is
    where sem_compile is.
    """
    spec = importlib.util.spec_from_file_location("eoc_driver", EOC / "driver.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


class RuleListing(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        # A listing must need only the driver, its output helper, and input.
        # In particular, sem_compile.py and plugins/ are deliberately absent.
        for source in (EOC / "driver.py", EOC / "compiler" / "report.py"):
            shutil.copyfile(source, self.root / source.name)

    def run_listing(self, name):
        return subprocess.run(
            [sys.executable, "-B", str(self.root / "driver.py"),
             "list-rules", name],
            cwd=self.root, capture_output=True, text=True,
        )

    def test_includes_order_and_duplicates(self):
        (self.root / "main.eo").write_text(
            '(declare-rule first () :conclusion true)\n'
            '(include "nested.eo")\n'
            '(declare-rule last () :conclusion true)\n'
        )
        (self.root / "nested.eo").write_text(
            '(declare-rule nested () :conclusion true)\n'
            '(include "main.eo")\n'
            '(declare-rule first () :conclusion true)\n'
        )
        before = {p.name: p.read_bytes() for p in self.root.iterdir()}
        result = self.run_listing("main.eo")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "first\nnested\nlast\n")
        self.assertEqual(result.stderr, "")
        self.assertEqual(
            {p.name: p.read_bytes() for p in self.root.iterdir()}, before)

    def test_missing_include_is_a_diagnostic(self):
        (self.root / "main.eo").write_text('(include "missing.eo")\n')
        result = self.run_listing("main.eo")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertIn("error: input file not found", result.stderr)
        self.assertNotIn("Traceback", result.stderr)

    def test_directory_is_a_diagnostic(self):
        result = self.run_listing(".")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertIn("error:", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


class SemanticsSelection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.driver = load_eoc_driver()
        import sem_compile
        cls.compiler = sem_compile

    def test_selected_semantics_survive_build(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            semantics = root / "Custom.eos"
            shutil.copyfile(EOC / "test" / "semantics.eos", semantics)
            smt_semantics = root / "CustomSmt.eos"
            shutil.copyfile(EOC / "semantics" / "smt.eos", smt_semantics)
            binary = root / "ethos-eoc"
            binary.touch()
            explicit_lean = root / "explicit.lean"
            explicit_lean.write_text("-- caller's termination clauses\n")
            compile_sets = self.compiler.compile_to_files

            def build(pipeline):
                # CMake regenerates the shipped sets in the same locations
                # used by the selected sets. Model that overwrite directly.
                compile_sets(out_dir=str(root))

            def selected_sets(sets, without=()):
                return compile_sets(sets, out_dir=str(root), without=without)

            def run(pipeline, *args, **kwargs):
                self.assertFalse(kwargs["build_first"])
                for path in (pipeline.defs_file, pipeline.desugar_defs):
                    self.assertIn("Custom.eos", path.read_text())
                self.assertIn("CustomSmt.eos", pipeline.smt_defs_file.read_text())
                if override_lean:
                    self.assertEqual(pipeline.lean_config, explicit_lean)
                else:
                    self.assertIn("Custom.eos", pipeline.lean_config.read_text())

            commands = (
                (["vc", "input.eo", "rule"], "run_vc"),
                (["lean", "input.eo", "rule"], "run_lean"),
                (["desugar", "input.eo"], "run_desugar"),
                (["trim-defs", "input.eo", "rule"], "run_trim_only"),
                (["batch", "vc", "input.eo", "rule"], "run_vc"),
            )
            for command, method in commands:
                for no_build, override_lean in ((False, False), (True, True)):
                    with self.subTest(command=command[0], no_build=no_build):
                        options = ["--build-dir", str(root), "--skip-cvc5",
                                   "--semantics", str(semantics),
                                   "--smt-semantics", str(smt_semantics)]
                        if no_build:
                            options.append("--no-build")
                        if override_lean:
                            options.extend(["--lean-config", str(explicit_lean)])
                        with mock.patch.object(self.driver.Pipeline, "build",
                                               autospec=True, side_effect=build) as built, \
                             mock.patch.object(self.compiler, "compile_to_files",
                                               side_effect=selected_sets), \
                             mock.patch.object(self.driver.Pipeline, method,
                                               autospec=True, side_effect=run):
                            self.assertEqual(self.driver.main(command + options), 0)
                            self.assertEqual(built.call_count, int(not no_build))


class LocalNatives(unittest.TestCase):
    """Named expressions supplied by the input and target, per compilation."""

    @classmethod
    def setUpClass(cls):
        load_eoc_driver()
        import sem_compile
        cls.compiler = sem_compile

    def compile(self, source, target=""):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "example.eos").write_text(source)
            (root / "target.eos").write_text(target)
            # Deliberately name the input first. It can use the target's names.
            sets = [(str(root / "example.eos"), False),
                    (str(root / "target.eos"), True)]
            self.compiler.compile_to_files(sets, out_dir=temp)
            return tuple((root / f).read_text() for f in
                         ("user_defs.eo", "lean_native.lean", "smt_vc_native.smt2"))

    def test_named_values_in_both_backends(self):
        source = r"""
(declare-native key () :op "\"@pick\"")
(declare-native field ((i <nat>)) :is ("str_concat" "prefix" ("n_to_str" i)))
(define-symbol first () :term (UConst "key" Bool))
(define-symbol second () :term (UConst ("field" "n_zero") Bool))
"""
        target = r'(declare-native prefix () :op "\"@field_\"")'
        eo, lean, smt = self.compile(source, target)
        self.assertIn('($native_apply_0 "key")', eo)
        self.assertIn('($native_apply_1 "field" $native_n_zero)', eo)
        self.assertIn('def native_key : native_String := (native_string_lit "@pick")', lean)
        self.assertIn('(define-fun key () String "@pick")', smt)
        self.assertIn('(native_str_concat native_prefix (native_str_from_int '
                      '(native_nat_to_int _arg0)))', lean)
        self.assertIn('(str.++ prefix (str.from_int (nat.to_int _arg0)))', smt)
        self.assertNotIn("wrong_apply_sel_id", lean + smt)
        _, lean, smt = self.compile(source.replace("@pick", "@next"), target)
        self.assertIn('"@next"', lean)
        self.assertIn('"@next"', smt)
        self.assertNotIn('"@pick"', lean + smt)
        _, lean, smt = self.compile("")
        self.assertNotIn("native_key", lean)
        self.assertNotIn("define-fun key ", smt)

    def test_default_target_keys(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            self.compiler.compile_to_files(out_dir=temp)
            lean = (root / "lean_native.lean").read_text()
            smt = (root / "smt_vc_native.smt2").read_text()
            for key in ("div_by_zero", "mod_by_zero", "qdiv_by_zero", "oob_seq_nth"):
                self.assertIn(f'def native_{key}_id : native_String := '
                              f'(native_string_lit "@{key}")', lean)
                self.assertIn(f'(define-fun {key}_id () String "@{key}")', smt)
            self.assertNotIn("@/_by_zero", smt)

    def test_literals_do_not_introduce_dependencies(self):
        _, _, smt = self.compile(r"""
(declare-native x () :op "\"@x\"")
(declare-native label () :op "\"x\"")
""")
        self.assertIn('; $native label Vc\n', smt)
        self.assertNotRegex(smt, r'(?m)^; \$native (?!x ).*\bx\b')

    def test_invalid_declarations(self):
        key = r'(declare-native key () :op "\"@key\"")'
        for source, target, message in (
            (key, key, "already declared"),
            (key, '(declare-native value () :is "key")', "unknown native key"),
            ('(declare-native streq () :op "0")', "", "already declared"),
            ('(declare-native key () :op "unknown")', "", "expected a native literal"),
            ('(declare-native key () :is "missing")', "", "unknown native missing"),
            ('(declare-native key () :is ("str_concat" "str_c0"))', "", "takes 2 arguments"),
            ('(declare-native key () :is ("n_to_str" "str_c0"))', "", "expects Nat"),
            (key + '\n(define-symbol a () :term ("key" 0))', "", "takes 0 arguments"),
            ('(define-symbol a () :term "key")', "", "there is no native"),
        ):
            with self.subTest(source=source, target=target):
                err = io.StringIO()
                with contextlib.redirect_stderr(err), self.assertRaises(SystemExit):
                    self.compile(source, target)
                self.assertIn(message, " ".join(err.getvalue().split()))


class Features(unittest.TestCase):
    """What a run may go without, see compiler/sem_features.py."""

    @classmethod
    def setUpClass(cls):
        load_eoc_driver()
        import sem_compile
        import sem_features
        cls.compiler = sem_compile
        cls.features = sem_features

    def compile(self, smt_text=None, without=()):
        """The signature of the SMT-LIB semantics, compiled."""
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            smt = root / "smt.eos"
            smt.write_text(smt_text or self.shipped())
            with contextlib.redirect_stdout(io.StringIO()):
                self.compiler.compile_to_files([(str(smt), True)],
                                               out_dir=temp, without=without)
            return (root / "smt_defs.eo").read_text()

    @staticmethod
    def shipped():
        return (EOC / "semantics" / "smt.eos").read_text()

    def refused(self, message, run):
        """That `run` stops with an error holding `message`."""
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit):
            run()
        self.assertIn(message, " ".join(err.getvalue().split()))

    def test_marks_are_of_a_feature(self):
        # The plugins read the marks, and one that no run excludes would be
        # passed over there. A semantics file needs none.
        mark = re.compile(r"(?m)^\s*(?:;|--|//)\s+\$(?:begin|else|end)\b(.*)$")
        marked = set()
        for path in sorted((EOC.parents[1] / "plugins").rglob("*")):
            if path.suffix in (".eo", ".eos", ".lean", ".smt2"):
                of = {m.strip() for m in mark.findall(path.read_text())}
                if path.suffix == ".eos":
                    self.assertEqual(of, set(), path.name)
                marked |= of
        self.assertEqual(marked, set(self.features.FEATURES))

    def test_the_head_says_what_is_excluded(self):
        # What a set compiles to is otherwise the same: the stages are what
        # leave a feature out. The heading names the file, which is another
        # each time.
        def said_of(text):
            return [line for line in
                    text[text.index("; $eoc-"):].split("\n") if line != ";"]
        whole = said_of(self.compile())
        self.assertFalse([l for l in whole if "$eoc-exclude feature" in l])
        for feature in self.features.FEATURES:
            with self.subTest(without=feature):
                said = f"; $eoc-exclude feature {feature}"
                text = said_of(self.compile(without=[feature]))
                self.assertIn(said, text)
                self.assertEqual([l for l in text if l != said], whole)

    def test_a_theory_is_no_feature(self):
        self.refused("there is no feature called arrays;",
                     lambda: self.compile(without=["arrays"]))

    def test_an_unknown_feature_is_an_error(self):
        self.refused("there is no feature called datatype;",
                     lambda: self.compile(
                         "(define-feature datatype :exclude)\n"
                         + self.shipped()))

    def test_an_excluded_feature_is_no_symbol_left_out(self):
        # It is counted as the feature it is.
        def said_of(more):
            with tempfile.TemporaryDirectory() as temp:
                path = Path(temp) / "input.eos"
                path.write_text(
                    (EOC / "test" / "propositional.eos").read_text() + more)
                [(config, _)] = self.compiler.compile_all([(str(path), False)])
            return self.compiler.summary(config)
        self.assertEqual(said_of(""), "3 symbols, 1 feature")
        self.assertEqual(said_of("(define-symbol and () :exclude)\n"),
                         "4 symbols, 1 feature; 1 left out")

    def test_a_type_may_be_another_under_a_second_name(self):
        # It is a macro over what it stands for, and no constant of its own.
        text = self.compile()
        self.assertIn("(define $tsm_Array ((x1 $smt_Type) (x2 $smt_Type)) "
                      "($tsm_Map x1 x2))", text)
        self.assertIn("(define $tsm_String () ($tsm_Seq $tsm_Char))", text)
        self.assertNotIn("$emb_tsm.Array", text)
        self.refused("a type that says :alias is the type it names",
                     lambda: self.compile(
                         self.shipped() + "(define-sort Text ()\n"
                         "  :alias (Seq Char) :wf \"true\")\n"))

    def test_what_a_native_names_is_said(self):
        # A native is text of a backend, so what it builds is in no block.
        # The block that calls it says so, and the head says which programs
        # the natives call.
        text = self.compile()
        self.assertRegex(text, r'\n; -- \$smtx_re_canonical\n'
                               r'\(echo "eoc-needs .*\$vsm_Char"\)\n')
        self.assertRegex(text, r"\n; \$eoc-native-calls .*\$smtx_map_lookup ")

    def test_a_type_may_give_a_program_a_case(self):
        # The case is the type's and the program declares what it binds, so
        # equality names no regular language and can still be given one.
        text = self.compile()
        self.assertIn("(($eoc_case_$smtx_model_eval_= ($vsm_RegLan r1) "
                      "($vsm_RegLan r2))", text)
        equality = text.split("(program $smtx_model_eval_=\n", 1)[1]
        equality = equality.split("\n)", 1)[0]
        self.assertIn("(r1 $smt_RegLan)", equality)
        self.assertNotIn("$vsm_RegLan", equality)
        self.refused("an aggregate, and $smtx_none is neither",
                     lambda: self.compile(
                         self.shipped() + "(define-sort Text ()\n"
                         "  :case () ($smtx_none Text) \"true\")\n"))

    def test_a_symbol_may_say_what_applying_it_is(self):
        # The cases given an aggregate stand after every symbol's and before
        # the general one of an application, and one of the evaluator evaluates
        # the terms it binds itself. No other case names the evaluator.
        given = """
(section "A binder that is applied")
(define-symbol lambda ((s <string>) (T SmtType) (F SmtTerm))
  :typeof none
  :case ((s <string>) (T SmtType) (x1 SmtTerm) (x2 SmtTerm))
    ($smtx_typeof (apply (lambda s T x1) x2))
    ("ite" ("Teq" ($smtx_typeof x2) T) ($smtx_typeof x1) none)
  :value %s
  :case ((M SmtModel) (s <string>) (T SmtType) (x1 SmtTerm) (x2 SmtTerm))
    ($smtx_model_eval M (apply (lambda s T x1) x2))
    ($smtx_model_eval ("model_push" M s T ($smtx_model_eval M x2)) x1))
"""
        text = self.compile(self.shipped() + given % "smt.not_value")
        self.assertIn("(($eoc_case_$smtx_model_eval M "
                      "($sm_apply ($sm_lambda s T x1) x2))", text)
        self.assertIn("(($eoc_case_$smtx_typeof "
                      "($sm_apply ($sm_lambda s T x1) x2))", text)
        self.refused("is the aggregate this case is a part of",
                     lambda: self.compile(
                         self.shipped() + given % "($smtx_model_eval M F)"))


class ArgumentsBeforeBuild(unittest.TestCase):
    """What is wrong with the command line is said without building first.

    A cmake --build of a cold build directory takes minutes, so a run whose
    arguments cannot be acted on at all must not reach one; see main. Each case
    here is one such run, and what each asserts is that the build was never
    called.
    """

    @classmethod
    def setUpClass(cls):
        cls.driver = load_eoc_driver()

    def refuses_without_building(self, argv):
        """What the run came to, the build having been asserted not to run."""
        with tempfile.TemporaryDirectory() as temp:
            options = ["--build-dir", temp, "--skip-cvc5"]
            with mock.patch.object(self.driver.Pipeline, "build",
                                   autospec=True) as built, \
                 contextlib.redirect_stderr(io.StringIO()) as err:
                try:
                    code = self.driver.main(argv + options)
                except SystemExit as stop:
                    code = stop.code
            self.assertEqual(built.call_count, 0)
            return code, err.getvalue()

    def test_batch_with_no_rules(self):
        code, _ = self.refuses_without_building(["batch", "vc", "input.eo"])
        self.assertEqual(code, 2)

    def test_lean_with_no_target(self):
        code, _ = self.refuses_without_building(["lean", "input.eo"])
        self.assertEqual(code, 2)

    def test_lean_all_with_a_target(self):
        code, _ = self.refuses_without_building(
            ["lean", "--all", "input.eo", "rule"])
        self.assertEqual(code, 2)

    def test_semantics_under_the_wrong_option(self):
        # The SMT-LIB semantics is the target of the compilation, so naming it
        # as an input's is a role it cannot stand in; see check_semantics.
        code, err = self.refuses_without_building(
            ["vc", "input.eo", "rule",
             "--semantics", str(EOC / "semantics" / "smt.eos")])
        self.assertEqual(code, 1)
        self.assertIn("is given two roles", err)


class TranslationChecks(unittest.TestCase):
    """What a rule asks of its arguments, as translation_checks compiles it
    into $eo_translatable_rule_args from the kinds the desugar stage writes
    and the :args of the semantics. The signature is written here in the
    shape that stage gives it, so no build is needed."""

    @classmethod
    def setUpClass(cls):
        cls.driver = load_eoc_driver()

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name) / "signature.eo"

    def compile(self, rules, rule_args=(), *, whole_signature=True,
                kinds_said=True):
        """The cases compiled for a signature declaring each (rule, kinds)."""
        lines = []
        for rule, kinds in rules:
            lines.append(f"(declare-const $emb_r.{rule} $eo_Rule)")
            if kinds_said:
                lines.append(f"; $eoc-rule-arg-kinds {rule} {' '.join(kinds)}"
                             .rstrip())
        lines.append(self.driver.TRANSLATION_CHECKS_NEEDLE)
        self.path.write_text("\n".join(lines) + "\n")
        self.driver.translation_checks(self.path, list(rule_args),
                                       whole_signature=whole_signature)
        text = self.path.read_text()
        self.assertNotIn(self.driver.TRANSLATION_CHECKS_NEEDLE, text)
        program = text[text.index("(program $eo_translatable_rule_args"):]
        return program[:program.index("\n)\n")]

    def case(self, program, rule):
        """The case of `rule` that is not its fallback, its pattern and the
        line of its body, or None."""
        lines = program.splitlines()
        for i, line in enumerate(lines):
            if line.startswith(f"  (($eo_translatable_rule_args $emb_r.{rule} ("):
                return line + "\n" + lines[i + 1]
        return None

    def test_types_say_list_and_type(self):
        program = self.compile([("chain", ["list", "list"]),
                                ("witness", ["type", "term", "term"])])
        self.assertIn("($eo_translatable_list a1) ($eo_translatable_list a2)",
                      program)
        self.assertIn("($eo_translatable_type a1)", program)
        self.assertIsNotNone(self.case(program, "chain"))
        self.assertIn("(($eo_translatable_rule_args $emb_r.chain args) "
                      "$native_false)", program)

    def test_terms_only_has_no_case(self):
        program = self.compile([("contra", []), ("refl", ["term"])])
        self.assertIsNone(self.case(program, "contra"))
        self.assertIsNone(self.case(program, "refl"))

    def test_args_overrides_the_types(self):
        program = self.compile([("nth_unit", ["term"]), ("chain", ["list"])],
                               [("nth-unit", ["wf_elem"])])
        self.assertIn("($eo_translatable_wf_elem a1)",
                      self.case(program, "nth_unit"))
        self.assertIn("($eo_translatable_list a1)", self.case(program, "chain"))

    def test_args_of_another_arity_is_an_error(self):
        with self.assertRaisesRegex(RuntimeError, "gives 2 kind"):
            self.compile([("nth_unit", ["term"])],
                         [("nth-unit", ["wf_elem", "term"])])

    def test_args_of_an_unknown_kind_is_an_error(self):
        with self.assertRaisesRegex(RuntimeError, "does not define"):
            self.compile([("nth_unit", ["term"])], [("nth-unit", ["nope"])])

    def test_args_of_an_undeclared_rule(self):
        # A reduced signature has nothing to say of a rule it does not declare;
        # over a whole signature the semantics misnames it.
        program = self.compile([("refl", ["term"])],
                               [("nth-unit", ["wf_elem"])],
                               whole_signature=False)
        self.assertIsNone(self.case(program, "nth_unit"))
        with self.assertRaisesRegex(RuntimeError, "does not declare"):
            self.compile([("refl", ["term"])], [("nth-unit", ["wf_elem"])])

    def test_rules_without_kinds_is_an_error(self):
        with self.assertRaisesRegex(RuntimeError, "eoc-rule-arg-kinds"):
            self.compile([("chain", ["list"])], kinds_said=False)

    def test_kinds_and_arity_are_read_from_the_template(self):
        template = self.driver.TRANSLATION_CHECKS.read_text()
        self.assertEqual(sorted(self.driver.translation_check_kinds(template)),
                         ["list", "term", "type", "wf_elem", "wf_term"])
        self.assertEqual(self.driver.translation_check_max_args(template), 10)


if __name__ == "__main__":
    unittest.main()

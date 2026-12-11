#!/usr/bin/env python3
"""
Unified driver for the optional Eunoia-to-SMT2/Lean compilation pipeline.

This is the canonical source-tree entrypoint for the EOC workflow.
"""

from __future__ import annotations

import argparse
import os
import re
import shlex
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Iterable, Optional

# The compiler's modules are under compiler/. A listing copied out of the
# tree has report.py beside the driver instead, see tools/eoc/test/driver.py,
# so the driver's own directory is searched first.
sys.path.insert(0, str(Path(__file__).resolve().parent / "compiler"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import report  # noqa: E402


SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent.parent
DEFAULT_FINAL_OUT_DIR = SCRIPT_DIR / "out"
LEAN_CALC_PLACEHOLDER = "$EO_CALC$"

# The signature-wide Lean files written by the lean subcommand, in module
# dependency order. Each entry is (source relative to <build dir>/out/plugins,
# path written under <final out dir>/lean). The per-rule files under
# lean/Proofs/Rules/ are published separately, see
# publish_generated_lean_rule_outputs.
#
# Every one of them is rendered by the lean-meta stage rather than copied from
# the plugin source tree, including the ones whose resource carries no
# generated text: the stage emits the part of the native layer the compilation
# of the input reaches, and SmtEval.lean, Logos.lean, SmtTyping.lean and
# SmtModel.lean are where that part comes out. See LeanMetaReduce::loadNativeDefs.
#
# The path is where the file stands in the package it is installed into, so
# that publishing is what says the layout and installing is a copy of the tree.
# It is not a Lean package that builds on its own: the generated modules import
# <Calc>.Proofs.CheckerCore and <Calc>.Proofs.RuleSupport.Support, which the
# compiler never writes and which belong to that package. The proof-side
# modules stand under Proofs/, which is what the import <Calc>.Proofs.Rules.
# <Rule> lines RuleLemmas.lean carries name; everything else stands at the
# root, where its name already is its import.
LEAN_OUTPUTS: tuple[tuple[str, str], ...] = (
    ("lean_meta/lean_meta_checker_gen.lean", "Logos.lean"),
    ("lean_meta/lean_meta_checker_term_gen.lean", "LogosTerm.lean"),
    ("lean_meta/lean_meta_checker_term_order_gen.lean", "LogosTermOrder.lean"),
    ("lean_meta/lean_meta_parser_gen.lean", "Parser.lean"),
    ("lean_meta/lean_meta_smt_eval_gen.lean", "SmtEval.lean"),
    ("lean_meta/lean_meta_smt_real_gen.lean", "SmtReal.lean"),
    ("lean_meta/lean_meta_smt_syntax_gen.lean", "SmtSyntax.lean"),
    ("lean_meta/lean_meta_smt_typing_gen.lean", "SmtTyping.lean"),
    ("lean_meta/lean_meta_smt_translate_gen.lean", "SmtTranslate.lean"),
    ("lean_meta/lean_meta_cmd_translation_gen.lean", "CmdTranslation.lean"),
    ("lean_meta/lean_meta_smt_model_defs_gen.lean", "SmtModelDefs.lean"),
    ("lean_meta/lean_meta_smt_value_order_gen.lean", "SmtValueOrder.lean"),
    ("lean_meta/lean_meta_smt_model_gen.lean", "SmtModel.lean"),
    ("lean_meta/lean_meta_spec_gen.lean", "Spec.lean"),
    ("lean_meta/lean_meta_rule_lemmas_gen.lean", "Proofs/RuleLemmas.lean"),
)

# What the lean subcommand says of the Lean it wrote, beside it rather than in it
# since installing is a copy of the tree: the types and values it has, the
# operators by their number of indices, the rules of each kind of step, and the
# features it goes without. See LeanMetaReduce::printContents.
LEAN_CONTENTS = ("lean_meta/lean_meta_contents_gen.json", "lean-contents.json")

DECLARE_RULE_RE = re.compile(r"^\(declare-rule\s+([^\s(]+)")
INCLUDE_RE = re.compile(r'^\(include\s+"([^"]+)"\s*\)')
# What the head of a signature written in the deep embedding says to a stage,
# as against what its blocks say about the model. A line is `; $eoc-<what>`
# and then its words; see head_lines in tools/eoc/compiler/sem_compile.py, which
# is what writes them, and DefsFile::read, which reads the ones about the shape
# of the file.
DEFS_HEAD = "; $eoc-"
DEFS_BLOCK = "; -- "

# What has to survive the trimming whatever the rule at hand reaches, said as
# the deps of the echo the desugar stage writes, see Pipeline.desugar. Nothing
# in a trimmed signature names these: what asks for them is the template of the
# stage that reads what this run produces.
#
# The embedding's own type language, which every stage is written over.
EMBED_DEPS = "$eot_Bool $eot_Type $eot_fun_type $eot_apply $eo_mk_apply"

DESUGAR_VC_DEPS = (
    f"{EMBED_DEPS} "
    "$smtx_typeof_value $smtx_model_update $smtx_model_eval_apply "
    # What a verification condition asks of the model is said by the SMT-LIB
    # template rather than by the EO layer, see plugins/smt_meta/smt_meta.smt2.
    # The two it says it of have to survive whether or not the rule at hand
    # asks both -- a rule with no premises asks only one -- and so do the three
    # the question is phrased with, which nothing in the trimmed EO reaches.
    "$eo_model_sat $eo_model_unsat "
    "$eo_to_smt $smtx_typeof $smtx_model_eval"
)

# The symbols of the *input* the Lean backend reaches for by name, which a run
# over one rule therefore also trims to, see run_lean: saying it twice is what
# would let the two drift. A calculus need not declare either.
LEAN_INPUT_DEPS = ("and", "=>")

# What the Lean backend asks of the model beside the type language above.
LEAN_DEPS = (
    f"{EMBED_DEPS} "
    "$eo_eq $eo_ite $eo_requires $eo_and $eo_to_smt $smtx_model_eval "
    "$eo_checker_is_refutation"
)

LEAN_ALL_DEPS = (
    f"{LEAN_DEPS} "
    # A run over the whole signature names only the first of the two, since it
    # trims nothing away for the second to be kept from.
    f"{LEAN_INPUT_DEPS[0]} $eot_UConst $eot_USort "
    "$smtx_typeof $smtx_typeof_value $smtx_value_canonical "
    "$smtx_type_default $emb_UOp"
)

LEAN_SINGLE_DEPS = (
    f"{LEAN_DEPS} "
    f"{' '.join(LEAN_INPUT_DEPS)} $eot_UConst $eot_USort "
    "$smtx_model_eval_apply $smtx_typeof $smtx_typeof_value "
    "$smtx_value_canonical $smtx_type_default $emb_UOp"
)


# What the generated Lean has whatever rules it is compiled for, beside what those
# reach: the nil and the type that the generated proof parser expands
# parameterized n-ary syntax with, and the lookup of a premise, which the
# hand-written proofs about the checker name and a rule with no premises does
# not call.
LEAN_KEPT_PROGS = ["$eo_nil", "$eo_typeof", "$eo_state_proven_nth"]


def defined_names(path: Path) -> list[str]:
    """What the programs, definitions and declarations of a stage file define,
    in the order it gives them."""
    return dedupe_preserve_order(re.findall(
        r"^\((?:program|define|declare-[\w-]+) ([^\s()]+)",
        path.read_text(), re.M))


def read_defs_head(path: Path) -> list[list[str]]:
    """What the head of a signature written in the deep embedding says, one
    line to a thing, each as the words it is written with; see DEFS_HEAD."""
    said: list[list[str]] = []
    for line in path.read_text().splitlines():
        if line.startswith(DEFS_BLOCK):
            break
        if line.startswith(DEFS_HEAD):
            said.append(line[2:].split())
    return said


def resolve_path_arg(path_arg: str, *, cwd: Path) -> Path:
    candidate = Path(path_arg).expanduser()
    if candidate.is_absolute():
        return candidate.resolve()
    return (cwd / candidate).resolve()


def strip_comment(line: str) -> str:
    return line.split(";", 1)[0].strip()


def dedupe_preserve_order(items: Iterable[str]) -> list[str]:
    seen: set[str] = set()
    ordered: list[str] = []
    for item in items:
        if item in seen:
            continue
        seen.add(item)
        ordered.append(item)
    return ordered


def input_base_name(input_file: Path) -> str:
    """The name of the calculus an input file compiles.

    This is the file name up to its first dot, so that a qualifier may be
    appended to the name of a calculus without renaming what it produces.
    """
    return input_file.name.split(".", 1)[0]


def lean_calc_name(input_file: Path) -> str:
    """What the generated Lean calls the calculus, where a run names nothing.

    A run that installs the Lean into a package says the name of that package
    with --calc-name, since that is what the imports of the installed tree have
    to say; this is what an input alone gives.
    """
    parts = re.findall(r"[A-Za-z0-9]+", input_base_name(input_file))
    if not parts:
        return "EoCalc"
    calc = "".join(part[:1].upper() + part[1:] for part in parts)
    if not calc[0].isalpha():
        calc = f"Calc{calc}"
    return calc


def discover_rules(input_file: Path) -> list[str]:
    seen_files: set[Path] = set()
    seen_rules: set[str] = set()
    ordered_rules: list[str] = []

    def visit(path: Path) -> None:
        resolved = path.resolve()
        if resolved in seen_files:
            return
        if not resolved.exists():
            raise RuntimeError(f"input file not found while scanning rules: {resolved}")
        seen_files.add(resolved)
        for raw_line in resolved.read_text().splitlines():
            line = strip_comment(raw_line)
            if not line:
                continue
            include_match = INCLUDE_RE.match(line)
            if include_match:
                include_path = resolve_path_arg(include_match.group(1), cwd=resolved.parent)
                visit(include_path)
                continue
            declare_match = DECLARE_RULE_RE.match(line)
            if declare_match:
                rule_name = declare_match.group(1)
                if rule_name not in seen_rules:
                    seen_rules.add(rule_name)
                    ordered_rules.append(rule_name)

    visit(input_file)
    return ordered_rules


def read_rules(path: Path) -> list[str]:
    rules = []
    for line in path.read_text().splitlines():
        rule = line.strip()
        if not rule or rule.startswith("#"):
            continue
        rules.append(rule)
    return rules


def replace_all(path: Path, replacements: list[tuple[str, str]]) -> None:
    text = path.read_text()
    for old, new in replacements:
        text = text.replace(old, new)
    path.write_text(text)


def inline_called_blocks(path: Path, include_name: str,
                         include_path: Path) -> None:
    """Answer an include with the blocks of a file that the caller calls.

    A set says the nil predicate of every n-ary symbol it gives semantics to,
    and a run compiles one signature, which may declare none of them: the
    signature this stage wrote is what says which are wanted. So a block is put
    in where the file it is going into applies the program that block defines,
    and left out otherwise -- a program over a symbol the signature never
    declared would name what nothing declares and the file would not parse.

    A block is `; -- NAME` and the program under it, blocks being separated by
    a blank line, which is how every generated signature is laid out; see
    Block.render in tools/eoc/compiler/sem_lang.py.
    """
    marker = f'(include "{include_name}")'
    text = path.read_text()
    kept = []
    for block in include_path.read_text().split("\n\n"):
        found = re.search(r"^\(program (\S+)", block, re.M)
        if found is not None and f"({found.group(1)} " in text:
            kept.append(block.strip("\n"))
    path.write_text(text.replace(marker, "\n\n".join(kept)))


def inline_include(path: Path, include_name: str, include_path: Path) -> None:
    marker = f'(include "{include_name}")'
    replacement = include_path.read_text()
    text = path.read_text()
    text = text.replace(marker, replacement)
    path.write_text(text)


def splice_matching_line(path: Path, needle: str, replacement_path: Path) -> None:
    replacement = replacement_path.read_text()
    if replacement and not replacement.endswith("\n"):
        replacement += "\n"
    out_lines: list[str] = []
    for line in path.read_text().splitlines(keepends=True):
        if needle in line:
            out_lines.append(replacement)
        else:
            out_lines.append(line)
    path.write_text("".join(out_lines))


TRANSLATION_CHECKS = REPO_ROOT / "plugins" / "model_smt" / "translation_checks.eo"
TRANSLATION_CHECKS_NEEDLE = '(echo "include translation_checks")'
TRANSLATION_CHECKS_MARK = ";$EO_TRANSLATABLE_RULE_ARGS_CASES$"


def translation_check_kinds(template: str) -> list[str]:
    """The kinds a rule may ask of an argument: the programs
    $eo_translatable_<kind> of the template that take one argument of any type
    to a native Boolean. Adding one there is adding a kind."""
    return re.findall(
        r"^\(program \$eo_translatable_(\w+) [^\n]*\n\s*:signature \(T\) \$native_Bool",
        template, re.M)


def translation_check_max_args(template: str) -> int:
    """The most arguments a case of $eo_translatable_rule_args can bind: as
    many as the template declares parameters a1, a2, ... of that program."""
    program = re.search(r"^\(program \$eo_translatable_rule_args\b.*?:signature",
                        template, re.M | re.S)
    if program is None:
        raise RuntimeError(
            f"{TRANSLATION_CHECKS} defines no $eo_translatable_rule_args")
    n = 0
    while re.search(rf"\(a{n + 1} T{n + 1}\)", program.group(0)):
        n += 1
    return n


def translation_checks(path: Path, rule_args: list[tuple[str, list[str]]],
                       *, whole_signature: bool) -> None:
    """Splice the translation side conditions of a proof into a signature.

    They are plugins/model_smt/translation_checks.eo, together with one pair
    of cases of $eo_translatable_rule_args for each rule that asks of some
    argument more than that it be a `term`: what the kinds it asks ask of its
    arguments, and false for any other number of them. They stand where the
    desugar stage left `include translation_checks`, after both the checker
    and the model, since they are over both.

    What a rule asks of an argument is first what the argument's type says,
    which the desugar stage writes beside the rule's declaration as
    `; $eoc-rule-arg-kinds <rule> <kind>...`: an EO list is a `list`, a type
    is a `type`, and anything else is a `term` (see finalizeRule in
    plugins/desugar/desugar_checker.cpp). The input's semantics says otherwise
    of a rule with :args (see rule_args in tools/eoc/compiler/sem_lang.py),
    which is for what no type says, such as `wf_elem`, and gives one kind to
    each of the rule's arguments. A rule whose arguments are all a `term` and
    that the semantics says nothing of has no case: the default asks that
    each argument, whatever their number, be one.

    A rule the signature does not declare has no case: a signature trimmed to
    other rules has nothing to say of it. Over a whole signature that is a
    rule the semantics misnames, and it is an error.
    """
    template = TRANSLATION_CHECKS.read_text()
    kinds = translation_check_kinds(template)
    max_args = translation_check_max_args(template)
    text = path.read_text()
    declared = set(re.findall(r"^\(declare-const \$emb_r\.(\S+) \$eo_Rule\)",
                              text, re.M))
    # what each rule's arguments' types ask, in the order it is declared
    inferred: dict[str, list[str]] = {
        m[0]: m[1].split() for m in re.findall(
            r"^; \$eoc-rule-arg-kinds (\S+)(.*)$", text, re.M)}
    # Without them every rule would ask only for terms, which is conservative
    # but not what the rules ask; a desugar stage that no longer writes them
    # is to be noticed rather than fallen back on.
    if declared and not inferred:
        raise RuntimeError(
            f"{report.rel(path)} declares proof rules but says nothing of "
            f"what their arguments are (`; $eoc-rule-arg-kinds`, see "
            f"finalizeRule in plugins/desugar/desugar_checker.cpp)")
    said: dict[str, list[str]] = {}
    for rule, asks in rule_args:
        name = rule.replace("-", "_")
        if name not in declared:
            if whole_signature:
                raise RuntimeError(
                    f"the semantics says :args of the rule {rule}, which "
                    f"the signature does not declare")
            continue
        unknown = [k for k in asks if k not in kinds]
        if unknown:
            raise RuntimeError(
                f"{rule}: :args names {' '.join(unknown)}, which "
                f"{TRANSLATION_CHECKS.relative_to(REPO_ROOT)} does not "
                f"define; the kinds are {' '.join(kinds)}")
        if name in inferred and len(asks) != len(inferred[name]):
            raise RuntimeError(
                f"{rule}: :args gives {len(asks)} kind(s), and the rule "
                f"takes {len(inferred[name])} argument(s)")
        said[name] = asks
    cases: list[str] = []
    for name in list(inferred) + [r for r in said if r not in inferred]:
        asks = said.get(name, inferred.get(name))
        if name not in said and all(k == "term" for k in asks):
            continue
        if len(asks) > max_args:
            raise RuntimeError(
                f"{name}: asks of {len(asks)} arguments; at most "
                f"{max_args} are supported, as many as "
                f"$eo_translatable_rule_args declares in {TRANSLATION_CHECKS}")
        pattern = "$emb_al.nil"
        for i in reversed(range(len(asks))):
            pattern = f"($emb_al.cons a{i + 1} {pattern})"
        body = f"($eo_translatable_{asks[-1]} a{len(asks)})"
        for i in reversed(range(len(asks) - 1)):
            body = f"($native_and ($eo_translatable_{asks[i]} a{i + 1}) {body})"
        cases.append(f"  ; -- {name}\n"
                     f"  (($eo_translatable_rule_args $emb_r.{name} {pattern})\n"
                     f"    {body})\n"
                     f"  (($eo_translatable_rule_args $emb_r.{name} args) $native_false)\n")
    if TRANSLATION_CHECKS_MARK not in template:
        raise RuntimeError(f"{TRANSLATION_CHECKS} has no {TRANSLATION_CHECKS_MARK}")
    checks = template.replace(TRANSLATION_CHECKS_MARK + "\n", "".join(cases))
    replace_all(path, [(TRANSLATION_CHECKS_NEEDLE, checks.rstrip("\n"))])


class Pipeline:
    def __init__(
        self,
        build_dir: Path,
        final_out_dir: Path,
        jobs: int,
        cvc5: Optional[Path],
        solve_args: list[str],
        defs_file: Optional[Path] = None,
        smt_defs_file: Optional[Path] = None,
        lean_config: Optional[Path] = None,
        desugar_defs: Optional[Path] = None,
    ):
        self.build_dir = build_dir.resolve()
        self.final_out_dir = final_out_dir.resolve()
        self.jobs = jobs
        self.cvc5 = cvc5
        self.solve_args = list(solve_args)
        self.defs_file = defs_file.resolve() if defs_file else None
        # The SMT-LIB semantics the stage is to read, where a run names one
        # rather than leaving it the one the plugin ships with.
        self.smt_defs_file = (smt_defs_file.resolve() if smt_defs_file
                              else None)
        self.lean_config = lean_config.resolve() if lean_config else None
        # What the input's semantics say to the desugar stage, which is the
        # nil predicate of each n-ary symbol whose nil is not ground. The
        # stage's template names them with an include and this answers it; a
        # run that names no semantics has none. See plugins/desugar/desugar.eos.
        self.desugar_defs = desugar_defs.resolve() if desugar_defs else None
        # What the head of that file said, read once; see defs_head.
        self._head: Optional[list[list[str]]] = None
        self.binary = self.build_dir / "ethos-eoc"
        # The maximum code point, which every stage is given: each reads the
        # string literals of its input with it, and the last writes it as the
        # value of the constant eo::max_code_point is. None leaves it the
        # default of SMT-LIB.
        self.max_code_point: Optional[str] = None
        # The programs the rust stage is not to cache the results of
        # (ethos-eoc --rust-no-cache).
        self.rust_no_cache: list[str] = []
        # And those it is to cache although it would not (--rust-cache).
        self.rust_cache: list[str] = []
        # The features of the embedding the run goes without, which the
        # semantics say and every stage is told, since each has a template
        # that writes something for them; see
        # tools/eoc/compiler/sem_features.py.
        self.without: list[str] = []
        self.stage_out_dir = self.final_out_dir
        self.plugin_out_dir = self.build_dir / "out" / "plugins"

    def run(
        self,
        cmd: list[str],
        *,
        quiet: bool = False,
        cwd: Optional[Path] = None,
    ) -> None:
        stdout = subprocess.DEVNULL if quiet else None
        subprocess.run(
            cmd,
            cwd=str(cwd or self.build_dir),
            check=True,
            stdout=stdout,
        )

    def format_cmd(self, cmd: list[str]) -> str:
        return shlex.join(cmd)

    def build(self) -> None:
        # ethos-eoc is built by the standalone plugins/ project; configure the
        # build directory against it if this has not been done yet
        if not (self.build_dir / "CMakeCache.txt").exists():
            self.run(
                [
                    "cmake",
                    "-S",
                    str(REPO_ROOT / "plugins"),
                    "-B",
                    str(self.build_dir),
                ],
                cwd=REPO_ROOT,
            )
        self.run(
            ["cmake", "--build", ".", "--target", "ethos-eoc", f"-j{self.jobs}"]
        )

    def ethos(self, args: Iterable[str], *, quiet: bool = False) -> None:
        mcp = ([f"--max-code-point={self.max_code_point}"]
               if self.max_code_point is not None else [])
        without = [f"--without={f}" for f in self.without]
        self.run([str(self.binary), *mcp, *without, *args], quiet=quiet)

    def ensure_cvc5(self) -> Path:
        if self.cvc5 is None:
            raise RuntimeError(
                "cvc5 executable not found; pass --skip-cvc5 or --cvc5=/path/to/cvc5"
            )
        return self.cvc5

    def cvc5_validate_cmd(self, filename: Path, *, sygus: bool = False) -> list[str]:
        cmd = [str(self.ensure_cvc5()), str(filename), "--parse-only"]
        if sygus:
            cmd.append("--lang=sygus")
        return cmd

    def cvc5_solve_cmd(self, filename: Path, *, sygus: bool = False) -> list[str]:
        cmd = [str(self.ensure_cvc5()), str(filename)]
        if sygus:
            cmd.append("--lang=sygus")
        cmd.extend(self.solve_args)
        return cmd

    def validate_smt(self, filename: Path, *, sygus: bool = False) -> None:
        self.run(self.cvc5_validate_cmd(filename, sygus=sygus))

    def solve_smt(self, filename: Path, *, sygus: bool = False) -> None:
        self.run(self.cvc5_solve_cmd(filename, sygus=sygus))

    def relative_input_from_out(self, input_name: str) -> str:
        target = Path(input_name)
        if not target.is_absolute():
            target = self.build_dir / target
        try:
            return os.path.relpath(str(target), str(self.stage_out_dir))
        except ValueError:
            return str(target)

    def binary_path_arg(self, filename: Path) -> str:
        resolved = filename.resolve()
        try:
            return str(resolved.relative_to(self.build_dir))
        except ValueError:
            return str(resolved)

    def plugin_generated(self, relative_path: str) -> Path:
        return self.plugin_out_dir / relative_path

    def clean_generated_lean_rule_outputs(self) -> None:
        plugin_rule_dir = self.plugin_out_dir / "lean_meta" / "rules"
        if not plugin_rule_dir.exists():
            return
        for child in plugin_rule_dir.iterdir():
            if child.is_file() and child.name.startswith("lean_meta_rule_") and child.name.endswith("_gen.lean"):
                child.unlink()

    def publish_generated_lean_rule_outputs(self, lean_dir: Path) -> None:
        """Publish the file of each rule the run compiled.

        These go under lean/Proofs/Rules, where they stand in the package they
        are installed into, as the rest of the published tree does; see
        LEAN_OUTPUTS.
        """
        plugin_rule_dir = self.plugin_out_dir / "lean_meta" / "rules"
        final_rule_dir = lean_dir / "Proofs" / "Rules"
        if not plugin_rule_dir.exists():
            return
        rule_files = sorted(plugin_rule_dir.glob("lean_meta_rule_*_gen.lean"))
        if not rule_files:
            return
        final_rule_dir.mkdir(parents=True, exist_ok=True)
        for rule_file in rule_files:
            rule_name = rule_file.name[len("lean_meta_rule_") : -len("_gen.lean")]
            if not rule_name:
                continue
            module_name = rule_name[:1].upper() + rule_name[1:]
            shutil.copyfile(rule_file, final_rule_dir / f"{module_name}.lean")

    def materialize_lean_calc(self, lean_dir: Path, calc_name: str) -> None:
        for lean_file in lean_dir.rglob("*.lean"):
            replace_all(lean_file, [(LEAN_CALC_PLACEHOLDER, calc_name)])

    def stage_name(self, input_name: str) -> str:
        return input_base_name(Path(input_name)).lower()

    def trim_defs(self, input_name: str, targets: list[str], output_file: Path,
                  optional: tuple[str, ...] = ()) -> Path:
        """Trim the input to the targets, and to those of `optional` that it
        defines."""
        temp_trim = self.stage_out_dir / "temp_trim.eo"
        temp_trim.parent.mkdir(parents=True, exist_ok=True)
        pieces = [f'(include "{self.relative_input_from_out(input_name)}")\n']
        pieces.extend(self.defs_depends())
        for target in targets:
            pieces.append(f'(echo "trim-defs {target}")\n')
        for target in optional:
            pieces.append(f'(echo "trim-defs-if {target}")\n')
        temp_trim.write_text("".join(pieces))
        try:
            self.ethos(["--plugin.trim-defs", self.binary_path_arg(temp_trim)], quiet=True)
            output_file.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.plugin_generated("trim_defs/trim_gen.eo"), output_file)
            return output_file
        finally:
            if temp_trim.exists():
                temp_trim.unlink()

    def defs_head(self) -> list[list[str]]:
        """What the head of the signature of the input says, one line to a
        thing, each as the words it is written with.

        The compiler knows what a stage has to be told about a signature it
        wrote -- what the compilation has no place for, and what each block
        names of the input -- so it says it above the first block rather than
        leaving it to be read back out of the blocks, which would be taking the
        file apart a second way. See head_lines in
        tools/eoc/compiler/sem_compile.py.
        """
        if self.defs_file is None:
            return []
        if self._head is None:
            self._head = read_defs_head(self.defs_file)
        return self._head

    def defs_excludes(self) -> list[tuple[str, str]]:
        """What the signature of the input leaves out of the compilation.

        A set may say that the compilation has no place for one of its
        entities, e.g. a proof-level symbol SMT-LIB gives no meaning, so
        rather than a model the set says :exclude. The desugar
        stage is what drops what they name, see Desugar::echo, so they are
        collected here and given to it.

        Each is returned as the kind it excludes, one of rule, method or
        symbol, and the name of what it excludes. A feature of the embedding
        is no entity of the input and every stage is told of one, see without.
        """
        return [(w[1], w[2]) for w in self.defs_head()
                if w[0] == "$eoc-exclude" and w[1] != "feature"]

    def defs_rule_args(self) -> list[tuple[str, list[str]]]:
        """What each proof rule of the input asks of its arguments, as the
        rule and the kinds it gives, one to an argument. See
        translation_checks, which compiles them."""
        return [(w[1], w[2:]) for w in self.defs_head()
                if w[0] == "$eoc-rule-args"]

    def defs_excluded_rules(self) -> set[str]:
        """Those of the exclusions that are proof rules.

        The compilation has nothing to say about such a rule: no verification
        condition to generate and no Lean file to write. So a run over every
        rule of the input leaves it out, and a run that names it says why
        rather than failing further down.
        """
        return {name for kind, name in self.defs_excludes() if kind == "rule"}

    def defs_depends(self) -> list[str]:
        """What trim-defs must keep for the model of each symbol to make sense.

        A block of the signature of the input may name a symbol of that input,
        as the transformation of @quantifiers_skolemize names forall in the
        pattern it matches. Trimming the input to one proof rule has to keep
        such a symbol, or the case the model-smt stage emits for the block
        would name something the trimmed signature no longer declares.

        The blocks the set writes for the *desugar* stage are said here on the
        same terms, since they are spliced into a trimmed signature too, see
        inline_called_blocks: the nil predicate of str.++ names seq.empty, and
        the run that keeps the one has to keep the other. See head_lines in
        tools/eoc/compiler/sem_compile.py, which is what writes both.
        """
        return ['(echo "trim-defs-cmd (depends %s)")\n' % " ".join(w[1:])
                for w in self.defs_head() if w[0] == "$eoc-depends"]

    def lean_deps(self, deps: str) -> str:
        """What a trimmed signature keeps for the Lean and the Rust: `deps`, and
        the programs the natives name in their own text, e.g. the lookup in a
        map. The head of the definitions says those, and one that a calculus
        does not have is nothing to keep."""
        named = {n for w in self.defs_head() if w[0] == "$eoc-native-calls"
                 for n in w[1:]}
        return " ".join([deps, *sorted(named.difference(deps.split()))])

    def desugar(
        self,
        input_name: str,
        output_file: Path,
        *,
        use_vc_plugin: bool,
        deps: Optional[str],
        plugin_label: Optional[str],
        natives: str = "embed",
    ) -> Path:
        import sem_compile

        option = "--plugin.desugar-vc" if use_vc_plugin else "--plugin.desugar"
        args = [option]
        # What the signature of the input leaves out of the compilation, which
        # this stage is what applies, see defs_excludes.
        excludes = self.defs_excludes()
        temp_excludes = self.stage_out_dir / "temp_excludes.eo"
        if excludes:
            temp_excludes.parent.mkdir(parents=True, exist_ok=True)
            temp_excludes.write_text(
                "".join('(echo "eoc-exclude %s %s")\n' % e for e in excludes)
            )
            args.append(f"--include={self.binary_path_arg(temp_excludes)}")
        args.append(input_name)
        try:
            self.ethos(args, quiet=True)
        finally:
            if excludes and temp_excludes.exists():
                temp_excludes.unlink()
        output_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(self.plugin_generated("desugar/eo_desugar_gen.eo"), output_file)
        replacements: list[tuple[str, str]] = []
        if deps is not None:
            replacements.append(
                ("eo-desugar-vc-deps" if use_vc_plugin else "eo-desugar-deps", deps)
            )
        if plugin_label is not None:
            replacements.append(
                ("eo-desugar-vc" if use_vc_plugin else "eo-desugar", plugin_label)
            )
        if replacements:
            replace_all(output_file, replacements)
        inline_include(
            output_file,
            "eo_desugar_native.eo",
            self.plugin_generated("desugar/eo_desugar_native.eo"),
        )
        inline_include(
            output_file,
            "native_embed.eo",
            self.plugin_generated("desugar/native_embed.eo"),
        )
        # The natives themselves, which that file names rather than declaring:
        # they are compiled from plugins/desugar/natives.eos, so the include it
        # carries is answered here, once its own text is in.
        #
        # Which of the two the natives are answered with is what the eo-meta
        # backend is: `embed` gives each the operator it forwards to, and `eo`
        # gives it the Eunoia it is, so that what comes out is a signature
        # stated over the Eunoia primitives plugins/desugar/eo.eos names and no
        # others. See render_natives in tools/eoc/compiler/sem_compile.py.
        inline_include(
            output_file,
            "native_defs.eo",
            Path(sem_compile.EO_DEFS_TARGET if natives == "eo"
                 else sem_compile.NATIVE_DEFS_TARGET),
        )
        # The nil predicates the input's semantics say, on the same terms. A
        # run that names no semantics has none to put here, and the include is
        # answered with nothing rather than left for ethos to fail on: what
        # then reaches a case is a call to a program nothing defines, which is
        # what the stage would have left behind before this file existed.
        if self.desugar_defs is not None:
            inline_called_blocks(
                output_file, "user_desugar.eo", self.desugar_defs)
        else:
            replace_all(output_file, [('(include "user_desugar.eo")', "")])
        return output_file

    def model_smt(self, input_file: Path, output_file: Path, *,
                  checks: bool = False,
                  whole_signature: bool = False) -> Path:
        # The signature of the input written in the deep embedding, which says
        # what its symbols mean to the model. This stage alone reads it, so it
        # is named here rather than being part of the input; see "model-smt" in
        # tools/eoc/docs/proof-pipeline.md.
        args = ["--plugin.model-smt"]
        if self.defs_file is not None:
            args.append(f"--semantics={self.binary_path_arg(self.defs_file)}")
        if self.smt_defs_file is not None:
            args.append(
                f"--smt-semantics={self.binary_path_arg(self.smt_defs_file)}")
        args.append(self.binary_path_arg(input_file))
        self.ethos(args, quiet=True)
        output_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(input_file, output_file)
        splice_matching_line(
            output_file,
            'include model_smt',
            self.plugin_generated("model_smt/model_smt_gen.eo"),
        )
        # The translation side conditions of a proof, which a backend that
        # checks proofs compiles beside the checker; a verification condition
        # asks nothing of them.
        if checks:
            translation_checks(output_file, self.defs_rule_args(),
                               whole_signature=whole_signature)
        else:
            replace_all(output_file, [(TRANSLATION_CHECKS_NEEDLE, "")])
        return output_file

    def smt_meta(
        self,
        input_file: Path,
        output_file: Path,
        *,
        sygus: bool,
        validate_with_cvc5: bool,
        solve_with_cvc5: bool,
    ) -> Path:
        option = "--plugin.smt-meta-sygus" if sygus else "--plugin.smt-meta"
        self.ethos([option, self.binary_path_arg(input_file)], quiet=True)
        output_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(self.plugin_generated("smt_meta/smt_meta_gen.smt2"), output_file)
        if validate_with_cvc5:
            cmd = self.cvc5_validate_cmd(output_file, sygus=sygus)
            report.step(f"cvc5 parses it: {self.format_cmd(cmd)}", 2)
            self.validate_smt(output_file, sygus=sygus)
        if solve_with_cvc5:
            cmd = self.cvc5_solve_cmd(output_file, sygus=sygus)
            report.step(f"cvc5 solves it: {self.format_cmd(cmd)}", 2)
            self.solve_smt(output_file, sygus=sygus)
        return output_file

    def lean(
        self,
        input_file: Path,
        *,
        calc_name: str,
        generate_parser: bool,
    ) -> Path:
        out_lean = self.final_out_dir / "lean"
        self.clean_generated_lean_rule_outputs()
        stale_parser = self.plugin_generated("lean_meta/lean_meta_parser_gen.lean")
        if not generate_parser and stale_parser.exists():
            stale_parser.unlink()
        args = ["--plugin.lean-meta"]
        if not generate_parser:
            args.append("--no-parser")
        # What the input signature needs said about its generated Lean that the
        # compiler cannot derive, namely why each of its recursive programs
        # terminates. It is what the input's set compiled to unless
        # --lean-config named another, see compile_signatures; the deep
        # embedding's own clauses are read by the stage itself, see
        # LeanMetaReduce.
        if self.lean_config is not None:
            args.append(f"--lean-config={self.binary_path_arg(self.lean_config)}")
        args.append(self.binary_path_arg(input_file))
        self.ethos(args, quiet=True)
        # What the run publishes is the whole of what it compiled, so the tree
        # is written afresh: a file an earlier run left there is no part of
        # this signature, and installing is a copy of the tree. It is wiped
        # here rather than ahead of the stage, so that the tree the last run
        # published stands until there is one to put in its place: a stage that
        # fails leaves what was there, not an empty directory.
        if out_lean.exists():
            shutil.rmtree(out_lean)
        out_lean.mkdir(parents=True)
        for source, name in LEAN_OUTPUTS:
            if not generate_parser and name == "Parser.lean":
                continue
            published = out_lean / name
            published.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.plugin_generated(source), published)
        self.publish_generated_lean_rule_outputs(out_lean)
        self.materialize_lean_calc(out_lean, calc_name)
        source, name = LEAN_CONTENTS
        shutil.copyfile(self.plugin_generated(source), self.final_out_dir / name)
        return out_lean

    def parse_file(self, filename: Path) -> None:
        self.ethos([self.binary_path_arg(filename)], quiet=True)

    def run_vc(
        self,
        input_name: str,
        target: str,
        *,
        sygus: bool,
        build_first: bool,
        validate_with_cvc5: bool,
        solve_with_cvc5: bool,
    ) -> Path:
        if build_first:
            self.build()
        if target in self.defs_excluded_rules():
            raise RuntimeError(
                f"{target} is left out of the compilation by {self.defs_file}, "
                "so there is nothing to verify about it"
            )
        stem = self.stage_name(input_name)
        init_trim = self.stage_out_dir / f"trim-{stem}.eo"
        init_desugar = self.stage_out_dir / f"trim-d-{stem}.eo"
        vcm_defs = self.stage_out_dir / f"vcm-def-{stem}.eo"
        vcmt_defs = self.stage_out_dir / f"vcmt-def-{stem}.eo"
        suffix = "sy" if sygus else "smt2"
        final_out = self.final_out_dir / ("sygus" if sygus else "vc") / f"final-{stem}-{target}.{suffix}"

        report.step(
            f"{'Searching for counterexamples of' if sygus else 'Verifying'} "
            f"{target} in {report.rel(input_name)} "
            f"{'via sygus' if sygus else 'via smt2'}"
        )
        report.stage(1, 6, "trim-defs", init_trim)
        self.trim_defs(input_name, [target], init_trim)
        report.stage(2, 6, "desugar", init_desugar)
        self.desugar(
            self.binary_path_arg(init_trim),
            init_desugar,
            use_vc_plugin=True,
            deps=DESUGAR_VC_DEPS,
            plugin_label="smt-meta",
        )
        report.stage(3, 6, "model-smt", vcm_defs)
        self.model_smt(init_desugar, vcm_defs)
        report.stage(4, 6, "trim-defs", vcmt_defs)
        self.trim_defs(self.binary_path_arg(vcm_defs), [f"$eovc_{target}"], vcmt_defs)
        report.stage(5, 6, "parse", vcmt_defs, gives=False)
        self.parse_file(vcmt_defs)
        report.stage(6, 6, "sygus" if sygus else "smt2", final_out)
        self.smt_meta(
            vcmt_defs,
            final_out,
            sygus=sygus,
            validate_with_cvc5=validate_with_cvc5,
            solve_with_cvc5=solve_with_cvc5,
        )
        return final_out

    def run_lean(
        self,
        input_name: str,
        targets: list[str],
        *,
        all_targets: bool,
        build_first: bool,
        generate_parser: bool,
        calc_name: Optional[str] = None,
    ) -> Path:
        if build_first:
            self.build()
        left_out = sorted(set(targets) & self.defs_excluded_rules())
        if left_out:
            raise RuntimeError(
                f"{' '.join(left_out)} is left out of the compilation by "
                f"{self.defs_file}, so there is no Lean to generate for it"
            )
        calc_name = calc_name or lean_calc_name(Path(input_name))
        stem = self.stage_name(input_name)
        report.step(
            "Generating Lean for "
            + (report.rel(input_name) if all_targets
               else f"{' '.join(targets)} in {report.rel(input_name)}")
        )
        if all_targets:
            init_desugar = self.stage_out_dir / f"lean-{stem}-desugar.eo"
            vcm_defs = self.stage_out_dir / f"lean-{stem}-defs.eo"
            final_defs = self.stage_out_dir / f"lean-{stem}-final.eo"
            report.stage(1, 5, "desugar", init_desugar)
            self.desugar(
                input_name,
                init_desugar,
                use_vc_plugin=False,
                deps=self.lean_deps(LEAN_ALL_DEPS),
                plugin_label="lean-meta",
            )
            report.stage(2, 5, "model-smt", vcm_defs)
            self.model_smt(init_desugar, vcm_defs, checks=True,
                           whole_signature=True)
            report.stage(3, 5, "trim-defs", final_defs)
            # Every rule is compiled, so what this drops is the builtins and the
            # programs of the signature that no rule reaches. The model is kept
            # whole: the stage that wrote it took what the signature needs of
            # it and what the semantics says to :keep, and the conditions on
            # the translation of a proof are written beside it and called by
            # no rule.
            given = set(defined_names(init_desugar))
            kept = [name for name in defined_names(vcm_defs)
                    if name not in given or name.startswith("$eo_prog_")]
            self.trim_defs(self.binary_path_arg(vcm_defs),
                           kept + LEAN_KEPT_PROGS, final_defs)
            report.stage(4, 5, "parse", final_defs, gives=False)
            self.parse_file(final_defs)
            report.stage(5, 5, "lean", self.final_out_dir / 'lean')
            return self.lean(
                final_defs,
                calc_name=calc_name,
                generate_parser=generate_parser,
            )

        init_trim = self.stage_out_dir / f"lean-{stem}-trim.eo"
        init_desugar = self.stage_out_dir / f"lean-{stem}-desugar.eo"
        vcm_defs = self.stage_out_dir / f"lean-{stem}-defs.eo"
        final_defs = self.stage_out_dir / f"lean-{stem}-final.eo"
        report.stage(1, 6, "trim-defs", init_trim)
        self.trim_defs(input_name, targets, init_trim,
                       optional=LEAN_INPUT_DEPS)
        report.stage(2, 6, "desugar", init_desugar)
        self.desugar(
            self.binary_path_arg(init_trim),
            init_desugar,
            use_vc_plugin=False,
            deps=self.lean_deps(LEAN_SINGLE_DEPS),
            plugin_label="lean-meta",
        )
        report.stage(3, 6, "model-smt", vcm_defs)
        self.model_smt(init_desugar, vcm_defs)
        target_progs = [f"$eo_prog_{target}" for target in targets]
        target_progs.extend(LEAN_KEPT_PROGS)
        report.stage(4, 6, "trim-defs", final_defs)
        self.trim_defs(self.binary_path_arg(vcm_defs), target_progs, final_defs)
        report.stage(5, 6, "parse", final_defs, gives=False)
        self.parse_file(final_defs)
        report.stage(6, 6, "lean", self.final_out_dir / 'lean')
        return self.lean(
            final_defs,
            calc_name=calc_name,
            generate_parser=generate_parser,
        )

    def run_rust(self, input_name: str, *, build_first: bool) -> Path:
        """Compile the whole checking loop, preserving primitive operators.

        Structural desugaring supplies the term embedding, typing metadata
        and command invocation. rust-meta replaces builtin implementations
        with the Rust runtime; it never emits an interpreter or a parser.

        The maximum code point the checker is generated for (see
        max_code_point) is a constant of its runtime, MAX_CODE_POINT.
        """
        if build_first:
            self.build()
        stem = self.stage_name(input_name)
        structural = self.stage_out_dir / f"rust-{stem}-desugar.eo"
        self.desugar(input_name, structural, use_vc_plugin=False,
                     deps=self.lean_deps(LEAN_ALL_DEPS), plugin_label="rust-meta")
        final_defs = structural
        if self.defs_file is not None:
            final_defs = self.stage_out_dir / f"rust-{stem}-final.eo"
            # Its input may be a signature reduced to some rules, as when a
            # checker is compiled for the signature `lean` trims to them, and
            # nothing here says which: a rule :args names that the signature
            # does not declare is one it has nothing to say of. The whole-
            # signature Lean run is what says :args names no rule at all.
            self.model_smt(structural, final_defs, checks=True,
                           whole_signature=False)
        generated = self.plugin_generated("rust_meta/checker")
        # The whole directory is copied below. A file that an earlier run
        # wrote and this one does not (another generator, a signature with
        # fewer files) must not be part of the checker.
        if generated.exists():
            shutil.rmtree(generated)
        self.ethos(["--plugin.rust-meta",
                    *(f"--rust-no-cache={name}" for name in self.rust_no_cache),
                    *(f"--rust-cache={name}" for name in self.rust_cache),
                    self.binary_path_arg(final_defs)],
                   quiet=True)
        destination = self.final_out_dir / "rust"
        if destination.exists():
            shutil.rmtree(destination)
        shutil.copytree(generated, destination)
        report.step(f"Rust checker written to {report.rel(destination)}")
        return destination

    def run_desugar(self, input_name: str, *, build_first: bool,
                    natives: str = "embed") -> Path:
        if build_first:
            self.build()
        # The eo-meta backend writes a file of its own, since what it says is a
        # signature over the Eunoia primitives rather than over the embedding.
        eo = natives == "eo"
        output = self.final_out_dir / ("eo.eo" if eo else "desugar.eo")
        report.step(("Compiling %s to Eunoia" if eo else "Desugaring %s")
                    % report.rel(input_name))
        report.stage(1, 2, "eo-meta" if eo else "desugar", output)
        self.desugar(input_name, output, use_vc_plugin=False, deps=None,
                     plugin_label=None, natives=natives)
        report.stage(2, 2, "parse", output, gives=False)
        self.parse_file(output)
        return output

    def run_trim_only(self, input_name: str, targets: list[str], *, build_first: bool) -> Path:
        if build_first:
            self.build()
        output = self.final_out_dir / "trim_defs" / "trim_gen.eo"
        report.step(f"Trimming {report.rel(input_name)}")
        report.stage(1, 1, "trim-defs", output)
        self.trim_defs(input_name, targets, output)
        return output

    def clean_final_dir(self, mode: str) -> None:
        target_dir = self.final_out_dir / mode
        if not target_dir.exists():
            return
        for child in target_dir.iterdir():
            if child.is_file():
                child.unlink()


def resolve_cvc5(path_arg: Optional[str], *, cwd: Path) -> Optional[Path]:
    if path_arg:
        candidate = resolve_path_arg(path_arg, cwd=cwd)
        return candidate if candidate.exists() else None
    env_path = os.environ.get("CVC5")
    if env_path:
        candidate = resolve_path_arg(env_path, cwd=cwd)
        return candidate if candidate.exists() else None
    found = shutil.which("cvc5")
    return Path(found) if found else None


def check_semantics(
    semantics: Optional[Path], smt_semantics: Optional[Path] = None
) -> tuple[dict[bool, Optional[str]], list[Optional[str]]]:
    """Which set each role is compiled from, and which of the two an option
    named, the named sets having been checked for standing in one role each.

    A run compiles **one set of each role**, and each option names which. The
    option a set is named with is what gives it its role -- --smt-semantics
    names the SMT-LIB semantics, the target of the compilation, and --semantics
    the semantics of an input -- and the role is what says both which shape the
    set compiles to and which file it writes, see sem_compile.role_of and
    sem_compile.Config.target. So a set named here stands in for the one the
    tool ships with rather than compiling beside it: there is one
    smt_termination.lean and one user_termination.lean whatever a run names,
    which is what lets the lean-meta stage read the first without being told
    where it is.

    Each option names the *central file* of a set. A file that is not a central
    file is taken to be a signature already written out and is passed through,
    which is what lets one that has no configuration still be given directly.
    Naming neither leaves the sets the tool ships with.

    What comes back is what compile_signatures compiles: the set each role is
    compiled from, keyed by whether that role is the target, and what each
    option named, None where it named nothing or named a file that is no
    central file. Nothing here reads anything a build writes, so main calls it
    *before* building: a set named under the wrong option is a mistake in the
    arguments, and saying so should not wait on a cmake --build, which on a
    cold directory takes minutes.
    """
    sys.path.insert(0, str(Path(__file__).resolve().parent / "compiler"))
    import sem_compile

    # One set of each role, the shipped one until an option names another.
    chosen = {is_target: path for path, is_target in sem_compile.SHIPPED}
    named: list[Optional[str]] = []
    two_roles = (
        "is given two roles; --smt-semantics names the SMT-LIB semantics and "
        "--semantics the semantics of an input, and a set is one or the other"
    )
    for given, is_target in ((semantics, False), (smt_semantics, True)):
        mine = str(given.resolve()) if given is not None else None
        if mine is not None and not sem_compile.is_config(mine):
            mine = None
        if mine is not None:
            role = sem_compile.role_of(mine)
            if role is not None and role != is_target:
                raise RuntimeError(f"{mine} {two_roles}")
            chosen[is_target] = mine
        named.append(mine)
    # The same again for a set the tool does not ship with, which has no role
    # but the one the option that names it gives, so that the check above has
    # nothing to compare against: one file under both options is one set given
    # both roles just as much, and would otherwise compile twice, the second
    # run writing over what the first wrote. A shipped set has its role fixed,
    # so naming one under the wrong option is caught above whichever it is.
    if (named[0] is not None and named[1] is not None
            and sem_compile.same_file(named[0], named[1])):
        raise RuntimeError(f"{named[0]} {two_roles}")
    return chosen, named


def compile_signatures(
    semantics: Optional[Path], smt_semantics: Optional[Path] = None
) -> tuple[Optional[Path], Optional[Path], Optional[Path], Optional[Path]]:
    """Compile the configuration of the model-smt signatures, and say where
    each of the two the stage reads came out, together with where the
    termination clauses of the input's programs did.

    That stage reads two files written in the deep embedding: the SMT-LIB
    semantics the compilation is the target of, and the semantics of the input,
    which is written against it. Both are generated from the selected
    configurations, so both are compiled here, before any stage runs; a
    file is written only where its text changed. A set also compiles the Lean
    its methods say under :lean, and the third of what comes back is where the
    input's came out, which is what the lean-meta stage is given where
    --lean-config names nothing. The fourth is what the input's set says to the
    *desugar* stage, a stage earlier than either signature is read by; only an
    input set says anything to it, see sem_compile.Config.desugar_target.

    Which set each role is compiled from, and what the options may and may not
    name, is check_semantics'; see there. This runs after the build, since the
    build generates the shipped sets, so what it says about the arguments has
    been said already.

    What the sets leave out of the embedding is left out of everything the run
    compiles, so a file that is already a signature has to have been compiled
    without the same: what its head says is said to the compiler as well, see
    sem_compile.use_features.
    """
    import sem_compile

    chosen, named = check_semantics(semantics, smt_semantics)
    without = [w[2] for given, mine in zip((semantics, smt_semantics), named)
               if given is not None and mine is None
               for w in read_defs_head(given)
               if w[:2] == ["$eoc-exclude", "feature"]]
    written = sem_compile.compile_to_files(
        [(path, is_target) for is_target, path in chosen.items()],
        without=without)

    def compiled(mine):
        return next(v for k, v in written.items()
                    if sem_compile.same_file(k, mine))

    out: list[Optional[Path]] = []
    for given, mine in zip((semantics, smt_semantics), named):
        if mine is None:
            out.append(given)
        else:
            out.append(Path(compiled(mine)[0]))
    lean_config = Path(compiled(named[0])[1]) if named[0] is not None else None
    # What the input's set says to the desugar stage, which only an input set
    # writes; see sem_compile.Config.desugar_target.
    made = compiled(named[0]) if named[0] is not None else ()
    desugar_defs = Path(made[2]) if len(made) > 2 else None
    return out[0], out[1], lean_config, desugar_defs


def add_common_args(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "--build-dir",
        default=os.getcwd(),
        help="Build directory for the plugins/ project, containing ethos-eoc and out/.",
    )
    parser.add_argument(
        "--final-out-dir",
        default=None,
        help="Directory for final published outputs. Defaults to $EOC_FINAL_OUT_DIR or tools/eoc/out.",
    )
    parser.add_argument("--jobs", type=int, default=4, help="Parallel build jobs.")
    parser.add_argument(
        "--max-code-point",
        default=None,
        help=(
            "The maximum code point, i.e. the value of eo::max_code_point, in "
            "decimal or as hexadecimal prefixed by 0x, from 127 to 0x10FFFF. "
            "Every stage reads string literals with it and the generated "
            "checker or semantics defines the constant as it. Defaults to "
            "0x2FFFF, as in SMT-LIB."
        ),
    )
    parser.add_argument(
        "--cvc5",
        default=None,
        help="Path to cvc5 for parse/validation checks. Defaults to $CVC5 or cvc5 on PATH.",
    )
    parser.add_argument(
        "--skip-cvc5",
        action="store_true",
        help="Skip cvc5 parse/validation checks.",
    )
    parser.add_argument(
        "--no-build",
        action="store_true",
        help="Do not rebuild ethos-eoc before running the pipeline.",
    )
    parser.add_argument(
        "--semantics",
        default=None,
        help=(
            "The central file of the configuration of the input's semantics, "
            "e.g. tools/eoc/test/semantics.eos. It is compiled "
            "before the model-smt stage reads what it compiles to. A file "
            "that is not a central file is taken to be a signature already "
            "written out."
        ),
    )
    parser.add_argument(
        "--smt-semantics",
        default=None,
        help=(
            "The same, for the SMT-LIB semantics the input's semantics is "
            "written against, e.g. tools/eoc/semantics/smt.eos. The one the "
            "tool ships with is compiled where this names none."
        ),
    )
    parser.add_argument(
        "--lean-config",
        default=None,
        help=(
            "Lean file of the termination clauses of the input's programs, "
            "read by the lean-meta stage. Without it, the clauses the "
            "input's configuration set compiled to are read, so this names "
            "one only for a signature given already written out."
        ),
    )


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    vc = subparsers.add_parser("vc", help="Generate an SMT2 or SyGuS VC for one rule.")
    add_common_args(vc)
    vc.add_argument("input")
    vc.add_argument("target")
    vc.add_argument("--sygus", action="store_true")
    vc.add_argument(
        "--solve",
        action="store_true",
        help="Run cvc5 on the generated VC or SyGuS file after optional parse checks.",
    )
    vc.add_argument(
        "--solve-args",
        default="",
        help='Shell-style string of extra options passed to cvc5 during '
             '--solve. Attach the value with =, e.g. '
             '--solve-args="--tlimit=5000", since a detached value beginning '
             'with - is read as an option of this script.',
    )

    lean = subparsers.add_parser("lean", help="Generate Lean output for selected rules.")
    add_common_args(lean)
    lean.add_argument("input")
    lean.add_argument("targets", nargs="*")
    lean.add_argument("--all", action="store_true", help="Compile the entire signature.")
    lean.add_argument(
        "--no-parser",
        action="store_true",
        help="Do not generate or publish the signature-specific Logos parser.",
    )
    lean.add_argument(
        "--calc-name",
        default=None,
        help=(
            "What the generated Lean calls the calculus, which is the name of "
            "the package it is installed into, e.g. Cpc. Defaults to the name "
            "of the input file up to its first dot."
        ),
    )

    rust = subparsers.add_parser("rust", help="Emit a standalone Rust checker without a parser.")
    add_common_args(rust)
    rust.add_argument("input")
    rust.add_argument(
        "--no-cache",
        action="append",
        default=[],
        metavar="PROGRAM",
        help=(
            "A program whose results the checker is not to cache, although "
            "it would (see plugins/rust_meta/README.md, Evaluation caches). "
            "May be given more than once."
        ),
    )
    rust.add_argument(
        "--cache",
        action="append",
        default=[],
        metavar="PROGRAM",
        help=(
            "A program with a term argument whose results the checker is to "
            "cache, although it would not. May be given more than once."
        ),
    )

    desugar = subparsers.add_parser("desugar", help="Generate a desugared EO file.")
    add_common_args(desugar)
    desugar.add_argument("input")
    desugar.add_argument(
        "--natives",
        choices=["embed", "eo"],
        default="embed",
        help=(
            "What the natives of the embedding are written as. `embed` is the "
            "operator each forwards to, which the other backends read. `eo` is "
            "the Eunoia each is, which makes what comes out a signature over "
            "the Eunoia primitives plugins/desugar/eo.eos names and no others."
        ),
    )

    trim = subparsers.add_parser("trim-defs", help="Run the trim-defs plugin only.")
    add_common_args(trim)
    trim.add_argument("input")
    trim.add_argument("targets", nargs="+")

    list_rules = subparsers.add_parser(
        "list-rules", help="Print declared rules from a signature and its includes."
    )
    list_rules.add_argument("input")

    batch = subparsers.add_parser("batch", help="Run a set of rules through a pipeline.")
    add_common_args(batch)
    batch.add_argument("mode", choices=["vc", "sygus"])
    batch.add_argument("input")
    batch.add_argument("rules", nargs="*")
    batch.add_argument(
        "--all-rules",
        action="store_true",
        help="Discover all declared rules from the input signature recursively.",
    )
    batch.add_argument("--rules-file")
    batch.add_argument("--clean", action="store_true", help="Delete existing final outputs first.")
    batch.add_argument(
        "--solve",
        action="store_true",
        help="Run cvc5 on each generated VC or SyGuS file after optional parse checks.",
    )
    batch.add_argument(
        "--solve-args",
        default="",
        help='Shell-style string of extra options passed to cvc5 during '
             '--solve. Attach the value with =, e.g. '
             '--solve-args="--tlimit=5000", since a detached value beginning '
             'with - is read as an option of this script.',
    )
    batch.add_argument(
        "--keep-going",
        action="store_true",
        help="Continue after a failing rule and report all failures.",
    )

    args = parser.parse_args(argv)
    invocation_cwd = Path.cwd().resolve()

    if hasattr(args, "input"):
        args.input = str(resolve_path_arg(args.input, cwd=invocation_cwd))
    # Listing reads only the signature. It must work without a compiler build
    # or semantics configuration, and must not rewrite generated files.
    if args.command == "list-rules":
        try:
            for rule in discover_rules(Path(args.input)):
                print(rule)
        except (OSError, RuntimeError) as err:
            report.error(str(err))
            return 1
        return 0
    if getattr(args, "rules_file", None) is not None:
        args.rules_file = str(resolve_path_arg(args.rules_file, cwd=invocation_cwd))

    if getattr(args, "final_out_dir", None) is not None:
        final_out_dir = resolve_path_arg(args.final_out_dir, cwd=invocation_cwd)
    else:
        final_out_env = os.environ.get("EOC_FINAL_OUT_DIR")
        if final_out_env:
            final_out_dir = resolve_path_arg(final_out_env, cwd=invocation_cwd)
        else:
            final_out_dir = DEFAULT_FINAL_OUT_DIR

    need_cvc5 = (args.command != "rust" and not getattr(args, "skip_cvc5", False)) or getattr(args, "solve", False)
    cvc5 = resolve_cvc5(getattr(args, "cvc5", None), cwd=invocation_cwd) if need_cvc5 else None
    try:
        solve_args = shlex.split(getattr(args, "solve_args", "") or "")
    except ValueError as err:
        parser.error(f"invalid --solve-args: {err}")

    def resolve_file_arg(name: str, flag: str) -> Optional[Path]:
        """The file the given option names, resolved as the input is.

        It has to exist: read as empty, a mistyped --semantics would quietly
        compile a signature with no exclusions and no dependencies instead of
        saying that the file it was pointed at is not there.
        """
        value = getattr(args, name, None)
        if value is None:
            return None
        resolved = resolve_path_arg(value, cwd=invocation_cwd)
        if not resolved.is_file():
            parser.error(f"{flag} file not found: {resolved}")
        return resolved

    build_dir_arg = getattr(args, "build_dir", None) or os.getcwd()
    semantics = resolve_file_arg("semantics", "--semantics")
    smt_semantics = resolve_file_arg("smt_semantics", "--smt-semantics")
    lean_config = resolve_file_arg("lean_config", "--lean-config")
    pipeline = Pipeline(
        resolve_path_arg(build_dir_arg, cwd=invocation_cwd),
        final_out_dir,
        getattr(args, "jobs", 4),
        cvc5,
        solve_args,
    )
    pipeline.max_code_point = getattr(args, "max_code_point", None)
    build_first = not getattr(args, "no_build", False)
    if not build_first and not pipeline.binary.is_file():
        parser.error(
            f"ethos-eoc not found at {pipeline.binary}; drop --no-build or "
            "name the build directory it is in with --build-dir"
        )

    # What is wrong with the command line is said here, before the build: a
    # cmake --build of a cold directory takes minutes, and none of these
    # answers depends on what one writes. Only what reads a generated file --
    # the rules --all-rules discovers, which the compiled exclusions are
    # subtracted from -- waits until after it.
    if args.command == "lean":
        if not args.all and not args.targets:
            parser.error("lean requires at least one target unless --all is passed")
        if args.all and args.targets:
            parser.error(
                "lean --all compiles the whole signature; it takes no targets, "
                f"but was given {' '.join(args.targets)}"
            )
    elif args.command == "batch" and not (
            args.all_rules or args.rules_file is not None or args.rules):
        parser.error("batch requires at least one rule, --rules-file, or --all-rules")

    try:
        # A set named under the wrong option is a mistake in the arguments too,
        # so it is caught here rather than where the sets are compiled, which
        # is after the build; see check_semantics.
        check_semantics(semantics, smt_semantics)
        # The build generates the shipped semantics. Compile the selected sets
        # afterwards, so a build cannot overwrite a downstream configuration
        # (including its termination clauses and list nil predicates).
        if build_first:
            pipeline.build()
        (pipeline.defs_file, pipeline.smt_defs_file, lean_config_file,
         pipeline.desugar_defs) = compile_signatures(semantics, smt_semantics)
        pipeline.lean_config = lean_config or lean_config_file
        import sem_features
        pipeline.without = sem_features.excluded()

        if args.command == "vc":
            pipeline.run_vc(
                args.input,
                args.target,
                sygus=args.sygus,
                build_first=False,
                validate_with_cvc5=not args.skip_cvc5,
                solve_with_cvc5=args.solve,
            )
        elif args.command == "lean":
            pipeline.run_lean(
                args.input,
                list(args.targets),
                all_targets=args.all,
                build_first=False,
                generate_parser=not args.no_parser,
                calc_name=args.calc_name,
            )
        elif args.command == "rust":
            pipeline.rust_no_cache = list(args.no_cache)
            pipeline.rust_cache = list(args.cache)
            pipeline.run_rust(args.input, build_first=False)
        elif args.command == "desugar":
            pipeline.run_desugar(args.input, build_first=False,
                                 natives=args.natives)
        elif args.command == "trim-defs":
            pipeline.run_trim_only(
                args.input,
                list(args.targets),
                build_first=False,
            )
        else:
            rules: list[str] = []
            if args.all_rules:
                excluded = pipeline.defs_excluded_rules()
                rules.extend(
                    r for r in discover_rules(Path(args.input)) if r not in excluded
                )
            if args.rules_file is not None:
                rules.extend(read_rules(Path(args.rules_file)))
            rules.extend(args.rules)
            rules = dedupe_preserve_order(rules)
            if not rules:
                # Naming no selection at all was refused before the build, so
                # what is empty here is what a selection came to: a signature
                # whose every rule the semantics leave out, or an empty
                # --rules-file.
                report.error(
                    f"no rules to compile from {report.rel(args.input)}: what "
                    "the selection came to is empty"
                )
                return 1
            if args.clean:
                pipeline.clean_final_dir("sygus" if args.mode == "sygus" else "vc")
            failures: list[str] = []
            for rule in rules:
                try:
                    pipeline.run_vc(
                        args.input,
                        rule,
                        sygus=args.mode == "sygus",
                        build_first=False,
                        validate_with_cvc5=not args.skip_cvc5,
                        solve_with_cvc5=args.solve,
                    )
                except (subprocess.CalledProcessError, RuntimeError):
                    failures.append(rule)
                    if not args.keep_going:
                        raise
            report.step(
                f"{len(rules) - len(failures)} of {len(rules)} rules "
                "compiled"
            )
            if failures:
                for rule in failures:
                    report.error(f"{rule} failed")
                return 1
        return 0
    except subprocess.CalledProcessError as err:
        return err.returncode
    except RuntimeError as err:
        report.error(str(err))
        return 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

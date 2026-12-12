#!/usr/bin/env python3
"""Generate, compile, lint and execute an independent parser-free checker."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]


def check_cache_options(build_dir, signature, temp):
    """--no-cache and --cache override which programs are cached, and naming
    a program that either would not change is an error."""
    def generate(name, *options):
        out = temp / name
        result = subprocess.run([sys.executable, str(ROOT / "tools/eoc/driver.py"),
                                 "rust", "--build-dir", str(build_dir), "--no-build",
                                 "--final-out-dir", str(out), *options, str(signature)],
                                stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
        return out, result

    out, result = generate("options", "--no-cache", "$eo_prog_dag", "--cache", "$eo_prog_nonlin")
    assert result.returncode == 0, result.stderr
    with (out / "rust/caches.tsv").open() as f:
        policies = {row["source"]: row["cache"] for row in csv.DictReader(f, delimiter="\t")}
    assert policies["$eo_prog_dag"] == "none"
    assert policies["$eo_prog_nonlin"] == "program"
    assert policies["$eo_prog_dag_false"] == "program"
    for name, options, message in [
            ("uncached", ["--no-cache", "$eo_prog_nonlin"], "--rust-no-cache names $eo_prog_nonlin"),
            ("cached", ["--cache", "$eo_prog_dag"], "--rust-cache names $eo_prog_dag")]:
        _, result = generate(name, *options)
        assert result.returncode != 0 and message in result.stderr, (name, result.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", default=ROOT / "build-eoc", type=Path)
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--cpc", type=Path,
                        help="Use CPC, with sibling Cpc.eos and smt.eos, instead of the small fixture.")
    parser.add_argument("--debug-only", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="ethos-rust-meta-") as temp:
        out = Path(temp)
        signature = args.cpc.resolve() if args.cpc else Path(__file__).with_name("signature.eo")
        semantics = (["--semantics", str(signature.parent / "Cpc.eos"),
                      "--smt-semantics", str(signature.parent / "smt.eos")]
                     if args.cpc else [])
        subprocess.run([sys.executable, str(ROOT / "tools/eoc/driver.py"),
                        "rust", "--build-dir", str(args.build_dir.resolve()),
                        "--no-build", "--final-out-dir", str(out),
                        *semantics, str(signature)], check=True)
        crate = out / "rust"
        (crate / "tests").mkdir()
        tests = Path(__file__).with_name("checker.rs").read_text()
        if args.cpc:
            tests = tests.split("#[test]\nfn nonlinear_patterns_requirements_and_lazy_branches")[0]
            (crate / "tests/cpc.rs").write_text(Path(__file__).with_name("cpc.rs").read_text())
        (crate / "tests/checker.rs").write_text(tests)
        source = "".join(p.read_text() for p in sorted((crate / "src").glob("generated*.rs")))
        assert '"$eo_invoke_assume_list", compiled to an iterative guarded fold' in source
        with (crate / "caches.tsv").open() as f:
            policies = {row["source"]: row["cache"] for row in csv.DictReader(f, delimiter="\t")}
        assert policies["$eo_typeof"] == "eo-type"
        assert policies["$eo_invoke_cmd_list"] == "none"
        if args.cpc:
            assert policies["$smtx_typeof"] == "smt-type"
        else:
            for name in ["$eo_prog_dag", "$eo_prog_dag_false", "$eo_prog_swap",
                         "$eo_prog_mutual_a", "$eo_prog_mutual_b"]:
                assert policies[name] == "program", name
            assert policies["$eo_prog_nonlin"] == "none"
            check_cache_options(args.build_dir.resolve(), signature, out)
        assert 's.builtin_core(EvalOp::Add' in source or 's.builtin_list(EvalOp::ListConcat' in source
        assert "EO program \"$eo_add\"" not in source
        assert not any(p.name.lower().startswith("parser") for p in crate.rglob("*"))
        env = os.environ.copy()
        # Reuse compiled dependencies between invocations, without leaving
        # generated source or test results in the checked-in resource tree.
        env.setdefault("CARGO_TARGET_DIR", str(args.build_dir.resolve() / "rust-meta-target"))
        commands = [
            ["fmt", "--all"],
            ["clippy", "--locked", "--all-targets", "--", "-D", "warnings"],
            ["test", "--locked"],
            # The same checker on malachite's numbers.
            ["clippy", "--locked", "--all-targets", "--features", "malachite",
             "--", "-D", "warnings"],
            ["test", "--locked", "--features", "malachite"],
        ]
        if not args.debug_only:
            commands.append(["test", "--locked", "--release"])
            commands.append(["test", "--locked", "--release", "--features", "malachite"])
        for command in commands:
            subprocess.run([args.cargo, *command], cwd=crate, env=env, check=True)
        # The runtime's numbers against malachite (`num.rs` against
        # `num_malachite.rs`, in a crate of its own).
        subprocess.run([args.cargo, "test", "--locked", "--release"],
                       cwd=Path(__file__).with_name("num_diff"), env=env, check=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

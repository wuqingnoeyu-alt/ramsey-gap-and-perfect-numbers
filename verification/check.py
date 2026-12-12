"""Compile the local proof in a new directory. Run via lake env in Mathlib."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

src = Path(__file__).resolve().parents[1] / "lean"
modules = "Merge Supports Extreme Branches Gain Canonical Twins Perfect Statements".split()
allowed = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def out(*args):
    return subprocess.check_output(args, text=True).strip()


rev = out("git", "rev-parse", "HEAD")
require(rev == (src / "mathlib-rev").read_text().strip(), "Wrong Mathlib revision")
require(not out("git", "status", "--porcelain", "--untracked-files=no"),
        "Use a clean Mathlib checkout")
require(Path("lean-toolchain").read_bytes() == (src / "lean-toolchain").read_bytes(),
        "Toolchain file mismatch")
version = out("lean", "--version")
require("version 4.35.0-rc2," in version, version)
print("Mathlib", rev)
print(version, flush=True)
require({p.stem for p in src.glob("*.lean")} == set(modules), "Unexpected module set")
with tempfile.TemporaryDirectory() as name:
    tmp = Path(name).resolve()
    env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + os.environ["LEAN_PATH"])
    targets = []
    for mod in modules:
        filename = mod + ".lean"
        body = (src / filename).read_text(encoding="utf-8")
        # Supplemental lexical check for this source layout. The kernel and
        # transitive axiom reports are the substantive proof checks.
        bad = re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|extern|implemented_by)\b", body)
        require(not bad, f"Review {filename}: {bad}")
        (tmp / filename).write_text(body, encoding="utf-8")
        subprocess.run(["lean", "-DwarningAsError=true", "-o", mod+".olean", filename],
                       cwd=tmp, env=env, check=True)
        targets.extend("RamseyGap." + x for x in re.findall(r"^theorem (\w+)", body, re.M))
        print("Compiled", filename, flush=True)
    require(len(targets) == len(set(targets)) == 46, "Theorem list changed")
    audit = "import Statements\n" + "".join("#print axioms " + t + "\n" for t in targets)
    (tmp / "Audit.lean").write_text(audit, encoding="utf-8")
    lines = subprocess.check_output(["lean", "-DwarningAsError=true", "Audit.lean"],
                                    cwd=tmp, env=env, text=True).splitlines()
    require(len(lines) == len(targets), "Missing or unexpected audit output")
    for target, line in zip(targets, lines):
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        require(match and match[1] == target, line)
        require(not match[2] or set(match[2].split(", ")) <= allowed, line)
        print(line)
    print(f"PASS: {len(targets)} theorem declarations checked.")

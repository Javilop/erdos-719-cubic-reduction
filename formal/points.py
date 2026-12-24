#!/usr/bin/env python3
"""From formal/ after lake build, using LEAN_PATH from lake env."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import subprocess as sp


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def run(src):
    with TemporaryDirectory(dir=".") as scratch:
        file = Path(scratch) / "Audit.lean"
        file.write_text(src, encoding="utf-8")
        return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(file)],
                      text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=600)


names = Path("ci/axioms-points.txt").read_text().splitlines()
check(len(names) == len(set(names)) == 158, "bad theorem list")
modules = "Allot ExteriorBase Lift SelectPages Compression Surplus Books SafePlan Minimum Connected DeleteTip MinimumPoints Critical Anchors Movement Reach Leaf Direction Last Guards Side Group Twin DeletePair PairLocal LastPoints Interfaces Census PointAudit".split()
actual = []
for m in modules:
    text = Path(m + ".lean").read_text()
    check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", text),
          "inspect proof source in " + m)
    ns = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end "):
            check(ns.pop() == line.split()[1], "namespace mismatch")
        elif line.startswith("theorem "):
            actual.append(".".join(ns + [line.split()[1]]))
    check(not ns, "unclosed namespace")
check(actual == names, "update the theorem list")
targets = Path("ci/Targets.lean.in").read_text()
report = run(targets + "\n".join("#print axioms " + n for n in names) + "\n")
print(report.stdout, end="")
check(report.returncode == 0, "positive interface or axiom test failed")
matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                     report.stdout)
check([n for n, _ in matches] == names, "incomplete axiom reports")
for name, data in matches:
    check(set(re.findall(r"[\w.]+", data)) <= {"propext", "Classical.choice", "Quot.sound"},
          "unexpected axiom in " + name)
print(len(names), "axiom reports passed")

# One clean pass on the unmodified declarations above. Now require exactly
# one type mismatch at each altered declaration, in a single fresh process.
mutations = json.loads(Path("ci/mutations.json").read_text())
head, *chunks = re.split(r"^-- (\w+)\n", targets, flags=re.MULTILINE)
check(chunks[::2] == list(mutations) and len(mutations) == 12, "missing tests")
altered = head
expect = {}
for name, block in zip(chunks[::2], chunks[1::2]):
    block = block.split("end PointAudit")[0].strip()
    for before, after in mutations[name]:
        check(block.count(before) == 1 and before != after, "ambiguous control for " + name)
        row = altered.count("\n") + block.count("\n") + 1
        expect[row] = (name, before, after)
        altered += block.replace(before, after) + "\n\n"
neg = run(altered + "end PointAudit\n")
Path("logs/points-mismatches.txt").write_text(neg.stdout)
errors = re.findall(r"Audit.lean:(\d+):\d+: error: (.*)", neg.stdout)
check(neg.returncode == 1 and len(expect) == 34 and [int(r) for r, _ in errors] == list(expect),
      "wrong rejection count or location; inspect logs/points-mismatches.txt")
for row, detail in errors:
    check("type mismatch" in detail.lower(), f"wrong reason for rejection at {row}: {detail}")
    name, before, after = expect[int(row)]
    print("rejected", name, before, "->", after)
print("12 interfaces passed and 34 altered conclusions rejected")

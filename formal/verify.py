#!/usr/bin/env python3
"""Check all named results, then recheck proofs against modified conclusions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess as sp
configs = ['Crossing', 'Crossing.Arrow', ['geometry', 'fiveForFour', 'forcedMate', 'uniqueRight', 'lowEndpoint', 'twoCycles'], [['fiveForFour', 'R.card = M.card + 1', 'R.card = M.card + 2'], ['forcedMate', 'l.mate = r.mate', 'l.mate ≠ r.mate'], ['twoCycles', 'R.card = M.card + 1', 'R.card = M.card + 2']]]
module, namespace, names, controls = configs
expected = [namespace + '.' + n for n in names]
source = Path(module + ".lean").read_text()
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", source):
    raise SystemExit("inspect proof source before use")
def run(body):
    with TemporaryDirectory(dir=".") as d:
        f=Path(d)/"Test.lean"
        f.write_text(body)
        return sp.run(["lean","-j1","-s65536","-DwarningAsError=true",str(f)],
                      text=True,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=420)

report=run("import "+module+"\n"+"\n".join("#print axioms "+name for name in expected)+"\n")
print(report.stdout,end="")
matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report.stdout)
if report.returncode or [k for k,_ in matches]!=expected:
    raise SystemExit("incomplete axiom report")
if any(set(s.split(", ")) - {"propext","Classical.choice","Quot.sound"} for _,s in matches):
    raise SystemExit("unexpected axioms")
result=run(source)
if result.returncode:
    print(result.stdout)
    raise SystemExit("positive control failed")
print("Unmodified proof passed.")
for name,old,new in controls:
    start=source.index("theorem "+name+" ")
    end=source.index(" :=",start)
    signature=source[start:end]
    if signature.count(old)!=1:
        raise SystemExit(f"ambiguous change for {name}")
    altered=source[:start]+signature.replace(old,new)+source[end:]
    test=run(altered)
    msg=test.stdout.lower()
    first_diagnostic=re.search(r"\.lean:(\d+):\d+: error: (.*?)(?:\n[^\n]*?\.lean:\d+:\d+: |\Z)",msg,re.S)
    if not first_diagnostic or int(first_diagnostic[1]) < source.count("\n",0,start)+1:
        print(test.stdout[:600]); raise SystemExit(f"unrelated failure for {name}")
    msg=first_diagnostic[2]
    # Only a mathematical type or proof failure counts as rejection.
    if (test.returncode != 1 or any(x in msg for x in ["parser","unknown identifier","unexpected token","invalid field","invalid syntax","out of memory","timeout","heartbeat"]) or
        not any(x in msg for x in ["type mismatch","unsolved goals","failed to prove","omega could not","tactic '","failed to unify","invalid constructor","not a constructor"])):
        print(test.stdout[:900])
        raise SystemExit(f"unexpected control outcome for {name}")
    print(f"Rejected {name} with {old!r} changed to {new!r}.")

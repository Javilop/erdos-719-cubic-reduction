#!/usr/bin/env bash
# Run from formal/ after lake build.
set -euo pipefail
export LEAN_NUM_THREADS=1
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
mkdir -p logs
python3 -B -u verify.py 2>&1 | tee logs/axioms-and-controls.txt
leanchecker -v --fresh Crossing 2>&1 | tee logs/kernel-Crossing.txt
grep -Fxq 'replaying Crossing with --fresh' logs/kernel-Crossing.txt
echo 'Fresh replay of Crossing including imports passed.'
python3 -B -u points.py 2>&1 | tee logs/points.txt
leanchecker -v --fresh PointAudit 2>&1 | tee logs/kernel-PointAudit.txt
grep -Fxq 'replaying PointAudit with --fresh' logs/kernel-PointAudit.txt
echo 'Fresh replay of PointAudit including imports passed.'
lean -j1 -s65536 -DwarningAsError=true PaperPoints.lean 2>&1 | tee logs/paper-points.txt
grep -Fxq "'PaperPoints.restricted' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/paper-points.txt
grep -Fxq "'PaperPoints.unrestricted' depends on axioms: [propext, Classical.choice, Quot.sound]" logs/paper-points.txt
echo 'The two point reductions match the literal triple statements.'

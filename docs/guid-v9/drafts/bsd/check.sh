#!/usr/bin/env bash
# Rebuild everything, re-run the dependency map (restsOn + hypsOn), #print axioms of the headline theorems and of the copied
# D6/IM declarations, and the DAG export + transitive reduction. Writes only inside this folder.
# The [numerics] are separate: ../venv/bin/python numerics/pari_check.py (see paper.md section 6).
set -euo pipefail
export PATH="${HOME}/.elan/bin:${PATH}"
cd "$(dirname "$0")"
lake build 2>&1 | tail -3
lake env lean V9BSD/DepMap.lean > depmap.log
echo "depmap.log: $(grep -c '^V9BSD' depmap.log) declarations; non-standard axioms or sorry:"
grep -E 'restsOn: #\[.+\]|sorryAx' depmap.log || echo "  none"
lake env lean scripts/Axioms.lean > axioms.log
echo "axioms.log: $(grep -c "depends on axioms" axioms.log) declarations; any beyond propext, Classical.choice, Quot.sound:"
grep "depends on axioms" axioms.log | sed "s/.*axioms: \[//; s/\]//" | tr "," "\n" | sed "s/ //g" | sort -u | grep -v -E "^(propext|Classical.choice|Quot.sound)$" || echo "  none"
lake env lean scripts/ExportDAG.lean
PY=python3; [ -x ../venv/bin/python ] && PY=../venv/bin/python
$PY scripts/reduce.py
$PY scripts/layer.py
grep -rn "sorry\|^axiom\|native_decide" V9BSD Arsenal ArsenalCore ProofPhase --include=*.lean | grep -v "^\S*:[0-9]*:\s*--\|/-\|sorry\`\|sorry'" | grep -E "^\S+:[0-9]+:\s*(axiom|.*:= sorry|.*by sorry|.*native_decide)" || echo "no sorry/axiom/native_decide in sources"

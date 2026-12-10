#!/usr/bin/env bash
# Rebuild everything, re-run the dependency map, the DAG export + transitive reduction, and the optimizer cross-check.
# Writes only inside this folder. The [measured] probe is separate: probe/run.py (see paper.md section 5).
set -euo pipefail
export PATH="${HOME}/.elan/bin:${PATH}"
cd "$(dirname "$0")"
lake build 2>&1 | tail -3
lake env lean V9PNP/DepMap.lean > depmap.log
echo "depmap.log: $(grep -c '^V9PNP' depmap.log) declarations; non-standard axioms or sorry:"
grep -E 'restsOn: #\[.+\]|sorryAx' depmap.log || echo "  none"
lake env lean scripts/ExportDAG.lean
PY=python3; [ -x ../venv/bin/python ] && PY=../venv/bin/python
$PY scripts/reduce.py
$PY scripts/layer.py
$PY scripts/crosscheck.py
grep -rn "sorry\|^axiom\|native_decide" V9PNP ArsenalCore ProofPhase --include=*.lean | grep -v "^\S*:[0-9]*:\s*--\|/-\|sorry\`\|sorry'" | grep -E "^\S+:[0-9]+:\s*(axiom|.*:= sorry|.*by sorry|.*native_decide)" || echo "no sorry/axiom/native_decide in sources"

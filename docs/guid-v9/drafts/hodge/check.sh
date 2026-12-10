#!/usr/bin/env bash
# Rebuild everything, re-run the dependency map (restsOn, hypsOn, axioms), the DAG export and
# transitive reduction. Writes only inside this folder. There are no numerics for Hodge (section 4).
set -euo pipefail
export PATH="${HOME}/.elan/bin:${PATH}"
cd "$(dirname "$0")"
lake build 2>&1 | tail -3
lake env lean V9Hodge/DepMap.lean > depmap.log
echo "depmap.log: $(grep -c '^V9Hodge' depmap.log) declarations; non-standard axioms or sorry:"
grep -E 'restsOn: #\[.+\]|sorryAx' depmap.log || echo "  none"
lake env lean scripts/ExportDAG.lean
PY=python3; [ -x ../venv/bin/python ] && PY=../venv/bin/python
$PY scripts/reduce.py
$PY scripts/layer.py
grep -rn "sorry\|^axiom\|native_decide" V9Hodge ProofPhase --include=*.lean | grep -v "^\S*:[0-9]*:\s*--\|/-\|sorry\`\|sorry'" | grep -E "^\S+:[0-9]+:\s*(axiom|.*:= sorry|.*by sorry|.*native_decide)" || echo "no sorry/axiom/native_decide in sources"

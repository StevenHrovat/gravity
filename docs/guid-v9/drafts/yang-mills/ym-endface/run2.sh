#!/bin/bash
# usage: run2.sh File.lean   (standalone files importing only Mathlib; prebuilt Mathlib from /workspace/mathecon, Lean v4.36.0)
# Note: /workspace/guid-v9/yang-mills/.lake is gone (no V9YM / ProofPhase / Mathlib v4.34 oleans on the box), hence this route.
M=/workspace/mathecon
LP=""; for p in $M/.lake/packages/*; do LP=$LP:$p/.lake/build/lib/lean; done
export LEAN_PATH=${LP#:}
LEAN=/home/box/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
echo 1000 > /proc/self/oom_score_adj
exec timeout 900 $LEAN --root=/workspace/ym-endface /workspace/ym-endface/$1

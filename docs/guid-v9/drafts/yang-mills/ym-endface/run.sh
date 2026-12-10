#!/bin/bash
# usage: run.sh File.lean [olean-out]
cd /workspace/guid-v9/yang-mills
LP=$(pwd)/.lake/build/lib/lean; for p in .lake/packages/*; do LP=$LP:$(pwd)/$p/.lake/build/lib/lean; done
export LEAN_PATH=$LP:/workspace/ym-endface/build
LEAN=/home/box/.elan/toolchains/leanprover--lean4---v4.34.0/bin/lean
echo 1000 > /proc/self/oom_score_adj
if [ -n "$2" ]; then exec timeout 900 $LEAN --root=/workspace/ym-endface /workspace/ym-endface/$1 -o $2; else exec timeout 900 $LEAN --root=/workspace/ym-endface /workspace/ym-endface/$1; fi

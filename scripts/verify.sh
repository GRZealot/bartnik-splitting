#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
export PYTHONOPTIMIZE=0
for name in main supplement; do
  cd "$root/lean/$name"
  if [ ! -d .lake/packages/mathlib ]; then
    modules=$(find . -name '*.lean' -not -path './.lake/*' -exec awk '$1=="import" && $2 ~ /^Mathlib/ {print $2}' {} + | sort -u)
    test -n "$modules"
    lake exe cache get $modules
  fi
  if [ "$name" = main ]; then
    python3 verify.py --fresh
  else
    python3 verify.py
  fi
done
cd "$root"
python3 scripts/check.py --replay

#!/usr/bin/env bash
# Build the Lean proof one module at a time and print the axioms.
# Most modules need 2 to 3 GB of memory and RamseyIncrement/R1212/H01Branch*.lean more,
# so building them all at once with `lake build` can exhaust the memory.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
while read -r m; do
  echo "== $m"
  lake build "$m"
done < modules.txt
lake build
lake env lean Audit.lean

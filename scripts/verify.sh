#!/usr/bin/env bash
# Run from the prepared Frontier source tree.
set -euo pipefail
scripts=$(cd "$(dirname "$0")" && pwd)
targets=()
while read -r module; do
    targets+=("$module")
done < <(awk '$1 == "import" && !seen[$2]++ {print $2}' Audit.lean)
test "${#targets[@]}" -gt 0
lake build "${targets[@]}"
lake env lean Audit.lean | tee audit-output.txt
awk -f "$scripts/check-axioms.awk" Audit.lean audit-output.txt

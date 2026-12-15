#!/usr/bin/env bash
# List every constant on which Comparator rejects the challenge, not only the first.
#
#   tools/comparator-mismatches.sh [CONFIG]        (CONFIG defaults to comparator.json)
#
# `lake comparator` stops at the first mismatch (`Const does not match between challenge and
# target '…'`). This script builds the challenge and solution modules the config names, exports
# the closure of its theorems from each with `leanexport` (the exporter `lake comparator` uses),
# and runs `tools/comparator-mismatches.lean` on the two exports: it prints every constant that
# differs, with its first differing subterm, and exits 0 when there is none. The exports go to a
# temporary directory (about 1 GB; removed on exit). Expect five to ten minutes.
set -euo pipefail
cd "$(dirname "$0")/.."
config=${1:-comparator.json}
read -r challenge solution < <(python3 -c 'import json, sys
c = json.load(open(sys.argv[1]))
print(c["challenge_module"], c["solution_module"])' "$config")
mapfile -t theorems < <(python3 -c 'import json, sys
print("\n".join(json.load(open(sys.argv[1]))["theorem_names"]))' "$config")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake build "$challenge" "$solution"
lake env leanexport "$challenge" -- "${theorems[@]}" > "$out/challenge.ndjson"
lake env leanexport "$solution" -- "${theorems[@]}" > "$out/solution.ndjson"
lake env lean --run tools/comparator-mismatches.lean \
  "$out/challenge.ndjson" "$out/solution.ndjson" "${theorems[@]}"

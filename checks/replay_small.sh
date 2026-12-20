#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake --wfail build StrongRudin.PivotAverages
g++ -std=c++17 -O3 -march=native -fopenmp -DEARLY_WINDOW -DRECORD_WINDOW \
    -I ../research/verification ../checks/export_small.cpp -o "$tmp/export" -lgmpxx -lgmp
"$tmp/export" "$tmp/table.bin"
python3 ../checks/small.py "$tmp/table.bin" > "$tmp/Small.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true -s 65536 "$tmp/Small.lean"
echo "The kernel checked the four record masks and the 9-hit search. Arithmetic for both uses of the table remains open."

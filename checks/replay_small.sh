#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../lean"
root="$(pwd)/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/StrongRudin"
cp StrongRudin/Checker.lean "$tmp/StrongRudin"
cp "$root/checks/Replay.lean" "$tmp"
# Resolve the pinned toolchain here, before leaving the project.
bin="$(lean --print-prefix)/bin"
cd "$tmp"
export LEAN_PATH="$tmp"
"$bin/lean" -DautoImplicit=false -DwarningAsError=true -o StrongRudin/Checker.olean -c Checker.c StrongRudin/Checker.lean
"$bin/lean" -DautoImplicit=false -DwarningAsError=true -c Replay.c Replay.lean
"$bin/leanc" -O3 -o replay Checker.c Replay.c
g++ -std=c++17 -O3 -march=native -fopenmp -DEARLY_WINDOW -DRECORD_WINDOW \
    -I "$root/research/verification" "$root/checks/export_small.cpp" -o export_small -lgmpxx -lgmp
./export_small table.bin
./replay table.bin

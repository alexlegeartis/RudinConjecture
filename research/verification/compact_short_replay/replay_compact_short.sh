#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -lt 2 ]; then
  echo "usage: $0 /absolute/path/to/lean /absolute/dependency/cache [...]" >&2
  exit 2
fi
lean=$(realpath "$1")
shift
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
libs="$out"
for d in "$@"; do libs="$libs:$(realpath "$d")"; done
export LEAN_PATH="$libs${LEAN_PATH:+:$LEAN_PATH}"
cd "$out"
cp "$here"/*.lean .
cp "$here"/../parent3_next_layer/Parent3ContainedShort.lean .
modules=(TaggedReplay TagPhysics WitnessIngress WitnessCheckSound Parent3ContainedShort Parent3ShortTag AlignedShortTag RootShards Stride101Shards)
if [[ "${COMPACT_PHASE49:-0}" == 1 || "${COMPACT_Q840:-0}" == 1 || "${COMPACT_ROW89:-0}" == 1 ]]; then
  modules+=(Phase49JoinCompat Phase49ApplyCompat Phase49ShortTag PhaseExtendedShards)
fi
if [[ "${COMPACT_Q840:-0}" == 1 || "${COMPACT_ROW89:-0}" == 1 ]]; then
  modules+=(Q840ShortTag Q840ExtendedShards)
fi
if [[ "${COMPACT_ROW89:-0}" == 1 ]]; then
  modules+=(Row89ShortTag Row89ExtendedShards)
fi
for module in "${modules[@]}"; do
  "$lean" -j1 -DautoImplicit=false -DwarningAsError=true -o "$module.olean" "$module.lean"
done

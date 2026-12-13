#!/usr/bin/env bash
set -euo pipefail

src="$(cd "$(dirname "$0")/../.." && pwd)"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp -R "$src/RudinABC" "$scratch/RudinABC"
patch -d "$scratch" -p1 < "$src/integration/openai-abc/compat.patch"
cp "$src/integration/Unconditional.lean" "$scratch/Unconditional.lean"
cat > "$scratch/lean-toolchain" <<'PIN'
leanprover/lean4:v4.34.1
PIN
cat > "$scratch/lakefile.toml" <<'PIN'
name = "rudin_unconditional"
version = "0.1.0"
defaultTargets = ["Unconditional"]

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"

[[lean_lib]]
name = "RudinABC"

[[lean_lib]]
name = "OAI"

[[lean_lib]]
name = "Unconditional"
PIN

cd "$scratch"
lean --version
lake update
python3 "$src/integration/openai-abc/fetch.py" "$scratch"
mapfile -t roots < <(
  { cat abc-imports.txt; sed -n 's/^import \(Mathlib\.[[:alnum:]_.]*\)$/\1/p' RudinABC/*.lean; } |
    grep -E '^Mathlib([.]|$)' | sort -u
)
lake exe cache get "${roots[@]}"
lake build Unconditional
lake env lean Unconditional.lean | tee axioms.txt
python3 - <<'PY'
import pathlib, re
text = pathlib.Path("axioms.txt").read_text()
deps = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S))
std = {"propext", "Classical.choice", "Quot.sound"}
expected = {"RudinABC.uniformIntegerRudin", "RudinABC.formalConjectures_rudin"}
if deps.keys() != expected:
    raise SystemExit(f"Wrong set of audited declarations: {deps.keys()}")
for theorem, raw in deps.items():
    axioms = {part.strip() for part in raw.split(",") if part.strip()}
    if not axioms <= std:
        raise SystemExit(f"{theorem}: unexpected axioms {axioms - std}")
print("Unconditional Rudin: both statements checked; only standard Lean axioms")
PY

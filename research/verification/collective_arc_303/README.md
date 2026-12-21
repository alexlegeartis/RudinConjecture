# Collective pair-support replay for prefix 0, 101, 102, 303

For each of 26 possible fifth offsets, use four sets of candidates for
positions 5 through 8 (zero-indexed). If a candidate in one set has no
compatible partner in another, it cannot occur in a legal continuation.
Here compatibility tests whether a pair, together with two chosen
positions, survives the supplied quartet rules. The same sequence of
nine deletions empties the final set in all 26 cases.

The resulting certificate uses 3,096 normalized cut shapes instead of
4,191 in the earlier forward-neighbor certificate for the same prefix.
It does not cover other prefixes or imply a comparable speedup of the
whole search. `ArcRule.tex` states the general deletion rule.

Replay from `lean/` after building the project library:

```sh
proof=$(realpath ../research/verification/collective_arc_303)
tmp=$(mktemp -d)
xz -dc "$proof/plan.json.xz" > "$tmp/plan.json"
(cd "$tmp"; python3 -B "$proof/emit_collective.py" > Standalone.lean;
 python3 -B "$proof/emit_raw.py" > RawArc.lean)
{ printf 'import Std\nimport StrongRudin.Search\nnamespace StrongRudin.Search\n';
  sed -n '/^namespace CollectiveArc$/,$p' "$tmp/Standalone.lean"; } > "$tmp/CollectiveArc.lean"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -s 32768 -M 3800 --root="$tmp" -o "$tmp/CollectiveArc.olean" "$tmp/CollectiveArc.lean"
lake env lean -j1 -s 32768 -M 3800 --root="$tmp" "$tmp/RawArc.lean"
```

`CollectiveArc.checked` checks the collective deletions.
`CollectiveArc.Raw.no_twenty_one_raw` transfers the result to the
recorded table packaged with the proof. The data come from bounded C++
queries for this prefix. Neither the arithmetic correctness of those
queries nor the rest of the first-offset branch is certified here.

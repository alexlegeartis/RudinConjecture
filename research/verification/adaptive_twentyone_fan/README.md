# Forward-neighbor certificate for one stride-101 prefix

For the exact prefix `[0,101,102,303]`, the certificate excludes any nine
increasing hits satisfying the first nine stride-101 deadlines, provided
all their quartets are accepted by the sparse table. Consequently it
also excludes a 21-hit extension under the same premise. It does not
cover the remaining prefixes with first positive offset 101.

For each possible fifth, sixth and seventh hit, the checker intersects
translated quartet rows to obtain a superset of possible final offsets.
It proves that this superset has at most one element using
`v &&& (v-1) = 0`. The companion `ForwardFanRaw.lean` specifies exactly
how production rows can be used: none of their allowed bits may be
marked for deletion in the sparse table on the queried span through 808.
That finite production comparison, and arithmetic soundness of
production exclusions, are not supplied here.

Opt-in replay from `lean/`, after building the library:

```sh
proof=../research/verification/adaptive_twentyone_fan
tmp=$(mktemp -d)
xz -dc "$proof/thin9.json.xz" > "$tmp/thin9.json"
cp "$proof/"{emit_fan.py,ForwardFanRaw.lean} "$tmp/"
(cd "$tmp" && python3 emit_fan.py > ForwardFan.lean)
lake env lean -j1 --root="$tmp" -o "$tmp/ForwardFan.olean" "$tmp/ForwardFan.lean"
LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" lake env lean -j1 --root="$tmp" "$tmp/ForwardFanRaw.lean"
```

The sparse mask records 4,195 rejected bits in 409 rows. All unlisted
bits through offset 2020 remain allowed. `ForwardDegree.checked`
validates the generated witness in the Lean kernel; `ForwardDegree.control`
verifies that the supplied eight-hit example remains live. Neither
the generator nor the provenance of the masks is part of the kernel
computation.

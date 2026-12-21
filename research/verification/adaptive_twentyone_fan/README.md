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

## Compare the archived C++ rows

The archived export records the additional cuts observed by the same
bounded query run. The next check proves that only the listed 409 row
addresses matter and verifies the required disjointness in 26 kernel
blocks. It establishes transfer from this immutable export, not the
arithmetic validity of its cuts or equality with a full production table.

Continue from the temporary directory established in the commands above:

```sh
xz -dc "$proof/oracle-rows.json.xz" > "$tmp/oracle.json"
python3 "$proof/emit_support.py" "$tmp/thin9.json" > "$tmp/ForwardFanSupport.lean"
python3 "$proof/emit_archive.py" "$tmp/thin9.json" "$tmp/oracle.json" > "$tmp/ForwardFanArchive.lean"
cp "$proof/ForwardFanSupportBridge.lean" "$tmp/"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for n in ForwardFanRaw ForwardFanSupport ForwardFanSupportBridge; do
  lake env lean -j1 -s 32768 -M 3000 --root="$tmp" -o "$tmp/$n.olean" "$tmp/$n.lean"
done
lake env lean -j1 -s 32768 -M 3000 --root="$tmp" "$tmp/ForwardFanArchive.lean"
```

## Neighboring live prefix ending in 302

The separate replay for `[0,101,102,302]` shares the generic forward-neighbor
rule, not the certificate for 303. The verified eight-hit control is
`[0,101,102,302,398,421,577,677]`. For the 302 prefix the Lean checker rules
out a ninth hit relative to its own cuts; transfer to other rows takes
the finite premise `Sibling302.verifyRaw r = true` over 662 addresses.
This certificate does not verify the arithmetic oracle.

From `lean/` with the same temporary directory and compiled `ForwardFan`:

```sh
base64 -w0 "$proof/p302-packed.json.xz" | python3 "$proof/emit_302.py" |
  sed 's/^import StrongRudin.ForwardFan$/import ForwardFan/' > "$tmp/Sibling302.lean"
LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" lake env lean -j1 -s 32768 -M 3000 --root="$tmp" "$tmp/Sibling302.lean"
```

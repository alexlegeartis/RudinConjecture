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

The recorded C++ comparison for 302 can also be replayed. The bundle
contains the 662 queried rows extracted from the frozen oracle transcript
(compressed transcript SHA-256
`a139af4342b468894b8125355b556883704b182d9f4fedeb49f6b3031be4ddb8`).
This is a comparison against recorded outputs, not a proof of the
arithmetic that produced them. Continue from the same directory and
generated `Sibling302.lean` above:

```sh
python3 "$proof/emit_archive_302.py" "$proof/p302-archive-rows.json.xz" \
  "$proof/p302-packed.json.xz" > "$tmp/Archive302.lean"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -s 32768 -M 2800 --root="$tmp" -o "$tmp/Sibling302.olean" "$tmp/Sibling302.lean"
lake env lean -j1 -s 32768 -M 3000 --root="$tmp" "$tmp/Archive302.lean"
```

`Sibling302.archived302_checked` supplies the finite transfer premise for
the archived rows and no other table.

## Neighboring live prefix ending in 300

The independent certificate for `[0,101,102,300]` rules out the first
eight positions under the stride-101 deadlines. It uses one compact
four-further-hit walk instead of the nine-position fan. Its finite
row premise `Sibling300.verifyRaw r = true` covers 644 addresses
through offset 707. A seven-hit continuation was observed in the
source data; the result certifies absence of eight, not absence of seven.
Arithmetic soundness of the recorded cuts is not supplied here.

From `lean/`, after building the library:

```sh
proof=../research/verification/adaptive_twentyone_fan
tmp=$(mktemp -d)
base64 -w0 "$proof/p300-packed.json.xz" | python3 "$proof/emit_300.py" > "$tmp/Sibling300.lean"
lake env lean -j1 -s 32768 -M 3200 --root="$tmp" "$tmp/Sibling300.lean"
```

The 644-row transfer for 300 can now be replayed against its independent
frozen archive. It preserves the live seven-hit control
`[0,101,102,300,305,442,601]`. The result does not certify the
arithmetic or claim that these are the full production rows.

```sh
python3 "$proof/emit_archive_300_hex.py" "$proof/p300-archive-rows.hex.json.xz" \
  "$proof/p300-packed.json.xz" > "$tmp/Archive300.lean"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -j1 -s 32768 -M 3000 --root="$tmp" -o "$tmp/Sibling300.olean" "$tmp/Sibling300.lean"
lake env lean -j1 -s 32768 -M 3000 --root="$tmp" "$tmp/Archive300.lean"
```

The checked transfer is `Sibling300.archived300_checked`; it supplies
the finite premise for `Sibling300.archived300_no_eight`.

## Recorded frontier under 101, 102

The opt-in frontier replay counts 131 reachable next positions and 128
outside the checked corridor 297–303. The 296 control is a complete
ordered list compatible with the projected recorded cuts. It is not
a square progression or a survivor of the full arithmetic oracle.

```sh
python3 "$proof/emit_frontier_101_flat.py" "$proof/p296-normalized-projection.json.xz" \
  "$proof/first-row-101-102.hex" > "$tmp/RecordedFrontier101.lean"
lake env lean -j1 -s 32768 -M 3000 --root="$tmp" "$tmp/RecordedFrontier101.lean"
```

The projected recorded model also permits a different 296 list that
first fails the two-slope Short test at index 10. Its deficit is 601.
The full list satisfies the forward deadlines, so this identifies a
specific missing cut; it is not an arithmetic or production survivor.

```sh
python3 "$proof/emit_recorded_short296.py" "$proof/short296-projected-rows.json.xz" \
  > "$tmp/RecordedShort296.lean"
lake env lean -j1 -s 32768 -M 3000 --root="$tmp" "$tmp/RecordedShort296.lean"
```

The exact [0358 exclusion](Symmetric358.md) removes the physical
quartet used by the recorded Short counterexample above.
[Symmetric358.lean](Symmetric358.lean) checks the local residue argument,
finite point counts, and the ingress conditional on the rational-point
classification. This does not modify the recorded data or close the corridor.

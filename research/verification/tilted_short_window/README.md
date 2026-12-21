# Optional 8-hit search for the short window

The current theorem uses the larger small certificate. This independent
certificate is an alternative, not a replacement for that theorem.

Maximizing the offset minus a linear potential gives stride 9 and at most
eight hits for 5–21 original hits. The four search cases have spans 11, 20,
29 or 63. At least 22 original hits still use the unchanged stride-101
21-hit search. The local arithmetic test radii remain 96 and 2020.

After building the Lean library, check this fixture from the repository root:

```sh
(cd lean && lake env lean -j1 -DautoImplicit=false -DwarningAsError=true \
  -DmaxRecDepth=4500 -s 16384 -M 2400 \
  ../research/verification/tilted_short_window/TiltedShortWindow.lean)
```

`Search.SixtyThree.pass5` through `pass8` check all four walks by kernel
reduction. `Search.SixtyThree.keep01211` verifies both orientations and
all allowed dilations of the realizable key (1,2,11). The conclusion
`Search.SixtyThree.exclude` still assumes `Tilted.Safe` for the actual
square hits. This assumption asserts arithmetic correctness of the
excluded rows in the selected windows including the surrounding hits.
Neither the Lean walk nor the C++ exporter proves that arithmetic.

The packed data was restricted from the original `checks/export_small.cpp`
binary output, SHA-256
`089cba5eb65eedb2a62b161aa8a1a545e8de9cdb0d914c4770226927eb5cf613`.
See `data.py` for the packed rows generator. It keeps unexamined shapes,
the key (1,2,11), and distances 64–96 allowed. No new C++ execution is
needed for the Lean command. A count of 6,454 excluded normalized shapes
is a property of the selected table, not a certificate of their truth.

## Refinement of the frozen short table

The original short export is bundled as `table.raw.xz`. The following
opt-in check verifies that every allowed ordered bit through 63 from that
export is also allowed by the stride-9 table. From `lean/`, after building
the library:

```sh
proof=../research/verification/tilted_short_window
tmp=$(mktemp -d)
cp "$proof/TiltedShortWindow.lean" "$tmp/"
lake env lean --root="$tmp" -o "$tmp/TiltedShortWindow.olean" "$tmp/TiltedShortWindow.lean"
xz -dc "$proof/table.raw.xz" > "$tmp/table.raw"
sed 's/^import StrongRudin.TiltedShortWindow$/import TiltedShortWindow/' "$proof/TiltedSubmask.lean" > "$tmp/Check.lean"
python3 "$proof/frozen.py" ../checks/small.py "$tmp/table.raw" >> "$tmp/Check.lean"
LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" lake env lean -j1 --root="$tmp" "$tmp/Check.lean"
```

`FrozenNinetySix.exclude` still requires the physical anchor guards and
the arithmetic callbacks `RecordAccept` and `NineAccept` for the original
table. The frozen bytes are not a proof of the arithmetic, and this
replay does not construct `SmallCertificate`.

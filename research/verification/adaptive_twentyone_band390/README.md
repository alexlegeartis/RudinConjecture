# Production band 390–403 in the 21-hit search

At parent `[0,101,102,303]`, only 402, 396, 393, and 392 remain in this band after the recorded row cuts. Their projected walks have 3, 3, 5, and 8 nodes respectively, and Lean checks all four. The proof transports these checks back to the original traversal for actual choices in 390–403.

From the repository root, after building the Lean library:

```sh
fixture="$(mktemp)"
trap 'rm -f "$fixture"' EXIT
python3 research/verification/adaptive_twentyone_band390/replay.py "$fixture"
(cd lean && lake env lean -j1 -DautoImplicit=false -DwarningAsError=true \
  -DmaxRecDepth=4500 -s 16384 -M 2400 --stdin) < "$fixture"
```

The Python step checks the existing three tapes and the two new compressed tapes, recreates the 140 packed masks, and generates the byte-exact Lean proof (SHA-256 `17e2235dddd68666acf0b681e46d46998909bed7e379d46aa60792462fb2a799`). It does not run the C++ oracle. The Lean phase checks the coverage and transfer theorem `AdaptiveTwentyoneBand390.children_390_403`. This theorem assumes the finite comparison of 140 masks with the production rows and the incoming live bit for 303. It does not prove the underlying arithmetic, cover choices below 390, or repeat offset 404.

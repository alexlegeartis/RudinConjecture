# Complete immediate interval at a literal first-offset-three parent

The actual historical row at index 44 in
`research/verification/sorted_signs/Archive90.lean` has the 15-hit prefix
`[0,3,122,143,216,304,330,407,559,612,745,806,913,1074,1197]`.
These positions are real: the entire archived row is square in the
progression with anchor 1 and step 120.

For **every** natural anchor A and positive step q at most 2^4000
realizing all 15 parent hits, the first-offset-three phase is
`q = 120*A`. As A itself is a nonzero square, square scaling cannot
change the status of a candidate. The exact next choices among
**1198..1515** (318 positions, the whole immediate stride-101 interval)
are **1261, 1274, 1340, 1394, 1463, 1477**. All six really are squares in
the unit-scale physical progression. This is not a claim that any such
child has a sufficient continuation, let alone belongs to a Short
record. There is no primitive or recorded-row premise.

For each certified prime with p not dividing q, the union of the two
normalized square-character fits, zero included twice, consists only of
the listed inverse of 120. Thus each prime divides q times the absolute
value of 120*A-q, whether or not it divides q. The squares at offsets
0 and 3 give a strict integer bound below 2^12009 on that product for
the stipulated q cap. The exact coprime 1038-prime product has 12014
bits (largest prime 12007), which forces the target difference to zero.
The checked half-square-mask lemma only generates
roots 0 through floor(p/2); the proof covers the omitted negatives
exactly, so this uses fewer integer operations without a new assumption.

* `StrongRudin.SquareMaskHalf.halfSquareMask_eq`: generic exact mask speedup.
* `StrongRudin.Recorded3.ratio_parent`: actual phase.
* `StrongRudin.Search.Parent3.square_iff_normalized`: square-status
  equivalence for *any* next offset.
* `complete_immediate_interval`: exact six successors in the full range.

The bounded old-mask diagnostic in `provenance.json` retained 232
positions (including all six actual squares). This is historical
conservative data only, not a statement about the present production table;
the arithmetic proof uses none of it. Separate read-only
`verify_interval_provenance.py` takes eight hashed previous sources to
reproduce the diagnostic.

## Opt-in replay
In a writable extraction, `sha256sum -c REPLAY.SHA256`, then
`bash replay_parent3.sh /absolute/path/to/lean` with Lean 4.33.1.
Independent deterministic `generate.py` also performs a plain scan of
the two fits for each certified prime. The theorem checks as pure Lean
with the included generic sources, no old numerical archive, C++,
tree traversal, or default CI. Serial Lean, 19-second cap per file.

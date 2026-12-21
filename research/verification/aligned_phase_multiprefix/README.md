# One arithmetic phase certificate shared across three archived first offsets

The literal archived 21-hit rows 246, 251 and 277 (zero-based index of
`research/verification/sorted_signs/Archive90.lean`) have respective
first offsets **52, 58, 78**. Their 18-hit prefixes share a single
translated 15-label core, with shifts **85, 0, 78** respectively:
```
[0,58,131,245,279,391,440,660,763,989,1189,1255,1309,1378,1392]
```
They are genuine square-hit progressions at q=120, with bases
**1, 10201, 841** respectively. The core is already present at depth 17
in row 251; the other two contain it at depth 18.

For *any* actual occurrence of the common core with local anchor value B
and positive q at most 2^4000, the single arithmetic certificate forces
**120 B = 10201 q**. There are 1038 checked singleton prime rows (max
11953) and their exact coprime product has 12024 bits. Neither squarefree
normalization nor any search-row facts are arithmetic inputs. Generic
`phase_of_product` works for numerator at most 16384 and a checked
initial positive gap at most 60; the present core uses gap 58 and
numerator 10201.

Since 10201 = 101^2 = 1+120*85 and the local anchor is a square, scale
cancellation gives a common positive square factor u^2, step 120*u^2,
and ambient base (1+120*(85−s))*u^2 at an occurrence shift s≤85.
After normalizing, the whole ambient stock has root phase one modulo
120. Its previous rank-gap lemma contradicts the ordinary weak Short
span at K≥18. The reusable transport handles any numerator of form
1+120*h which is itself a square, provided its phase equality is proved.
Positive square-hit archive rows remain; these are **not** unconditional
square-hit tags or a C++ row change.

- `StrongRudin.MultiPhase.aligned_phase`: common arithmetic receipt.
- `transport_phase_one` and `phase_one_no_ambient_short`: exact generic
  scale/shift normalization and span obstruction from a supplied phase.
- `shared_cluster_shape`: one common proof for the three actual shapes.
- `no_short_of_shared_cluster` and `no_short_of_translated_cluster`:
  whole same-stock physical subtrees under the checked Short span.

The bounded literal-archive census in `archive-diagnostic.json` uses only
the originally archived 288 rows, not current traversal data. It finds
this core in exactly these three full rows, with one at depth 17 and
three at 18. That observation does not cover unrecorded rows.

## Opt-in replay
Use precompiled dependencies from the earlier parent3-interval and
parent3-next-layer archives (both already opt-in; do not rerun them for
this replay), and supply any transitive generic libraries on LEAN_PATH.
After extraction:
```
sha256sum -c REPLAY.SHA256
bash replay_aligned_cluster.sh /absolute/lean /compiled/parent3 /compiled/parent3-short-gap
```
Dependencies' archive SHA256:
parent3-interval `8a25fbb97a81c0f287374f623364124a1fbe16f7972fa89816494be796f8337b`;
parent3-next-layer `3abb5b48532c93e454913b8a85eb11e0c0a6086c93f79fa0a325de3148fae74e`.
Lean 4.33.1 strict serial, 19-second per-file cap. No tree search, C++
arithmetic claim, path composition, or default CI.

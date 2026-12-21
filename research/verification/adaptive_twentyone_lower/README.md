# Complete production parent replay (21 hits)

At prefix `[0,101,102,303,404]`, the feasible upper cutoff for the next offset is 505. The nine new packed cuts rule out every offset from 405 through 465. The existing neighboring proof covers 466 through 505. Together they exclude every continuation of this exact five-hit prefix.

`AdaptiveTwentyoneLower.parent_of_verified` proves this claim for the original traversal. It assumes three explicit finite row comparisons and the two arrival bits for the prefix. This does not certify the C++ arithmetic behind those bits, or close any larger branch.

Check the recorded comparisons from this directory:

```sh
cat ../adaptive_twentyone/oracle.json.gz.b64 \
    ../adaptive_twentyone_neighbors/oracle.json.gz.b64 \
    oracle.json.gz.b64 | python3 verify.py
```

The checker prints `VALID 9 61 46 129 1555`, followed by peak memory.
The producer uses the same `query.cpp` oracle in `../adaptive_twentyone` and checksum-verifies both earlier tapes before reusing them. It checks only the 61 offsets under this parent, not a global search. Raw tape SHA-256: `78b6683cb0dd4932214049fd5683bb6ca9a81a0329ddd93a2571e34474e7d04a`.

After building the Lean library, check all three fixtures together from the repository root:

```sh
{
  cat research/verification/AdaptiveTwentyone.lean
  printf '\n'
  tail -n +2 research/verification/AdaptiveTwentyoneNeighbors.lean
  printf '\n'
  tail -n +2 research/verification/AdaptiveTwentyoneLower.lean
} | (cd lean && lake env lean -j1 -DautoImplicit=false -DwarningAsError=true -DmaxRecDepth=3000 -s 16384 -M 2400 --stdin)
```

Input SHA-256: `a3dca479f908c1b240aca2054f67a0464858d1ccff76e4b044397836b5e9a00c`. The fixture is opt-in and does not trigger a large CI replay.

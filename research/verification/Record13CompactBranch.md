# Kernel replay of one archived 13-hit branch

[Record13CompactBranch.lean](Record13CompactBranch.lean) checks the complete
branch beginning at offsets `[0,2]` against a fixed historical Boolean
table. The inclusive span is 57. The file checks 45 live children
separately, then composes them to prove `Record13Full.full_reference`, the
original verifier's result on this branch.

The input table is packed from the archived `allowed13.tsv` (17,774 rows,
SHA-256 `2aab0943f44aa07417cbc00a46bbfda9ed4d2f37425abd3c7103740a2e0183e7`).
The 78 coloring certificates are hints; the checker validates them.
This does not certify the arithmetic behind the archived table and does
not concern a branch of the current 21-hit search.

To replay after building the Lean project:

```sh
cd lean
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true \
  ../research/verification/Record13CompactBranch.lean
```

The strict reference run took 38 seconds and about 2.1 GiB of memory.
This optional replay is not part of the default proof workflow.

# Exact 14-position obstruction at the old 1578 repair

The 14 recorded offsets are
`[0,332,387,455,488,519,564,635,1053,1168,1235,1284,1576,1578]`.
If all are squares in one progression with positive step at most `2^4000`,
the exact two-sign residue tests force 369 distinct primes to divide the
step. Their product is larger than the cap. This uses neither a primitive
gcd nor a record-span hypothesis. Translation of the offsets preserves
the same step. At the named old 19-hit parent the executable tag triggers
only at choice 1578 through offset 2020. It is not a quartet-table cut or
an exhaustive result for other children.

## Opt-in replay

[Exact Lean replay archive](early1578-replay.tar.xz), SHA-256
`fa855b905d08337a26fa0a122207d499c43ebf1c5c65b1cb95bef8774b59353c`.
Extract to an empty directory, verify `sha256sum -c REPLAY.SHA256`, then
run `bash replay_early1578.sh /absolute/path/to/lean` with Lean 4.33.1.
The recorded serial verification of 47 batches and their join took
about two minutes. The archive also contains the final tag proof and
its exact receipt. Nothing in this directory runs in default CI.

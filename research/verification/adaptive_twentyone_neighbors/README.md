# Two high children in the 21-hit search

For the production prefix `[0,101,102,303,404]`, the exact offset bound for the next choice is 505. The recorded row masks exclude every choice from 466 through 505 other than 491 and 498. Those two children have no ordered continuation, using the sibling certificate here and the previous certificate in `../AdaptiveTwentyone.lean`. Offsets below 466 are outside this certificate.

`AdaptiveTwentyoneNeighbors.high_children_of_verified` proves that result assuming the two exact recorded row comparisons and the live 303/404 path bits. It does not assume that the observed child is live: that follows from it being an actual choice. The truth of the C++ arithmetic verdicts is separate from this fixture.

Independently replay the recorded data from this directory:

```sh
cat ../adaptive_twentyone/oracle.json.gz.b64 oracle.json.gz.b64 | python3 verify.py
```

A successful replay reports `VALID 19 766 308 1177 788`, followed by peak memory. This checks the concrete tapes and masks, not the arithmetic behind the C++ oracle replies. The new tape uses 1,177 fresh classifications and 458 reused zero classifications in the certificate. To regenerate it, run `produce.py` with the existing sibling-directory `query.cpp` oracle executable; no full search is needed. The new raw JSON SHA-256 is `523dade8f34b645f57cb8a084912b59443c238d4013a1c36242c750723325c7a`.

After building the Lean library, reproduce the opt-in proof from the repository root:

```sh
{ cat research/verification/AdaptiveTwentyone.lean; printf '\n'; tail -n +2 research/verification/AdaptiveTwentyoneNeighbors.lean; } |
  (cd lean && lake env lean -j1 -DautoImplicit=false -DwarningAsError=true -DmaxRecDepth=3000 -s 16384 -M 2400 --stdin)
```

The source stream for this check has SHA-256 `b667ad3c963202d222c5131ec0c3ac876d6acb0b678d4b1b81541f0bf5a12f76`. This is an opt-in fixture; normal workflows do not replay it.

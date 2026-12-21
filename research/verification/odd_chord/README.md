# Odd-multiple height bounds for the quartet check

This opt-in experiment bounds odd multipliers from a single computation
of the height of 32T for each primitive quartet. The height is
H([X:Z]) = X + vZ in reduced nonnegative projective coordinates. See
[the derivation](lemma.tex) for the addition and duplication inequalities.

`OddChord.lean` checks the resulting inequalities from explicit
addition, duplication and cutoff premises. `Floors.lean` checks the
integer inequalities for five bands from `BandInput`; it does not
derive these hypotheses from a real counterexample. The necessary
elliptic curve and determinant adapters are not included.

For K at least 220, the proposed bounds retain 219 of 2,902 odd
multipliers for the 69 extra forms, and 270 of 2,851 in a separate
128-form archive sample. Lean checks the new counts and the positive
low-step control; the Python script checks the comparison counts.
These are counts of multipliers, not forms or search-tree nodes. All
197 sampled forms retain at least one multiplier in this band.

Replay with Lean 4.33.1 and Python 3:

```sh
bash verify.sh
```

This is not part of normal CI, and does not change either search
certificate. The exact samples are in `Cases.lean`.

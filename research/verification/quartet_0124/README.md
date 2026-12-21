# Every signed scale of one normalized quartet in the nine-hit search

This opt-in replay checks the arithmetic for normalized quartet
`(0,1,2,4)` in a window of width 96 containing nine square hits.
It covers all positive dilations 1–24 and both orientations. It is not
the five-hit record verification or a full search certificate.

* `Pilot0124FifthOrbit` excludes multiplier 5 using the signed
  homogeneous identity and the physical primitive root.
* `Pilot0124FastRoster` verifies 370 projective trace residues from the
  original recurrence, then reuses them with the exact square masks;
  `Pilot0124RemainingScales` finishes the scale shards for all odd
  multipliers 7 through 79. No C++ bit is an input.
* `Pilot0124AllScales` assembles those theorems with the same-root
  multiplier-3 guard. Its output still requires the curve point's
  signed odd orbit identity and a geometric upper bound of 79.

After normal project builds, extract to a writable temporary directory.
From the repository's `lean/` directory (so Lake supplies Mathlib
imports), run:

```sh
lake env bash /absolute/path/to/extraction/replay.sh "$PWD/.lake/build/lib/lean"
```

The script copies only this repository's built StrongRudin modules to
an isolated directory, so it never overwrites the normal build. It checks
the exact source manifest and builds six modules serially. This replay is
not part of default CI.

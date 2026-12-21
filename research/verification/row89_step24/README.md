# Historical stride-101 row 89: step-24 phase and benchmark control

In the 288 historical archived windows (zero-based), row 89 has first
positive offset 11 and final offset 2020. It is an actual square-hit
selection at (A,q)=(361,24). It is not claimed to survive the true
arithmetic table. The original stride-101 interfaces, `Arithmetic 20
101` and `Anchor.check`, both exclude q=24, consistently with the
paper's normalized list `q\ne24` and the existing `Short.ne24` theorem.

`Row89Join.row89_ratio` (namespace `StrongRudin.DenPhase` in the file
`Row89Join.lean`) forces 24 B = 361 q under literal square hits at its
15 prefix offsets and 0 < q <= 2^4000. All 1040 prime checks use both
quadratic characters, retaining zero. For any p dividing q the
factor q itself absorbs p. For every other p, the phase check forces
p | 24 B - 361 q. Coprime modulus product is at least 2^12032; the
proved bound on q times the absolute cross difference uses the first
gap 11. These checks do not use the production row oracle.

`Row89Apply.lean` handles translation in an ambient progression.
`row89_primitive_shape` forces q=24 for primitive (A,q).
`row89_exclude_non24` is thus applicable under actual Short.ne24.
`row89_weak_only_benchmark_phase` says the weak Short span in the
presence of the prefix forces A=k^2, q=24 k^2 and translation 15
(with the first hit at position 0), not nonexistence. It allows the
explicit normalized benchmark control.

In `Row89Control.lean` the unshifted row has 68 actual square indices
in (A,q,N)=(361,24,2021), not 21; both corresponding benchmark
lengths 2020 and 2021 have 73. Translation by +15 places all 21
selected indices in (1,24,2036), a true 74-square standard record
(previously 73), saturating 2K+8(N-1)=3K^2. Weak span alone cannot
exclude this equality. Full 2020 width also gives K>=74 in any
purported ambient Short stock.

The prefix already fits stride 90; the full row does not. On the
historical archive, only that row contains a translate of this
prefix. This is not a completeness statement, a raw quartet bit,
or a rerun of either finite search.

Replay (Lean 4.33.1): `sha256sum -c REPLAY.SHA256`, then
`bash replay_row89.sh /absolute/path/to/lean`. The optional generator
accepts only the original Archive90.lean SHA256
df7c8f5015926dd60618a60425f81889717da76bf41c3247493f43e1cc42fb15.

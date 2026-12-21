# First offset 67: two 16-hit parents

The frozen Lean 4.33.1 replay proves that the shared 15-hit core of
historical rows 268–271 forces `840 B = 841 q` for actual square hits
with `0 < q ≤ 2^4000`. The step-840 span bound excludes any actual
weak-span stock with at least ten hits containing either translated
parent. The conclusion uses no C++ row bits. A separate primitive
step-1320 example with the same first three offsets confirms that
these offsets alone cannot determine the phase.

This neither covers all first-offset-67 branches nor provides a
production search certificate.

Archive SHA-256:
`aa7fc7eff2ed8e0a749e2e5ff7396dc8203ee8eadb6f38198bda8c83c58f48b7`.

Extract in a fresh directory, run `sha256sum -c REPLAY.SHA256`, then
`bash replay_first67.sh /absolute/path/to/lean`.

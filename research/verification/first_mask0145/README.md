# First five-hit mask 01245

This optional replay checks that the mask 01245 forces
`6240360 ∣ q`, the reduction of its subquartet 0145 to
`y² = x(x+1)(x+16)`, and the local residue arithmetic for that
curve. The resulting cut for all positive steps takes the bound
`x ≤ 4` on affine rational points as a hypothesis. The archive
documents a classical proof of that bound, but its global rank and
torsion steps are not formalized here. This is not a certificate
for the exact-span-seven mask 01247 or for all five-hit masks.

Archive SHA-256:
`bfc4986cab54e81cec37599372e53832f01afc94b8b9d8d7474e75d9594d2541`.

Extract in a fresh directory, run `sha256sum -c REPLAY.SHA256`,
then run `bash replay_first_mask.sh /absolute/path/to/lean /absolute/olean-root`
with the pinned Lean 4.33.1 and the dependencies described in the archive.

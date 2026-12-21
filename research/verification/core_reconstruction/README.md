# Exact record obstruction for one 20-position core

The fixed core underlies the slope-90 repairs at 1578 and 1598.
For a primitive progression with positive step at most 2^4000,
1,054 singleton residue tests force its value at the core's
anchor and its step to have ratio 961/840. The core is real: at step
840, all its terms are squares. But a progression with that step
and residue cannot meet the benchmark span for a short record
with at least 20 hits. The inclination of the window is not an
assumption in the arithmetic theorem.

The final Lean theorem is
`StrongRudin.Recorded1578.no_primitive_record_with_core_certified`.
It has no unverified residue-table input. It requires the full core
and the stated record hypotheses, so it is not a quartet-table bit
or a completeness proof for any slope.

## Opt-in replay

The [replay archive](core-singletons-replay.tar.xz) contains Lean source,
the literal residue roster, a deterministic chunk generator, the exact
join and receipts. SHA-256:
`6d515937f2bb66cd61faeefc316ad34e4b705b57ed04666f8ed77528cf67b46d`.

Extract into an empty directory, run `sha256sum -c REPLAY.SHA256`,
then run `sh replay_core_singletons.sh /absolute/path/to/lean fresh-output-dir`
with Lean 4.33.1. All 88 independent chunks and the literal roster join
passed the Lean kernel. The serial run took about seven minutes with
a 20-second per-process cap; this is not part of default CI.

## Mixed three-child replay

[`Core840Terminal.lean`](Core840Terminal.lean) checks exactly offsets
1796, 1797 and 1798 under the actual fixed parent ending in 1598.
Offset 1797 is excluded by the full-core short-record theorem, not by
changing a quartet row. For 1796 and 1798, the required production row
zeros are explicit hypotheses. The two normalized keys `(6,17,49)`
and `(113,135,335)` both returned zero in the stride-101 C++ oracle
using `research/verification/quartet.hpp` (blob `c6e4c29e`). This
observation is not independent arithmetic soundness. The same Lean
file checks that the genuine 1716 sibling is outside this conclusion.

After the opt-in replay, run Lean 4.33.1 on this file with the generated
`CoreSingletonJoin.olean` and the project's compiled Lean library on
`LEAN_PATH`. This adds no work to default CI.

[`Core840Parent.lean`](Core840Parent.lean) checks the precise list
condition for the cut. The old slope-90 prefix lacks offset 1797;
only that next offset completes the core. The full core is itself a
stride-101 prefix, and no continuation can belong to a primitive short
record under the same arithmetic hypotheses, regardless of row bits.
This does not assert that the pure-hit window or its production prefix
is impossible: offset 1856 gives a genuine square in the step-840
progression. Compile `Core840Terminal` before `Core840Parent`.

## Translated and reflected core

[`Core840AffineTag.lean`](Core840AffineTag.lean) recognizes forward
translates anywhere in the stored list, not just literal offsets.
In the primitive short-record context such a translate is impossible.
A genuine slope-90 pure-hit control at step 840 and start 121 shows
that the translated tag is strictly broader than the old literal tag.

[`Core840Reflection.lean`](Core840Reflection.lean) excludes the reflected
core under the positive step cap alone, using the same certified
residue roster. In a strict 21-hit stride-101 list, reflection is also
excluded by the index bounds, and any rational affine copy within the
span 2020 has scale one. These are results for this one core, not
exhaustion of the stride-101 search. Compile `Core840Reflection` before
`Core840AffineTag` after the same opt-in replay.

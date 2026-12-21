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

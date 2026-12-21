# Soundness of the compact replay with Short cuts

This is a proof about a checker, not a completed check of the finite
search. The standalone modules are not imported by default CI.

- The checker-soundness theorem in `WitnessCheckSound` is named
  `StrongRudin.Search.Compact.WitnessIngress.certifiedCheck_sound`. It
  composes the three earlier cuts requiring only genuine square hits:
  [1578](../early_1578/README.md), [1912](../terminal_1912/README.md),
  and the [1536–1538 band](../parent65_band/README.md).
- `Parent3ShortTag` adds the one first-offset-three parent, only when
  the footprint of the actual witness lies inside the Short stock.
- The root theorem in `AlignedShortTag` is named
  `StrongRudin.Search.Compact.allShortCheck_sound`. It further includes
  the three [aligned phase-one parents](../aligned_phase_multiprefix/README.md).
  The witness supplies actual shifted square hits, the ambient interval
  and its quadratic span, and true quartet row tests. A successful
  checker run rules out such a witness. No full successful traversal
  or arithmetic correctness of frozen row bits is asserted.
- The separately verified [phase-49 cut](../phase49_cluster/README.md)
  is not yet wired into this checker.

## Replay

With Lean 4.33.1, provide already compiled module directories for the
three earlier cut archives above, the
[first-offset-three interval](../parent3_interval/README.md) and
[next layer](../parent3_next_layer/README.md), and the
[aligned phase-one archive](../aligned_phase_multiprefix/README.md).
Also provide the project's Lean library cache with
`StrongRudin.RefinementReplay` and its dependencies. In this directory:

```sh
bash replay_compact_short.sh /absolute/path/to/lean /absolute/compiled/library /absolute/compiled/archive-1 ...
```

The script builds only these proof modules and the contained-Short
adapter in a temporary directory. It does not regenerate arithmetic
tables, rerun the prime archives, or start the traversal.

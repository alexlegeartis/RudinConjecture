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
- The [phase-49 certificate](../phase49_cluster/README.md) extends the
  checker by recognizing containment of its core (not equality with
  any archival row). Its helper names are separated from the earlier
  aligned-archive helpers; the exact row arithmetic is reused.
- `Stride101Shards` checks the disjoint first-offset ranges 1–20, 21–40,
  41–60, 61–80, and 81–101. `PhaseExtendedShards` composes five *supplied*
  successes with the extended soundness theorem; it does not supply
  those successes or prove the underlying quartet row bits.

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

To include the extended checker, add the compiled phase-49 directory
to the dependency list and set `COMPACT_PHASE49=1`. For this combined
import, the script builds two tiny namespace-compatibility modules
derived from the exact phase-49 archive join/apply sources; it does not load the
original phase-49 join under the names shared by the aligned archive.

The script builds only these proof modules and the contained-Short
adapter in a temporary directory. It does not regenerate arithmetic
tables, rerun the prime archives, or start the traversal.

To test the optional step-840 integration, set `COMPACT_Q840=1` and
provide the compiled [step-840 archive](../q840_phase289/README.md)
in addition to the phase-49 dependencies. This includes the stronger
core-containment predicate and conditional five-shard composition.
It does not consume the separate step-24 archive as a generic tag.

With the optional row-89 archive compiled, `COMPACT_ROW89=1` also
builds `Row89ShortTag` and `Row89ExtendedShards` (and enables the
phase-49 and step-840 dependencies). Pass the compiled archive
directory as an additional cache to the replay script. The theorem
`no_non24_extended_five_shards_with_witness` explicitly requires a
primitive ambient progression with step different from 24. It joins
the five supplied Boolean passes; it does not prove them or their row
arithmetic. The standard step-24 equality case is not excluded.

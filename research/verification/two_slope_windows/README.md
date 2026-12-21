# Two slopes for the 21-hit window

This is an opt-in alternative for §6 of the Strong Rudin preprint. It
does not change the current Lean theorem, its arithmetic hypotheses,
or the GitHub workflow.

For (22 ≤ K ≤ 248), the proof uses the functions
(F_i=101i-n_i) and (G_i=96i-n_i) to find two overlapping windows.
A prefix found in one window must appear where the other window
forbids it. The resulting contradiction needs three local tests:

1. The shortness defect (96i-w_i) never exceeds 600.
2. The window starts with none of the nine prefixes in `marks`.
3. Either some positive-index (w_i ≥ 96i), or a suitably shifted
   minimum of (101i-w_i) starts with one of those prefixes.

The precise directional hypotheses and proof are in [lemma.tex](lemma.tex)
and `WindowTests.lean`. `exclude_from_table` takes explicit
`Reflects`, `Physical`, and `Verifier` hypotheses. The first two
connect a row relation to actual forward and reflected windows. The
third requires the local tests for each window allowed by the relation.

The kernel checks all three local tests on 288 lists from the
[historical Leaves archive](https://github.com/alexlegeartis/RudinConjecture/blob/23990f49b9b9bc4e05ae03ce9d9a77eec9314a13/lean/StrongRudin/Leaves.lean).
This does not show that the archive contains every admissible window,
nor prove that every cut in the base arithmetic table is sound.
The three tests may be easier to certify than full archive membership.
Neither coverage statement is assumed to hold for the current table.

The companion Python count is combinatorial, before arithmetic
exclusions. Its union bound is 37.328% of the nominal full lists;
this is not a runtime or search-node estimate. The separate
`RepeatedDistance.lean` theorem gives a repeated-distance result
over full hit lists and is not a premise of the two-slope proof.

## Replay

Run from this directory with Lean 4.33.1 on PATH:

```sh
lean -j1 -DwarningAsError=true WindowTests.lean
lean -j1 -DwarningAsError=true RepeatedDistance.lean
python3 -B audit.py
```

An optional path to the pinned historical `Leaves.lean` makes
`audit.py` compare all archived position lists in their original order.
No C++ search or GitHub Actions run is needed.

For a window with first gap at least 96, the marked-prefix and
return-or-shift tests are automatic. If its fourth position is at
least 258, the shortness test holds through index 9.
`Corridor101.lean` verifies these facts and checks a recorded
control in this corridor:

```sh
export LEAN_PATH="."
lean -j1 -o WindowTests.olean WindowTests.lean
lean -j1 Corridor101.lean
```

[ReflectKey.lean](ReflectKey.lean) proves that the actual normalizing key
is invariant under reflection, including midpoint ties. The alternative
`exclude_from_key_rows` removes the separate `Reflects` input for this
construction; `Physical` and `Verifier` are still explicit.

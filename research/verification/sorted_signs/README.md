# Sorted-sign determinant and slope-90 windows

`SortedSigns.tex` gives a mathematical route from the existing spectral
inequalities to the cutoff 220. The Lean model checks the algebraic
inequalities under explicit inputs and the window construction for
22 through 219. Instantiating the weighted family and variable-order
minor on the actual `RootData` for 220–248 remains open.

The archive contains 288 literal historical rows. None fit slope 90,
and one fits slope 91. `ArchiveBridge.lean` proves that *if* the older
rows cover the live slope-101 lists for a fixed table, then no list
survives at slope 90 for that table. This coverage hypothesis is not
supplied by the checked archive. The original `Certificate 20 101`
is unchanged.

[Slope-90 repair and arithmetic cut](Slope90Repair.md) exhibits a new
list consistent with the projected recorded exclusions at slope 90.
A separate repair is killed by the symmetric quartet (7,19,26).
The physical argument uses a rational-point classification which
the Lean file leaves explicit.

The four standalone files `SortedSigns.lean`, `Budget.lean`,
`Window90.lean` and `Archive90.lean` can be checked with Lean 4.33.1.
For `ArchiveBridge.lean`, make the built project's modules and a
compiled `Archive90` available on LEAN_PATH. `Slope90Repair.lean` needs
the existing `StrongRudin.Checker`; `Symmetric71926.lean` is standalone.
Run `python3 -B counts.py` to reproduce the counts before arithmetic
cuts and the historical roster statistics. No large search runs here.

`UnifiedWindow.lean` uses one maximizer to obtain both window
bounds. The small case uses a suffix span bound only if the maximizer
would leave too few terms; the large case uses spacing alone. The
adapter from the full `Short` object is not included.

`Q840Record.lean` checks the actual 21-hit progression `961 + 840i`
with repair 1598 and proves that a step-840 progression in the
same residue class cannot meet the record span with at least 20 hits.
This is not an exclusion based on the 21-hit window alone. The modular
argument forcing step 840 for the fixed 20-position core under the
step cap is not included in this Lean module.

`Window86ShortTail.lean` proves the conditional slope-86 window bound.
For 22 through 208, ordinary spacing suffices; at 209 the only extra
condition needed is that the final twenty hits span at least 23.
The module also checks a true slope-86 square window outside the
record context, so narrowing the window alone does not remove the
need for the record hypotheses.

`Q840AnchorStage.lean` gives a quadratic-span obstruction for ordered
square hits when the step is 840 and the anchor is congruent to 121.
It does not prove that a given window forces that step, or that the
production Anchor checker invokes this obstruction.

The subsequent [fixed-core reconstruction](../core_reconstruction/README.md)
checks the full modular certificate and excludes both repairs in the
short-record context. It does not classify all slope-90 cores.

[`RationalRecordWindow.lean`](RationalRecordWindow.lean) checks exact
rational slopes with the weaker suffix bound in `UnifiedWindow.lean`.
It obtains small and large spans of 82 and 1706 under the respective
input bounds (9–21 and 22–209 hits). Compile after `UnifiedWindow.lean`.
This does not check the narrowed search tables or retroactively change
the supported production thresholds.

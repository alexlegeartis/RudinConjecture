# Sparse certificate for the original short window

This opt-in replay retains the original stride 12, span 96, and
short-record spans 7, 12, 15 and 22. It uses 4,774 rejected
primitive forms: 4,773 selected from the frozen original export and the
four-square arithmetic progression excluded independently by
`Fermat0123Descent`. The generator does not prove the arithmetic of
the selected forms. The Lean kernel checks all four record walks,
the 12 branches of the nine-position walk, and that the form
`(0,1,2,11)` stays allowed in either orientation at every fitting scale.

Run from `lean/`, after building the library:

```sh
proof=../research/verification/sparse_short_window
source=../research/verification/tilted_short_window/table.raw.xz
tmp=$(mktemp -d)
python3 -B "$proof/emit_sparse.py" "$source" "$tmp/keys.csv" > "$tmp/Sparse96.lean"
xz -dc "$proof/keys.csv.xz" | cmp "$tmp/keys.csv" -
cp "$proof/FiveStart.lean" "$tmp/"
for n in FiveStart Sparse96; do
  lake env lean -j1 -s 32768 -M 3500 --root="$tmp" "$tmp/$n.lean"
done
```

`FiveStart.five` gives six primitive quartet shapes sufficient for a
separate attack on the five-position record. For the scale-one quartet `(0,1,2,4)`, the library theorem
`Pilot0124.Oriented.only_three_fifth` leaves only −3, 5 and 7 as
possible extra offsets in its own coordinates after the four-square
progression obstruction. The quartet itself occurs in `49+120n`.
The separately checked signed sieve rules out each extra offset for
odd multipliers 3 through 107; its application to actual candidates
still takes the group-coordinate and height-law premises.

At this stage neither `Arithmetic 8 12 table` nor
`RecordBlock.Arithmetic table` has been proved for the sparse table.
The optional replay is not a closed `SmallCertificate`.

## Independent coverage and Fermat check

After generating `Sparse96.lean` and `keys.csv` as above, run this
from the same checkout's `lean/` directory:

```sh
cp "$source" "$tmp/table.raw.xz"
python3 -B "$proof/audit_roster.py" "$tmp"
python3 -B "$proof/emit_roster.py" "$tmp/keys.csv" > "$tmp/Sparse96Roster.lean"
cp "$proof/Sparse96Fermat.lean" "$tmp/"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for n in Sparse96 Sparse96Roster Sparse96Fermat; do
  lake env lean -j1 -s 32768 -M 3500 --root="$tmp" -o "$tmp/$n.olean" "$tmp/$n.lean"
done
```

The independent audit checks the original export hash and all
142,880 ordered addresses. Lean checks that the canonical key roster
justifies the zero-bit coverage and that dropping either the Fermat
key or `(1,2,4)` breaks it. The theorem
`StrongRudin.Search.ShortPlan.table_bit_of_candidate_sources`
uses the classical four-square descent for `(1,2,3)` in both
orientations. It still requires mathematical exclusion hypotheses
for the 4,773 other normalized shapes, at every used scale and
location and in both orientations. These exclusions must be derived
under the actual ambient counterexample hypotheses. This is not a
claim that the quartet alone is impossible.

## Four alternative shapes for the five-position record

`FiveStartFour.lean` checks a separate cover using Fermat and four
primitive keys: `(1,2,5)`, `(1,4,7)`, `(1,5,6)`, `(2,3,5)`.
Eight explicit occurrence lists without the Fermat key show that
three normalized keys cannot cover all cases by this method.
Two of the four keys are not in the current sparse roster, so this
alternative is not used in the published table or its arithmetic.

```sh
lake env lean "$proof/FiveStartFour.lean"
```

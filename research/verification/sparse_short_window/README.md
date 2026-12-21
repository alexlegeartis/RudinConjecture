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
odd multipliers 3 through 79; its application to actual candidates
still takes the group-coordinate and height-law premises.

At this stage neither `Arithmetic 8 12 table` nor
`RecordBlock.Arithmetic table` has been proved for the sparse table.
The optional replay is not a closed `SmallCertificate`.

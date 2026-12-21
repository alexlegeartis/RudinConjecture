import StrongRudin.CompactCoverage

namespace StrongRudin.Search.Compact.RecordFixture

/-! A projected historical 13-hit fixture, inclusive span 57. Archived
table SHA-256 2aab0943f44aa07417cbc00a46bbfda9ed4d2f37425abd3c7103740a2e0183e7.
Only the rows used to check the [0, 2, 17] color certificate are listed.
This is not an arithmetic certificate or the production 21-hit table. -/

def projectedRow : Rows
  | 2, 17 => 240207002418544640
  | 15, 17 => 52533874746982400
  | 15, 18 => 233900170737090560
  | 15, 19 => 15303105831763968
  | 15, 21 => 127779325016539136
  | 15, 22 => 160475837202694144
  | 15, 23 => 244318012528656384
  | 15, 25 => 125370498090532864
  | 15, 26 => 264018558743216128
  | 15, 27 => 87596246428024832
  | 15, 28 => 69026063849619456
  | 15, 29 => 97811446305390592
  | 15, 31 => 243013802273013760
  | 15, 32 => 124107186006654976
  | 15, 33 => 98934983980220416
  | 15, 34 => 282589778422005760
  | 15, 35 => 207011032755863552
  | 15, 36 => 277723992792498176
  | 15, 37 => 213591953445486592
  | 15, 39 => 139364198332235776
  | 15, 43 => 231002994949226496
  | 15, 44 => 175147804258205696
  | 15, 46 => 255438541364920320
  | 15, 48 => 264023528154595328
  | 15, 50 => 36028797018963968
  | 15, 52 => 252201579132747776
  | 15, 54 => 216172782113783808
  | 15, 55 => 72057594037927936
  | _, _ => 0

def label : Nat → Nat
  | 19 => 0
  | 20 => 0
  | 31 => 0
  | 21 => 1
  | 23 => 1
  | 25 => 1
  | 24 => 2
  | 29 => 2
  | 33 => 2
  | 34 => 2
  | 27 => 3
  | 30 => 3
  | 39 => 3
  | 28 => 4
  | 36 => 4
  | 52 => 4
  | 54 => 4
  | 35 => 5
  | 57 => 5
  | 37 => 6
  | 41 => 6
  | 38 => 7
  | 46 => 7
  | 50 => 7
  | 45 => 8
  | 48 => 8
  | 56 => 8
  | _ => 9

def incoming : Nat := advance projectedRow 17 [2,0] (2^58-2^3)

theorem exact_live : liveOffsets incoming = [19, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 41, 45, 46, 48, 50, 52, 54, 56, 57] := by decide +kernel

theorem compact_pass :
    pass projectedRow 57 (fun _ : Unit => .color 2 17 9 label)
      1 () 10 [17,2,0] incoming = true := by decide +kernel

private theorem initial_congr {row row' : Rows} (v : Nat)
    (entry : row 2 17 = row' 2 17) :
    advance row 17 [2,0] v = advance row' 17 [2,0] v := by
  simp only [advance,refineTail,restrict]
  change (v ^^^ (v &&& (2^(17+1)-1))) &&& (row 2 17 <<< 0) =
    (v ^^^ (v &&& (2^(17+1)-1))) &&& (row' 2 17 <<< 0)
  rw [entry]

private theorem incoming_above : ∀ i ∈ [17,2,0], ∀ a,
    incoming.testBit a = true → i<a := by
  intro i hi a ha
  have h := mem_liveOffsets.mpr ha
  rw [exact_live] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi h
  omega

/-- Transfer the certificate to any original table that agrees on the
initial state and the projected rows used by the certificate. -/
theorem original_node_of_entries (row : Rows)
    (entry : row 2 17 = projectedRow 2 17)
    (pairs : ∀ a ∈ liveOffsets incoming, row 15 (a-2) = projectedRow 15 (a-2)) :
    walk row 57 10 [17,2,0] (advance row 17 [2,0] (2^58-2^3)) = true := by
  have hv : advance row 17 [2,0] (2^58-2^3) = incoming := initial_congr _ entry
  have hc : pass row 57 (fun _ : Unit => .color 2 17 9 label)
        1 () 10 [17,2,0] incoming = true := by
    change colorPass row 10 [17,2,0] incoming 2 17 9 label = true
    rw [colorPass_congr (row' := projectedRow) pairs]
    exact compact_pass
  rw [hv]
  exact walk_of_pass hc (by decide) incoming_above

/-- The checked certificate proves the reference Boolean for this
projected archived node, without computing its reference subtree. -/
theorem reference_pass : walk projectedRow 57 10 [17,2,0] incoming = true := by
  apply walk_of_pass compact_pass (by decide)
  intro i hi a ha
  have h := mem_liveOffsets.mpr ha
  rw [exact_live] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi h
  omega

end StrongRudin.Search.Compact.RecordFixture

#print axioms StrongRudin.Search.Compact.RecordFixture.reference_pass

#print axioms StrongRudin.Search.Compact.RecordFixture.original_node_of_entries

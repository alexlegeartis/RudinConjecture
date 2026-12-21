import StrongRudin.ShapeLift
import WindowTests

namespace StrongRudin.Search

/-- The actual normalizing key is invariant under reflection. The
integer midpoint tie is handled explicitly before comparing keys. -/
theorem key_reflect {b c d : Nat} (hb : 0<b) (hc : b<c) (hd : c<d) :
    key (d-c) (d-b) d = key b c d := by
  have bd : b≤d := by omega
  have cd : c≤d := by omega
  have g : Nat.gcd (d-c) (Nat.gcd (d-b) d)=Nat.gcd b (Nat.gcd c d) := by
    rw [Nat.gcd_self_sub_left bd,
      Nat.gcd_sub_left_left_of_dvd _ cd (Nat.gcd_dvd_right b d),Nat.gcd_left_comm]
  unfold key
  dsimp only
  rw [g]
  by_cases eq : b+c=d
  · rw [if_pos (by omega : (d-c)+(d-b)≤d),if_pos (by omega : b+c≤d),show d-c=b by omega,show d-b=c by omega]
  · by_cases lt : b+c≤d
    · rw [if_pos lt, if_neg (by omega : ¬ (d-c)+(d-b)≤d),
        show d-(d-b)=b by omega,show d-(d-c)=c by omega]
    · rw [if_neg lt,if_pos (by omega : (d-c)+(d-b)≤d)]

theorem reflects_key_relation (keep : Shape → Bool) :
    WindowTests.Reflects (fun b c d => keep (key b c d) = true) := by
  intro b c d hb hc hd h
  simpa only [key_reflect hb hc hd] using h

theorem reflects_key_rows (keep : Shape → Bool) (last : Nat) :
    WindowTests.Reflects (fun b c d => (rowsFromKeys keep last b c).testBit d = true) := by
  intro b c d hb hc hd h
  simpa only [rowsFromKeys,shapeBits_testBit,key_reflect hb hc hd] using h

end StrongRudin.Search

#print axioms StrongRudin.Search.key_reflect
#print axioms StrongRudin.Search.reflects_key_relation
#print axioms StrongRudin.Search.reflects_key_rows

namespace StrongRudin.Search

/-- The two-slope interface needs no separate symmetry premise for
rows made from the project's actual primitive keys. -/
theorem exclude_from_key_rows (keep : Shape → Bool) (last : Nat)
    {n : Nat → Nat} {K : Nat} (lo : 22≤K) (hi : K≤248)
    (inc : ∀ i j, i<j → j<K → n i<n j)
    (span : n (K-1) ≤ WindowTests.recordIndex K + n 0) (zero : n 0=0)
    (law : WindowTests.Physical
      (fun b c d => (rowsFromKeys keep last b c).testBit d = true) n K)
    (verify : WindowTests.Verifier
      (fun b c d => (rowsFromKeys keep last b c).testBit d = true)) : False :=
  WindowTests.exclude_from_table lo hi inc span zero
    (reflects_key_rows keep last) law verify

end StrongRudin.Search

#print axioms StrongRudin.Search.exclude_from_key_rows

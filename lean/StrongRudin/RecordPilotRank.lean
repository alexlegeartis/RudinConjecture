import Lean

namespace StrongRudin.Quartet.PilotRank

def slot (s : Nat) : Nat :=
  if s=7 then 1 else if s=13 then 2 else if s=17 then 3 else 4

def rank (r : Nat) : Nat := 4*(r/30)+slot (r%30)

theorem residue {r n : Nat} (hr : r^2 = 120*n+49) :
    r%30=7 ∨ r%30=13 ∨ r%30=17 ∨ r%30=23 := by
  have hmod : (r%30)*(r%30)%30=19 := by
    rw [← Nat.mul_mod,← Nat.pow_two,hr]
    omega
  have check : ∀ s : Fin 30, s.val*s.val%30=19 →
      s.val=7 ∨ s.val=13 ∨ s.val=17 ∨ s.val=23 := by decide +kernel
  exact check ⟨r%30,Nat.mod_lt _ (by decide)⟩ hmod

theorem rank_bound {r n : Nat} (hr : r^2 = 120*n+49) :
    0 < rank r ∧ 15*rank r ≤ 2*r+14 := by
  have er := Nat.mod_add_div r 30
  have hres := residue hr
  clear hr
  rcases hres with h|h|h|h <;> simp only [rank,h] <;>
    simp [slot] <;> omega

private theorem slot_bounds (s : Nat) : 1≤slot s ∧ slot s≤4 := by
  unfold slot
  first | split <;> (try split) <;> (try split) <;> omega

private theorem slot_strict {s t : Nat} (hs : s=7 ∨ s=13 ∨ s=17 ∨ s=23)
    (ht : t=7 ∨ t=13 ∨ t=17 ∨ t=23) (lt : s<t) :
    slot s < slot t := by
  rcases hs with rfl|rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl <;> first | omega | decide

theorem rank_strict {r t a b : Nat}
    (hr : r^2=120*a+49) (ht : t^2=120*b+49) (lt : r<t) :
    rank r < rank t := by
  have er := Nat.mod_add_div r 30
  have et := Nat.mod_add_div t 30
  have qr : r/30 ≤ t/30 := Nat.div_le_div_right (Nat.le_of_lt lt)
  unfold rank
  by_cases h : r/30=t/30
  · have sr : r%30<t%30 := by omega
    exact Nat.add_lt_add_of_le_of_lt (by omega) (slot_strict (residue hr) (residue ht) sr)
  · have rr := slot_bounds (r%30)
    have rt := slot_bounds (t%30)
    omega

theorem quadratic_gap {k r d : Nat} (hk : 13≤k)
    (q : 15*k≤2*r+14) (root : r^2=120*d+49) :
    3*k*k-2*k < 8*d := by
  let K : Int := k
  let R : Int := r
  let D : Int := d
  have b : 15*K-14≤2*R := by dsimp [K,R]; omega
  have nn : 0≤15*K-14 := by dsimp [K]; omega
  have z := Int.mul_le_mul_of_nonneg_right b nn
  have zz := Int.mul_le_mul_of_nonneg_left b (show 0≤2*R by dsimp [R]; omega)
  have zzz := Int.le_trans z zz
  have ex : (15*K-14)*(15*K-14) = 225*(K*K)-420*K+196 := by grind
  have ey : (2*R)*(2*R) = 4*(R*R) := by grind
  rw [ex,ey] at zzz
  have rr : R*R=120*D+49 := by
    dsimp [R,D]
    rw [Nat.pow_two] at root
    have e := congrArg (fun n : Nat => (n:Int)) root
    simp only [Int.natCast_add,Int.natCast_mul] at e
    exact e
  rw [rr] at zzz
  have p := Int.mul_nonneg (show 0≤K by dsimp [K]; omega) (show 0≤K-13 by dsimp [K]; omega)
  rw [Int.mul_sub,show K*13=13*K from Int.mul_comm _ _] at p
  have ha : 3*(K*K)-2*K<8*D := by dsimp [K,R,D] at *; omega
  have hn : 2*k≤3*k*k := by
    have zz := Nat.mul_le_mul_right k (show 2 ≤ 3*k by omega)
    simpa only [Nat.mul_assoc] using zz
  have cast : ((3*k*k-2*k : Nat):Int) < ((8*d : Nat):Int) := by
    rw [Int.ofNat_sub hn]
    simp only [Int.natCast_mul]
    dsimp [K,D] at ha
    rw [← Int.mul_assoc] at ha
    exact ha
  exact Int.ofNat_lt.mp cast

/-- Every increasing list of k square-hit offsets from the (120,49)
anchor with k≥13 violates the quadratic span bound used by the
shortest-window proof. No table of square hits is trusted. -/
theorem offsets_too_far {k : Nat} (hk : 13 ≤ k) (x r : Nat → Nat)
    (inc : ∀ i, i+1<k → x i < x (i+1))
    (root : ∀ i, i<k → (r i)^2=120*(x i)+49) :
    3*k*k-2*k < 8*x (k-1) := by
  have low : ∀ i, i<k → i+1≤rank (r i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact (rank_bound (root 0 hi)).1
    | succ i ih =>
      intro hi
      have h₁ := root i (by omega)
      have h₂ := root (i+1) hi
      have xl := inc i hi
      have rl : r i < r (i+1) := by
        by_cases hbad : r i < r (i+1)
        · exact hbad
        · exfalso
          have hle : r (i+1)≤r i := by omega
          have hp := Nat.pow_le_pow_left hle 2
          rw [h₂,h₁] at hp
          omega
      have step := rank_strict h₁ h₂ rl
      have prev := ih (by omega)
      omega
  have hidx : k-1<k := by omega
  have hlast := root (k-1) hidx
  have hb := (rank_bound hlast).2
  have hl := low (k-1) hidx
  apply quadratic_gap hk _ hlast
  omega

end StrongRudin.Quartet.PilotRank
#print axioms StrongRudin.Quartet.PilotRank.rank_strict
#print axioms StrongRudin.Quartet.PilotRank.quadratic_gap

#print axioms StrongRudin.Quartet.PilotRank.offsets_too_far

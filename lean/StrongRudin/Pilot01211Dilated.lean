set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.Dilated
def idx (j : Nat) : Nat := (3*j+(if j%2=0 then 1 else 2))^2/24

-- Here s is the common numerator/denominator multiplier before primitive reduction.
theorem classify {q g s h : Nat} (gmax : g≤4) (hs : 0<s) (hh : 0<h)
    (gs : g=s*h) (qh : q*h=120) (h8 : q%8=0)
    (prim : Nat.gcd (49*s) q=1) :
    (g=1 ∧ q=120 ∧ s=1) ∨ (g=3 ∧ q=40 ∧ s=1) := by
  have hle : h≤g := by rw [gs]; exact Nat.le_mul_of_pos_left _ hs
  have sle : s≤g := by rw [gs]; exact Nat.le_mul_of_pos_right _ hh
  have qle : q≤120 := by rw [← qh]; exact Nat.le_mul_of_pos_right _ hh
  have H : ∀ g s h : Fin 5, ∀ q : Fin 121,
      0<s.val → 0<h.val → g.val=s.val*h.val → q.val*h.val=120 → q.val%8=0 →
      Nat.gcd (49*s.val) q.val=1 →
      (g.val=1 ∧ q.val=120 ∧ s.val=1) ∨ (g.val=3 ∧ q.val=40 ∧ s.val=1) := by decide +kernel
  exact H ⟨g,by omega⟩ ⟨s,by omega⟩ ⟨h,by omega⟩ ⟨q,by omega⟩ hs hh gs qh h8 prim

def sq (v : Int) : Bool := decide (0 ≤ v ∧ v.toNat = v.toNat.sqrt * v.toNat.sqrt)
def tally (q d : Int) (j x : Nat) : Nat :=
  ((List.range (idx j+1)).filter (fun k => sq (d+q*(Int.ofNat k-Int.ofNat x)))).length

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem g3_counts : ∀ j : Fin 8, ∀ x : Fin 52,
    x.val+33 ≤ idx (j.val+4) → tally 40 49 (j.val+4) x.val ≤ j.val+4 := by
  decide +kernel
#print axioms classify
#print axioms g3_counts
theorem classify_ratio {q b g : Nat}
    (hq : 0<q) (hg : 0<g) (gmax : g≤4)
    (h8 : q%8=0) (prim : Nat.Coprime b q) (rel : 120*b=49*(q*g)) :
    (g=1 ∧ q=120 ∧ b=49) ∨ (g=3 ∧ q=40 ∧ b=49) := by
  let s := (q*g)/120
  have eq : q*g=120*s := by dsimp [s]; omega
  have eb : b=49*s := by omega
  have hs : 0<s := by have hp := Nat.mul_pos hq hg; omega
  have d : s ∣ q*g := ⟨120, by rw [eq, Nat.mul_comm 120 s]⟩
  have db : s ∣ b := ⟨49, by rw [eb, Nat.mul_comm 49 s]⟩
  obtain ⟨h,hg'⟩ := (Nat.Coprime.coprime_dvd_left db prim).dvd_of_dvd_mul_left d
  have hh : 0<h := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hg'
    omega
  have eh : q*h=120 := by
    apply Nat.mul_left_cancel hs
    calc
      s*(q*h) = q*(s*h) := by rw [Nat.mul_left_comm]
      _ = q*g := by rw [← hg']
      _ = s*120 := by rw [eq,Nat.mul_comm]
  have pp : Nat.gcd (49*s) q = 1 := by rw [← eb]; exact prim
  rcases classify gmax hs hh hg' eh h8 pp with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · exact Or.inl ⟨h₁,h₂,by simp [eb,h₃]⟩
  · exact Or.inr ⟨h₁,h₂,by simp [eb,h₃]⟩

theorem negative_ratio_impossible {q g b : Nat}
    (hq : 0<q) (hg : 0<g) (rel : 120*(b:Int) = -(49*((q*g:Nat):Int))) : False := by
  have hp : (0:Int)<((q*g:Nat):Int) := by exact_mod_cast (Nat.mul_pos hq hg)
  omega

#print axioms classify_ratio
#print axioms negative_ratio_impossible
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem g1_counts : ∀ j : Fin 8, ∀ x : Fin 52,
    x.val+11 ≤ idx (j.val+4) → tally 120 49 (j.val+4) x.val ≤ j.val+4 := by
  decide +kernel

theorem no_dilated_m3_record {q b g x : Nat} (j : Fin 8)
    (hq : 0<q) (hg : 0<g) (h8 : q%8=0)
    (prim : Nat.Coprime b q) (rel : 120*b=49*(q*g))
    (span : x+11*g≤idx (j.val+4)) :
    tally (Int.ofNat q) (Int.ofNat b) (j.val+4) x ≤ j.val+4 := by
  have H : ∀ z : Fin 8, idx (z.val+4) ≤ 51 := by decide +kernel
  have max := H j
  have gx : g≤4 := by omega
  let X : Fin 52 := ⟨x,by omega⟩
  rcases classify_ratio hq hg gx h8 prim rel with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact g1_counts j X (by omega)
  · exact g3_counts j X (by omega)

/-- A real dilated quartet surviving the slope, but not the record count. -/
theorem dilation_three_fixture :
    Nat.Coprime 49 40 ∧ 120*49=49*(40*3) ∧
    49+40*0=7^2 ∧ 49+40*3=13^2 ∧ 49+40*6=17^2 ∧ 49+40*33=37^2 := by
  decide +kernel

/-- Dropping original primitive status genuinely invalidates q*g=120. -/
theorem nonprimitive_fixture :
    120*196=49*(120*4) ∧ 120*4≠120 ∧
    196+120*0=14^2 ∧ 196+120*4=26^2 ∧
    196+120*8=34^2 ∧ 196+120*44=74^2 := by
  decide +kernel
#print axioms no_dilated_m3_record
#print axioms nonprimitive_fixture
end StrongRudin.Quartet.Pilot01211.Dilated

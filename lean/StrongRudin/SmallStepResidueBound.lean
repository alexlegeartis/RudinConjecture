import StrongRudin.SmallStepPeriods

namespace StrongRudin.SmallStepPeriods

def baseJ (c r : Nat) : Nat := (8-r+c-1)/c

def gapPolynomial (q c r x y : Int) (j : Int) : Int :=
  8*((y+q*j)^2-x^2)-q*(3*(1+r+c*j)^2-2*(1+r+c*j))

private theorem convex_eq (q c r x y j j0 : Int) :
    gapPolynomial q c r x y j-gapPolynomial q c r x y j0 =
      (j-j0)*(gapPolynomial q c r x y (j0+1)-gapPolynomial q c r x y j0 +
        q*(8*q-3*c^2)*(j-j0-1)) := by
  simp only [gapPolynomial]
  grind

theorem positive_gap {q c r x y j j0 : Int} (hq : 0≤q)
    (curvature : 3*c^2≤8*q) (lo : j0≤j)
    (initial : 0<gapPolynomial q c r x y j0)
    (step : gapPolynomial q c r x y j0≤gapPolynomial q c r x y (j0+1)) :
    0<gapPolynomial q c r x y j := by
  by_cases eq : j=j0
  · simpa only [eq] using initial
  · have mn : 0≤q*(8*q-3*c^2) := Int.mul_nonneg hq (by omega)
    have qn := Int.mul_nonneg mn (show 0≤j-j0-1 by omega)
    have pn := Int.mul_nonneg (show 0≤j-j0 by omega)
      (show 0≤gapPolynomial q c r x y (j0+1)-gapPolynomial q c r x y j0 +
        q*(8*q-3*c^2)*(j-j0-1) by omega)
    rw [← convex_eq] at pn
    omega

abbrev CheckQ (q : Nat) : Prop :=
  ∀ b : Fin q, Nat.Coprime b.val q →
    let l := residues q b.val
    let c := l.length
    3*c^2≤8*q ∧
    ∀ i r : Fin c,
      let x := enumerate q l i.val
      let y := enumerate q l (i.val+r.val)
      let j0 := baseJ c r.val
      0<gapPolynomial q c r.val x y j0 ∧
      gapPolynomial q c r.val x y j0 ≤ gapPolynomial q c r.val x y (j0+1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem checked_small_phases (h : Fin 19) (ne : h.val≠2) : CheckQ (8*(h.val+1)) := by
  have checks : ∀ v : Fin 19, v.val≠2 → CheckQ (8*(v.val+1)) := by
    decide +kernel
  exact checks h ne

theorem baseJ_le {c r j : Nat} (hc : 0<c) (hk : 8≤r+c*j) :
    baseJ c r≤j := by
  unfold baseJ
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hc).2
  rw [Nat.succ_eq_add_one,Nat.mul_comm,Nat.mul_add,Nat.mul_one]
  omega

end StrongRudin.SmallStepPeriods

#print axioms StrongRudin.SmallStepPeriods.checked_small_phases
#print axioms StrongRudin.SmallStepPeriods.positive_gap

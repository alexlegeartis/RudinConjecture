import Std

/-! Bounded elementary column arithmetic for the three-root method.
Only positive column weights, pairwise coprimality, and their product
are used. No integer factorization is computed by these proofs. -/
namespace StrongRudin.SmallStepColumns

def L : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (L n) (max 1 n)

theorem L_pos (n : Nat) : 0<L n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos ih (by omega)

theorem dvd_L {a b : Nat} (ha : 0<a) (hb : a<b) : a ∣ L b := by
  induction b with
  | zero => omega
  | succ b ih =>
    change a ∣ Nat.lcm (L b) (max 1 b)
    by_cases eq : a=b
    · subst a
      rw [Nat.max_eq_right (by omega)]
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem coprime_prod {a : Nat} {t : List Nat}
    (h : ∀ u ∈ t, Nat.Coprime a u) : Nat.Coprime a t.prod := by
  induction t with
  | nil => simp
  | cons u t ih =>
    exact (h u (List.mem_cons_self ..)).mul_right
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem prod_dvd {t : List Nat} {l : Nat}
    (pw : List.Pairwise Nat.Coprime t) (h : ∀ u∈t, u∣l) : t.prod∣l := by
  induction t with
  | nil => simp
  | cons u t ih =>
    have c := List.pairwise_cons.mp pw
    have co := coprime_prod c.1
    exact co.mul_dvd_of_dvd_of_dvd (h u (List.mem_cons_self ..))
      (ih c.2 fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem column_tail_quotient (D b : Nat) (t : List Nat)
    (pw : List.Pairwise Nat.Coprime t)
    (tail : ∀ x∈t, 0<x ∧ x<b ∧ Nat.Coprime D x) :
    t.prod ≤ L b / Nat.gcd (L b) D := by
  let G := Nat.gcd (L b) D
  have dl := prod_dvd pw (fun u hu => dvd_L (tail u hu).1 (tail u hu).2.1)
  have co := (coprime_prod (fun u hu => (tail u hu).2.2)).symm
  have dg : G ∣ L b := Nat.gcd_dvd_left .. 
  have cp := Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right (L b) D) co
  have dm := cp.mul_dvd_of_dvd_of_dvd dl dg
  apply (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ (L_pos b))).mpr
  exact Nat.le_of_dvd (L_pos b) dm

set_option maxRecDepth 100000 in
/-- At the two small window caps, the numerical inequalities force
the lower tail to be empty (its product is 1) and force Q=6 or 10.
The bounded premises are obtained independently from the root span. -/
theorem two_small_core (width coeff : Nat)
    (mode : (width=51 ∧ coeff=1231) ∨ (width=96 ∧ coeff=977))
    {a b Q : Nat} (hb : 2≤b) (hba : b<a) (ab : Nat.Coprime a b)
    (Dpow : (a*b)^4 < coeff*Q) (Qu : Q≤2*width^3)
    (Ql : a*b≤Q) (QT : Q≤(a*b)*(L b / Nat.gcd (L b) (a*b))) :
    (a=3 ∧ b=2 ∧ Q=6) ∨ (width=51 ∧ a=5 ∧ b=2 ∧ Q=10) := by
  have w : coeff*Q ≤ 1728835584 := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change Q≤265302 at Qu
      omega
    · change Q≤1769472 at Qu
      omega
  have D : a*b < 204 := by
    by_cases ok : a*b<204
    · exact ok
    · have low := Nat.pow_le_pow_left (show 204≤a*b by omega) 4
      change 1731891456≤(a*b)^4 at low
      omega
  have aSmall : a < 102 := by
    have h := Nat.mul_le_mul_left a hb
    omega
  have bSmall : b < 15 := by
    by_cases H : b<15
    · exact H
    · have q := Nat.mul_le_mul (show 15≤a by omega) (show 15≤b by omega)
      omega
  let cap := min (2*width^3) (a*b*(L b / Nat.gcd (L b) (a*b)))
  have cb : Q≤cap := Nat.le_min.mpr ⟨Qu,QT⟩
  have bound := Nat.lt_of_lt_of_le Dpow (Nat.mul_le_mul_left coeff cb)
  have finite : ∀ a : Fin 102, ∀ b : Fin 15, ∀ j : Fin 2,
      let width := if j.val=0 then 51 else 96
      let coeff := if j.val=0 then 1231 else 977
      let cap := min (2*width^3) (a.val*b.val*(L b.val / Nat.gcd (L b.val) (a.val*b.val)))
      2≤b.val → b.val<a.val → Nat.Coprime a.val b.val → (a.val*b.val)^4<coeff*cap →
       (a.val=3 ∧ b.val=2 ∧ cap=6) ∨ (width=51 ∧ a.val=5 ∧ b.val=2 ∧ cap=10) := by
    decide +kernel
  have fin := fun j : Fin 2 =>
    finite ⟨a,aSmall⟩ ⟨b,bSmall⟩ j hb hba ab
  have eq : (a=3 ∧ b=2 ∧ cap=6) ∨ (width=51 ∧ a=5 ∧ b=2 ∧ cap=10) := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fin ⟨0,by decide⟩ bound
    · exact fin ⟨1,by decide⟩ bound
  rcases eq with ⟨rfl,rfl,hh⟩|⟨ww,rfl,rfl,hh⟩
  · exact Or.inl ⟨rfl,rfl,by omega⟩
  · exact Or.inr ⟨ww,rfl,rfl,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2500000 in
/-- The numerical third-column regime relevant to a 2020-wide
window: after the cap inequality, the only case with at least
three columns is (5,3,2) and Q=30. -/
theorem three_large_core {a b c Q : Nat} (hc : 2≤c) (hcb : c<b) (hba : b<a)
    (ab : Nat.Coprime a b) (ac : Nat.Coprime a c) (bc : Nat.Coprime b c)
    (Dpow : (a*b*c)^4 < 60000*Q) (Qu : Q≤16484816000)
    (Ql : a*b*c≤Q) (QT : Q≤(a*b*c)*(L c / Nat.gcd (L c) (a*b*c))) :
    a=5 ∧ b=3 ∧ c=2 ∧ Q=30 := by
  have D : a*b*c≤5608 := by
    by_cases ok : a*b*c≤5608
    · exact ok
    · have low := Nat.pow_le_pow_left (show 5609≤a*b*c by omega) 4
      change 989787033296161≤(a*b*c)^4 at low
      omega
  have cSmall : c<18 := by
    by_cases ok : c<18
    · exact ok
    · have base := Nat.mul_le_mul (show 18≤a by omega) (show 18≤b by omega)
      have total := Nat.mul_le_mul base (show 18≤c by omega)
      omega
  have bSmall : b<53 := by
    by_cases ok : b<53
    · exact ok
    · have base := Nat.mul_le_mul (show 53≤a by omega) (show 53≤b by omega)
      have total := Nat.mul_le_mul base hc
      omega
  have aCap : a≤5608/(b*c) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).2
    rwa [← Nat.mul_assoc]
  let cap := min 16484816000 (a*b*c*(L c / Nat.gcd (L c) (a*b*c)))
  have cp := Nat.le_min.mpr ⟨Qu,QT⟩
  have lt : (a*b*c)^4<60000*cap := Nat.lt_of_lt_of_le Dpow (Nat.mul_le_mul_left _ cp)
  have finite : ∀ x : Fin 18, ∀ y : Fin 53, if 2≤x.val ∧ x.val<y.val then
      ∀ z : Fin (5608/(y.val*x.val)+1),
        let d := z.val*y.val*x.val
        let up := min 16484816000 (d*(L x.val / Nat.gcd (L x.val) d))
        y.val<z.val → Nat.Coprime z.val y.val → Nat.Coprime z.val x.val →
        Nat.Coprime y.val x.val → d^4 < 60000*up →
          z.val=5 ∧ y.val=3 ∧ x.val=2 ∧ up=30
      else True := by decide +kernel
  have e := finite ⟨c,cSmall⟩ ⟨b,bSmall⟩
  simp only [Fin.val_mk,if_pos (show 2≤c ∧ c<b from ⟨hc,hcb⟩)] at e
  obtain ⟨e1,e2,e3,e4⟩ := e ⟨a,by omega⟩ hba ab ac bc lt
  refine ⟨e1,e2,e3,?_⟩
  change cap=30 at e4
  change a=5 at e1
  subst a b c
  omega

end StrongRudin.SmallStepColumns

#print axioms StrongRudin.SmallStepColumns.column_tail_quotient
#print axioms StrongRudin.SmallStepColumns.two_small_core

#print axioms StrongRudin.SmallStepColumns.three_large_core

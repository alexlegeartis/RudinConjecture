import StrongRudin.SmallStepColumns
import StrongRudin.SmallStepExclusion

namespace StrongRudin.SmallStepColumns

private theorem positive_prod (w : List Nat) (h : ∀ x∈w,2≤x) : 0<w.prod := by
  induction w with
  | nil => decide
  | cons a t ih =>
    have ha := h a (by simp)
    simpa only [List.prod_cons] using Nat.mul_pos
      (show 0<a by omega)
      (ih (fun v hv=>h v (List.mem_cons_of_mem _ hv)))

theorem two_column_caps
    {width coeff Q : Nat} (mode : (width=51 ∧ coeff=1231) ∨ (width=96 ∧ coeff=977))
    (w : List Nat) (h : ∀ x∈w,2≤x) (pw : List.Pairwise Nat.Coprime w)
    (ord : List.Pairwise (fun a b : Nat => b<a) w)
    (whole : w.prod=Q) (ratio : (w.take 2).prod^4<coeff*Q)
    (cap : Q≤2*width^3) : Q≤10 := by
  cases w with
  | nil => simp at whole; omega
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.prod_cons,List.prod_nil,Nat.mul_one] at whole
      have rz : a^4<coeff*a := by simpa [←whole] using ratio
      have z : a^3<coeff := Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.pow_succ] using rz)
      by_cases yes : Q≤10
      · exact yes
      · have h := Nat.pow_le_pow_left (show 11≤a by omega) 3
        change 1331≤a^3 at h
        rcases mode with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
    | cons b t =>
      have hb := h b (by simp)
      have hba := List.rel_of_pairwise_cons ord (by simp : b∈b::t)
      have head := List.pairwise_cons.mp pw
      have second := List.pairwise_cons.mp head.2
      have M := column_tail_quotient (a*b) b t second.2 (fun u hu =>
        ⟨by have := h u (by simp [hu]); omega,
          List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 hu,
          (head.1 u (by simp [hu])).mul_left (second.1 u hu)⟩)
      have EQ : Q=(a*b)*t.prod := by simpa [Nat.mul_assoc] using whole.symm
      have lo : a*b≤Q := by
        rw [EQ]
        exact Nat.le_mul_of_pos_right _ (positive_prod t fun u hu=>h u (by simp [hu]))
      have up : Q≤a*b*(L b / Nat.gcd (L b) (a*b)) := by
        rw [EQ]; exact Nat.mul_le_mul_left _ M
      have r : (a*b)^4<coeff*Q := by simpa using ratio
      rcases two_small_core width coeff mode hb hba (head.1 b (by simp)) r cap lo up with H|H <;> omega

private theorem at_most_two (w : List Nat) (hw : w.length ≤ 2) :
    (w.take 3).prod=w.prod := by
  rw [List.take_of_length_le (by omega)]

theorem three_column_cap
    {Q : Nat} (w : List Nat) (h : ∀ x∈w,2≤x) (pw : List.Pairwise Nat.Coprime w)
    (ord : List.Pairwise (fun a b : Nat => b<a) w)
    (whole : w.prod=Q) (ratio : (w.take 3).prod^4<60000*Q)
    (cap : Q≤16484816000) : Q≤39 := by
  by_cases small : w.length≤2
  · rw [at_most_two w small,whole] at ratio
    have bound : Q^3<60000 := Nat.lt_of_mul_lt_mul_right (by simpa only [Nat.pow_succ] using ratio)
    by_cases yes : Q≤39
    · exact yes
    · have h := Nat.pow_le_pow_left (show 40≤Q by omega) 3
      change 64000≤Q^3 at h
      omega
  · cases w with
    | nil => simp at small
    | cons a t =>
      cases t with
      | nil => simp at small
      | cons b t =>
        cases t with
        | nil => simp at small
        | cons c t =>
          have head := List.pairwise_cons.mp pw
          have second := List.pairwise_cons.mp head.2
          have third := List.pairwise_cons.mp second.2
          have hc := h c (by simp)
          have hba := List.rel_of_pairwise_cons ord (by simp : b∈b::c::t)
          have hcb := List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 (by simp : c∈c::t)
          have M := column_tail_quotient (a*b*c) c t third.2 (fun u hu =>
            ⟨by have := h u (by simp [hu]); omega,
              List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2 hu,
              ((head.1 u (by simp [hu])).mul_left (second.1 u (by simp [hu]))).mul_left
                (third.1 u hu)⟩)
          have EQ : Q=(a*b*c)*t.prod := by simpa [Nat.mul_assoc] using whole.symm
          have lo : a*b*c≤Q := by
            rw [EQ]
            exact Nat.le_mul_of_pos_right _ (positive_prod t fun u hu=>h u (by simp [hu]))
          have up : Q≤a*b*c*(L c / Nat.gcd (L c) (a*b*c)) := by
            rw [EQ]; exact Nat.mul_le_mul_left _ M
          have rr : (a*b*c)^4<60000*Q := by simpa [Nat.mul_assoc] using ratio
          have F := three_large_core hc hcb hba (head.1 b (by simp))
            (head.1 c (by simp)) (second.1 c (by simp)) rr cap lo up
          omega

end StrongRudin.SmallStepColumns

#print axioms StrongRudin.SmallStepColumns.two_column_caps
#print axioms StrongRudin.SmallStepColumns.three_column_cap

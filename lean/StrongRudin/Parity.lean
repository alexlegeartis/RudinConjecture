import StrongRudin.Positions

/-! Residue classes in a minimal violation. The counting bounds use integer
rounding only, including when the final index is a benchmark hit. -/
namespace StrongRudin
open RudinABC

private theorem square_residues {z : ℤ} (hz : IsSquare z) :
    z % 4 = 0 ∨ z % 8 = 1 := by
  obtain ⟨x,rfl⟩ := hz
  have tab : ∀ i : Fin 8, ((i.val:ℤ)*i.val)%8 = 0 ∨
      ((i.val:ℤ)*i.val)%8 = 4 ∨ ((i.val:ℤ)*i.val)%8 = 1 := by decide
  have h := tab ⟨(x%8).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)),
    ← Int.mul_emod] at h
  omega

private theorem one_class (d : ℕ) (hd : d = 4 ∨ d = 8)
    {q : ℤ} (ho : q % 2 ≠ 0) (a b : ℤ) :
    ∃ r : ℕ, ∀ i : ℕ, (q*i+a) % (d:ℤ) = b → i % d = r := by
  have hm : q*q % (d:ℤ) = 1 := by
    have h := square_residues (z:=q*q) ⟨q,rfl⟩
    have hh : q*q % 2 = 1 := by
      rw [Int.mul_emod, show q%2=1 by omega]
      decide
    rcases hd with rfl|rfl <;> norm_num <;> omega
  refine ⟨(q*(b-a) % (d:ℤ)).toNat, ?_⟩
  intro i hi
  have he : q*(b-a) % (d:ℤ) = (i:ℤ) % (d:ℤ) := by
    rw [Int.mul_emod, ← hi, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
        add_sub_cancel_right, ← Int.mul_emod, ← mul_assoc, Int.mul_emod, hm, one_mul,
        Int.emod_emod]
  rw [he, ← Int.natCast_emod, Int.toNat_natCast]

private noncomputable def inClass (N : ℕ) (q a : ℤ) (d r : ℕ) :=
  (squareIndices N q a).filter fun i => i % d = r

private theorem class_bound {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (d r : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 8) :
    (inClass N q a d r).card ≤ bench ((N-1)/d+1) := by
  have hn := h.long
  have hd' : 0 < d := by omega
  let M := (N-1)/d+1
  have hm : 6 ≤ M ∧ M < N := by
    dsimp [M]
    rcases hd with rfl|rfl|rfl <;> omega
  have hq : q*(d:ℤ) ≠ 0 := mul_ne_zero h.positive.ne' (by omega)
  refine le_trans ?_ (h.prior M hm.1 hm.2 (q*d) (a+q*r) hq)
  have data (i) (hi : i ∈ inClass N q a d r) :
      i/d < M ∧ IsSquare (q*(i:ℤ)+a) ∧ (i:ℤ) = r + (d:ℤ)*(i/d:ℕ) := by
    obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi',hs⟩ := (mem_squareIndices ..).mp hx
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ N-1)),hs,?_⟩
    have he := Nat.mod_add_div i d
    rw [hr] at he
    exact_mod_cast he.symm
  refine Finset.card_le_card_of_injOn (fun i => i/d) ?_ ?_
  · intro i hi
    obtain ⟨hm',hs,he⟩ := data i hi
    apply (mem_squareIndices ..).mpr
    refine ⟨hm',?_⟩
    rw [show q*d*((i/d:ℕ):ℤ)+(a+q*r) = q*(i:ℤ)+a by linear_combination -q * he]
    exact hs
  · intro i hi j hj (he : i/d=j/d)
    have e := (data i hi).2.2
    rw [he, ← (data j hj).2.2] at e
    exact_mod_cast e

theorem Short.even {N K : ℕ} {q a : ℤ} (h : Short N K q a) : q % 2 = 0 := by
  by_contra ho
  obtain ⟨r,hr⟩ := one_class 4 (.inl rfl) ho a 0
  obtain ⟨s,hs⟩ := one_class 8 (.inr rfl) ho a 1
  have sub : squareIndices N q a ⊆ inClass N q a 4 r ∪ inClass N q a 8 s := by
    intro i hi
    rcases square_residues ((mem_squareIndices ..).mp hi).2 with ht|ht
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hr i ht⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hs i ht⟩)
  have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (class_bound h 4 r (by decide)) (class_bound h 8 s (by decide))))
  have hk := h.many
  have hc : (squareIndices N q a).card = K := h.count
  have u := span_bound h.excess
  have u' := root_identity (K-1)
  have hroot : root (K-1) ≤ 3*K-1 := by unfold root; split <;> omega
  have top := Nat.pow_le_pow_left hroot 2
  let j := (2*K+3)/4
  let l := (3*K+6)/8
  have bj : K*3+2 ≤ 2*root j := by dsimp [root,j]; split <;> omega
  have bl : 9*K+5 ≤ 8*root l := by dsimp [root,l]; split <;> omega
  have dj : idx (K-1) < 4*idx j := by
    have aux : (3*K-1)^2 + 3 < (K*3+2)^2 := by
      have ht : 3*K-1+1=3*K := by omega
      nlinarith
    nlinarith [Nat.pow_le_pow_left bj 2, root_identity j]
  have dl : idx (K-1) < 8*idx l := by
    have aux : 8*(3*K-1)^2 + 56 < (9*K+5)^2 := by
      nlinarith [Nat.pow_le_pow_left (Nat.sub_le (3*K) 1) 2]
    nlinarith [Nat.pow_le_pow_left bl 2, root_identity l]
  have h4 := bench_le (N:=(N-1)/4+1) (j:=j) (by omega)
  have h8 := bench_le (N:=(N-1)/8+1) (j:=l) (by omega)
  dsimp [j,l] at *
  omega

/-- With a primitive, square initial term, an even step which is not
divisible by eight confines every hit to an even index. -/
theorem even_hit_index {q a : ℤ} (hp : 0 < q) (sq : IsSquare a)
    (cp : IsCoprime a q) (ev : q % 2 = 0) (hq : ¬ 8 ∣ q)
    {i : ℕ} (hit : IsSquare (q*i+a)) : i % 2 = 0 := by
  obtain ⟨v,hv⟩ := Int.dvd_of_emod_eq_zero ev
  have ha : a % 8 = 1 := by
    rcases square_residues sq with hbad|hgood
    · obtain ⟨w,hw⟩ := Int.dvd_of_emod_eq_zero hbad
      obtain ⟨u,z,hz⟩ := cp
      have hx : (2:ℤ) ∣ 1 := ⟨u*2*w+z*v, by rw [← hz,hw,hv]; ring⟩
      norm_num at hx
    · exact hgood
  have hi' := square_residues hit
  have hh : q*i % 2 = 0 := by rw [hv,mul_assoc]; omega
  have he : q*i % 8 = 0 := by omega
  by_contra hn
  have hi2 : (i:ℤ) % 2 ≠ 0 := by omega
  obtain ⟨r,hr⟩ := one_class 8 (.inr rfl) hi2 0 0
  have h₁ : q.toNat % 8 = r := hr q.toNat (by
    rw [Int.toNat_of_nonneg hp.le,add_zero,mul_comm]; exact he)
  have h₂ : 0 % 8 = r := hr 0 (by norm_num)
  exact hq (Int.dvd_of_emod_eq_zero (by omega))

theorem Short.eight {N K : ℕ} {q a : ℤ} (h : Short N K q a) : 8 ∣ q := by
  by_contra hq
  have sub : squareIndices N q a ⊆ inClass N q a 2 0 := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨hi,even_hit_index h.positive h.start h.primitive h.even hq
      ((mem_squareIndices ..).mp hi).2⟩
  have le := (Finset.card_le_card sub).trans (class_bound h 2 0 (by decide))
  have hc : (squareIndices N q a).card = K := h.count
  have ex := h.excess
  have hN := h.long
  have hb := bench_mono (show (N-1)/2+1 ≤ N-1 by omega)
  omega

end StrongRudin

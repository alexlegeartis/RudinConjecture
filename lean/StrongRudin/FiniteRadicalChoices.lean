import StrongRudin.WeightedArchimedean

namespace StrongRudin.Archimedean
variable {F : Type*} [Field F]

/-- The four actual roots, with repetitions retained when s=0. -/
def fourthChoice (j s : F) (k : Fin 4) : F :=
  if k=0 then s else if k=1 then -s else if k=2 then j*s else -(j*s)

theorem fourthChoice_pow {j : F} (hj : j^2 = -1) (s : F) (k : Fin 4) :
    (fourthChoice j s k)^4 = s^4 := by
  have hj₄ : j^4 = (1:F) := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,hj]; ring
  have jpow : (j*s)^4 = s^4 := by rw [mul_pow,hj₄,one_mul]
  have nh (u : F) : (-u)^4 = u^4 := by ring
  unfold fourthChoice
  split_ifs
  · rfl
  · exact nh s
  · exact jpow
  · exact (nh _).trans jpow

theorem fourthChoice_cover {j s t : F} (hj : j^2=-1) (eq : t^4=s^4) :
    ∃ k : Fin 4, fourthChoice j s k = t := by
  have p : (t-s)*(t+s)*(t-j*s)*(t+j*s) = t^4-s^4 := by
    calc
      _ = t^4 - s^2*t^2 - j^2*s^2*t^2 + j^2*s^4 := by ring
      _ = _ := by rw [hj]; ring
  have zz : (t-s)*(t+s)*(t-j*s)*(t+j*s)=0 := by rw [p,eq,sub_self]
  rcases mul_eq_zero.mp zz with w|w
  · rcases mul_eq_zero.mp w with w|w
    · rcases mul_eq_zero.mp w with w|w
      · exact ⟨0,by simpa [fourthChoice] using (sub_eq_zero.mp w).symm⟩
      · exact ⟨1,by
          rw [fourthChoice,if_neg (by decide : (1:Fin 4)≠0),if_pos rfl]
          exact (eq_neg_of_add_eq_zero_left w).symm⟩
    · exact ⟨2,by
        rw [fourthChoice,if_neg (by decide : (2:Fin 4)≠0),if_neg (by decide : (2:Fin 4)≠1),if_pos rfl]
        exact (sub_eq_zero.mp w).symm⟩
  · exact ⟨3,by
      rw [fourthChoice,if_neg (by decide : (3:Fin 4)≠0),if_neg (by decide : (3:Fin 4)≠1),
        if_neg (by decide : (3:Fin 4)≠2)]
      exact (eq_neg_of_add_eq_zero_left w).symm⟩

/-- Finite radical requirements for the actual Archimedean Lifts, no
assumption that an arithmetic field is closed under all fourth roots.
The last two levels need only four points over each initial choice. -/
structure FiniteRadicalChoices (F : Type*) [Field F] (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) where
  j : F
  j_sq : j^2 = -1
  z : Label → Fin 4 → F
  z_sq : ∀ σ i, (z σ i)^2 = (n (σ 4):F) - n (σ (labelSlot i))
  r : InitialChoice → F
  s : InitialChoice → F
  r_pow : ∀ u, (r u)^4 = (fieldPair x z u).1
  s_pow : ∀ u, (s u)^4 = (fieldPair x z u).2
  r₂ : InitialChoice → Fin 4 → F
  s₂ : InitialChoice → Fin 4 → F
  r₂_pow : ∀ u k, (r₂ u k)^4 = (stepPair (r u) (fourthChoice j (s u) k)).1
  s₂_pow : ∀ u k, (s₂ u k)^4 = (stepPair (r u) (fourthChoice j (s u) k)).2

namespace FiniteRadicalChoices
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : FiniteRadicalChoices F n x)

noncomputable def liftIndex (u : InitialChoice) (t : F) : Fin 4 := by
  classical
  exact if h : t^4=(fieldPair x D.z u).2 then
    (fourthChoice_cover D.j_sq (h.trans (D.s_pow u).symm)).choose else 0

theorem liftIndex_spec (u : InitialChoice) {t : F} (h : t^4=(fieldPair x D.z u).2) :
    fourthChoice D.j (D.s u) (D.liftIndex u t) = t := by
  simp only [liftIndex,dif_pos h]
  exact (fourthChoice_cover D.j_sq (h.trans (D.s_pow u).symm)).choose_spec

/-- Fill the total functions in Lifts using only the finite radical
list. Off the admissible four branches the selected values are irrelevant. -/
noncomputable def toLifts : Lifts F n x where
  j := D.j
  j_sq := D.j_sq
  z := D.z
  z_sq := D.z_sq
  r := D.r
  s := D.s
  r_pow := D.r_pow
  s_pow := D.s_pow
  r' u t := D.r₂ u (D.liftIndex u t)
  s' u t := D.s₂ u (D.liftIndex u t)
  r'_pow := by intro u t h; rw [D.r₂_pow,D.liftIndex_spec u h]
  s'_pow := by intro u t h; rw [D.s₂_pow,D.liftIndex_spec u h]

end FiniteRadicalChoices
end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.fourthChoice_cover
#print axioms StrongRudin.Archimedean.FiniteRadicalChoices.toLifts
namespace StrongRudin.Archimedean

namespace FiniteRadicalChoices
variable {F : Type*} [Field F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- Reference data can be chosen in an algebraically closed ambient
field. Only the finite support below is passed to the Galois envelope. -/
noncomputable def ofRootChoice (sq qt : F → F)
    (hsq : ∀ a, (sq a)^2=a) (hqt : ∀ a, (qt a)^4=a)
    (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) : FiniteRadicalChoices F n x :=
  let j := sq (-1)
  let z (σ : Label) (i : Fin 4) := sq ((n (σ 4):F)-n (σ (labelSlot i)))
  let r (u : InitialChoice) := qt (fieldPair x z u).1
  let s (u : InitialChoice) := qt (fieldPair x z u).2
  {
    j := j, j_sq := hsq _
    z := z, z_sq := fun _ _ => hsq _
    r := r, s := s, r_pow := fun _ => hqt _, s_pow := fun _ => hqt _
    r₂ := fun u k => qt (stepPair (r u) (fourthChoice j (s u) k)).1
    s₂ := fun u k => qt (stepPair (r u) (fourthChoice j (s u) k)).2
    r₂_pow := fun _ _ => hqt _, s₂_pow := fun _ _ => hqt _
  }

variable (D : FiniteRadicalChoices F n x)

/-- Exact finite tuple of radical generators sufficient for both lifts. -/
def support : Set F :=
    {D.j} ∪ Set.range (fun (p : Label × Fin 4) => D.z p.1 p.2) ∪
    Set.range D.r ∪ Set.range D.s ∪
    Set.range (fun (p : InitialChoice × Fin 4) => D.r₂ p.1 p.2) ∪
    Set.range (fun (p : InitialChoice × Fin 4) => D.s₂ p.1 p.2)

theorem support_finite : (D.support).Finite :=
  (((((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)

private theorem map_fourthChoice {K : Type*} [Field K] (φ : K →+* F) (j s : K) (k : Fin 4) :
    φ (fourthChoice j s k) = fourthChoice (φ j) (φ s) k := by
  unfold fourthChoice
  split_ifs <;> simp

private theorem map_stepPair {K : Type*} [Field K] (φ : K →+* F) (r s : K) :
    (φ (stepPair r s).1,φ (stepPair r s).2) = stepPair (φ r) (φ s) := by
  simp [stepPair,map_ofNat]

private theorem map_fieldPair {K : Type*} [Field K] (φ : K →+* F)
    (x : Fin 5 → ℤ) (z : Label → Fin 4 → K) (u : InitialChoice) :
    (φ (fieldPair x z u).1,φ (fieldPair x z u).2) =
      fieldPair x (fun i k => φ (z i k)) u := by
  simp [fieldPair,apply_ite φ]

/-- Pull the actual choices back into any subfield containing the finite
support. No closure under all roots is required of that subfield. -/
def restrict (K : Subfield F) (hK : D.support ⊆ K) :
    FiniteRadicalChoices K n x := by
  let φ := K.subtype
  let j : K := ⟨D.j,hK (by simp [support])⟩
  have memZ (σ : Label) (i : Fin 4) : D.z σ i ∈ K := hK (by
    unfold support
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(σ,i),rfl⟩)))))
  let z (σ : Label) (i : Fin 4) : K := ⟨D.z σ i,memZ σ i⟩
  have memR (u : InitialChoice) : D.r u ∈ K := hK (by
    unfold support
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨u,rfl⟩))))
  have memS (u : InitialChoice) : D.s u ∈ K := hK (by
    unfold support
    exact Or.inl (Or.inl (Or.inr ⟨u,rfl⟩)))
  let r (u : InitialChoice) : K := ⟨D.r u,memR u⟩
  let s (u : InitialChoice) : K := ⟨D.s u,memS u⟩
  have memR₂ (u : InitialChoice) (k : Fin 4) : D.r₂ u k ∈ K := hK (by
    unfold support
    exact Or.inl (Or.inr ⟨(u,k),rfl⟩))
  have memS₂ (u : InitialChoice) (k : Fin 4) : D.s₂ u k ∈ K := hK (by
    unfold support
    exact Or.inr ⟨(u,k),rfl⟩)
  let r₂ (u : InitialChoice) (k : Fin 4) : K := ⟨D.r₂ u k,memR₂ u k⟩
  let s₂ (u : InitialChoice) (k : Fin 4) : K := ⟨D.s₂ u k,memS₂ u k⟩
  have fp (u : InitialChoice) : (φ (fieldPair x z u).1,φ (fieldPair x z u).2) =
      fieldPair x D.z u := map_fieldPair φ x z u
  have sp (u : InitialChoice) (k : Fin 4) :
    (φ (stepPair (r u) (fourthChoice j (s u) k)).1,
      φ (stepPair (r u) (fourthChoice j (s u) k)).2) =
        stepPair (D.r u) (fourthChoice D.j (D.s u) k) := by
    rw [map_stepPair,map_fourthChoice]
    rfl
  refine ⟨j,?_,z,?_,r,s,?_,?_,r₂,s₂,?_,?_⟩
  · apply φ.injective
    rw [map_pow,map_neg,map_one]; exact D.j_sq
  · intro σ i
    apply φ.injective
    rw [map_pow,map_sub,map_natCast,map_natCast]; exact D.z_sq σ i
  · intro u
    apply φ.injective
    rw [map_pow]
    exact (D.r_pow u).trans (congrArg Prod.fst (fp u)).symm
  · intro u
    apply φ.injective
    rw [map_pow]
    exact (D.s_pow u).trans (congrArg Prod.snd (fp u)).symm
  · intro u k
    apply φ.injective
    rw [map_pow]
    exact (D.r₂_pow u k).trans (congrArg Prod.fst (sp u k)).symm
  · intro u k
    apply φ.injective
    rw [map_pow]
    exact (D.s₂_pow u k).trans (congrArg Prod.snd (sp u k)).symm

end FiniteRadicalChoices
end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.FiniteRadicalChoices.support_finite
#print axioms StrongRudin.Archimedean.FiniteRadicalChoices.restrict

import StrongRudin.LocalJetDefects

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance boundJetPrime (v : V F) : Fact P[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance boundJetNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩

variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]
variable (J : LocalJet v E)

/-- Integral elements whose first coefficients have norm at most B.
The literal integral defects make this stable under the ring
operations needed to evaluate a polynomial with integral inputs. -/
def LocalJet.boundedIntegers (B : ℝ) (hB : 1≤B) : Subsemiring E where
  carrier := {t | ‖J.emb t‖≤1 ∧ ∀ δ, J.IsFirst t δ → ‖δ‖≤B}
  zero_mem' := by
    refine ⟨by simp,?_⟩
    intro δ hd
    have h := J.first_padicInt_integral (0:ℤ_[P[v]]) (by simpa using hd)
    exact h.trans hB
  one_mem' := by
    refine ⟨by simp,?_⟩
    intro δ hd
    have h := J.first_padicInt_integral (1:ℤ_[P[v]]) (by simpa using hd)
    exact h.trans hB
  add_mem' := by
    intro x y hx hy
    have hxy : ‖J.emb (x+y)‖≤1 := by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.1 hy.1)
    refine ⟨hxy,?_⟩
    intro δ hd
    obtain ⟨a,ha⟩ := J.first_exists x hx.1
    obtain ⟨b,hb⟩ := J.first_exists y hy.1
    have bound := J.first_add_integral_defect ha hb hd
    have p : ‖a+b‖≤B := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.2 _ ha) (hy.2 _ hb))
    calc
      ‖δ‖ = ‖(δ-a-b)+(a+b)‖ := by congr 1; ring
      _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (bound.trans hB) p)
  mul_mem' := by
    intro x y hx hy
    have hxy : ‖J.emb (x*y)‖≤1 := by
      rw [map_mul,norm_mul]
      exact mul_le_one₀ hx.1 (norm_nonneg _) hy.1
    refine ⟨hxy,?_⟩
    intro δ hd
    obtain ⟨a,ha⟩ := J.first_exists x hx.1
    obtain ⟨b,hb⟩ := J.first_exists y hy.1
    have bound := J.first_mul_integral_defect ha hb hd
    have X : ‖J.emb x*b‖≤B := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul hx.1 (hy.2 _ hb) (norm_nonneg _) (zero_le_one)
    have Y : ‖J.emb y*a‖≤B := by
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul hy.1 (hx.2 _ ha) (norm_nonneg _) (zero_le_one)
    have p : ‖J.emb x*b+J.emb y*a‖≤B :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le X Y)
    calc
      ‖δ‖ = ‖(δ-J.emb x*b-J.emb y*a)+(J.emb x*b+J.emb y*a)‖ := by congr 1; ring
      _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (bound.trans hB) p)

/-- Integral p-adic scalars lie in every such bounded subsemiring. -/
theorem LocalJet.padicInt_mem_bounded (B : ℝ) (hB : 1≤B) (c : ℤ_[P[v]]) :
    algebraMap ℚ_[P[v]] E (algebraMap ℤ_[P[v]] ℚ_[P[v]] c) ∈ J.boundedIntegers B hB := by
  constructor
  · rw [J.emb.commutes]
    exact (PadicComplex.norm_extends' P[v] (c:ℚ_[P[v]])).trans_le (PadicInt.norm_le_one c)
  · intro δ hd
    exact (J.first_padicInt_integral c hd).trans hB

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.padicInt_mem_bounded

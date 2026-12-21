import StrongRudin.FixedPivotDiscriminantSupport
import StrongRudin.FixedPivotSharedWindow

namespace StrongRudin.FixedPivot.NumberFieldWindow
open StrongRudin.Archimedean
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The same finite list retains the arithmetic support of the odd estimate
and all places where the base change can be ramified. Dyadic places and
nonunits of the marked coordinates are added by `WindowPlace` itself. -/
def canonicalExtra (_D : Lifts F n x) : Finset ℕ :=
  OddSum.arithmeticSupport (x 4).toNat n ∪ NumberFieldWeights.discrSupport F

theorem arithmeticSupport_subset_canonicalExtra (D : Lifts F n x) :
    (↑(OddSum.arithmeticSupport (x 4).toNat n) : Set ℕ) ⊆ ↑(canonicalExtra D) := by
  intro p hp
  exact Finset.mem_union.mpr (Or.inl hp)

theorem discrSupport_subset_canonicalExtra (D : Lifts F n x) :
    (↑(NumberFieldWeights.discrSupport F) : Set ℕ) ⊆ ↑(canonicalExtra D) := by
  intro p hp
  exact Finset.mem_union.mpr (Or.inr hp)

/-- Finiteness is automatic for the canonical list: the marked coordinates
are nonzero and the exceptional rational primes form a finite set. -/
@[instance_reducible] def canonicalWindowFintype {q a : ℤ} (hn : StrictMono n) (hx : ∀ i, 0 < x i)
    (hit : ∀ i, (x i)^2 = a + q*n i) (D : Lifts F n x) :
    Fintype (WindowPlace D ↑(canonicalExtra D)) :=
  ((GlobalFinitePlaces.ofNumberField F).actualPlaceList_finite hn hx hit D _
    (canonicalExtra D).finite_toSet).fintype

end
end StrongRudin.FixedPivot.NumberFieldWindow

#print axioms StrongRudin.FixedPivot.NumberFieldWindow.arithmeticSupport_subset_canonicalExtra
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.discrSupport_subset_canonicalExtra
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.canonicalWindowFintype

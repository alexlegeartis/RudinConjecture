import StrongRudin.CanonicalRadicalField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
namespace StrongRudin.Archimedean.CanonicalRadicalField
instance isNumberField (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) : NumberField (field n x) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
#print axioms isNumberField
end StrongRudin.Archimedean.CanonicalRadicalField

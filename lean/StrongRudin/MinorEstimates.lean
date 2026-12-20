import StrongRudin.MinorUpper
import StrongRudin.MinorLower

/-! Both estimates for the selected minor, and the resulting conditional
reduction of the determinant branch to the three-column bound. -/
namespace StrongRudin

theorem minorEstimates_verified : MinorEstimates := by
  intro N K q a _ hk d S sub card f _ nz
  exact ⟨d.minor_divisibility_lower hk sub card f nz,
    d.minor_hadamard_upper hk S card f nz⟩

theorem determinant_from_threeColumnBound (coarse : ThreeColumnBound) : Determinant :=
  determinant_of_minor_estimates coarse minorEstimates_verified

/-- Six explicit inputs with the determinant reduced to the coarse bound. -/
theorem strong_and_super_of_three_columns (hs : Through52) (hu : Unique52)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (coarse : ThreeColumnBound) (upper : Upper) : Claim ∧ SuperClaim :=
  strong_and_super_of_bounds hs hu early windows
    (determinant_from_threeColumnBound coarse) upper

/-- Equivalently one can classify the eight records in place of the two base cases. -/
theorem strong_and_super_of_records_and_columns (base : EightRecords)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (coarse : ThreeColumnBound) (upper : Upper) : Claim ∧ SuperClaim :=
  strong_and_super_of_minors base early windows coarse minorEstimates_verified upper

end StrongRudin

import StrongRudin.ThreeColumn
import StrongRudin.PivotAverages

/-! The determinant argument gives the large-step inequality in §5.
The joint statements still take the base, finite and spectral inputs. -/
namespace StrongRudin

/-- With at least 249 hits the determinant forces the reverse of (3). -/
theorem Short.large_step_lower {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (hk : 249 ≤ K) : 32 * (K : ℝ) ≤ 3 * Real.log q := by
  obtain ⟨S, _, hp, hc, _, lower, upper⟩ := determinant_verified N K q a h h.eight hk
  exact le_of_not_gt fun hw => (determinant_gap hk hw hp hc).not_ge (lower.trans upper)

/-- The joint reduction after discharging the determinant input. -/
theorem strong_and_super_of_windows_and_upper (hs : Through52) (hu : Unique52)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (upper : Upper) : Claim ∧ SuperClaim :=
  strong_and_super_of_bounds hs hu early windows determinant_verified upper

/-- The two base cases may instead be supplied as the eight record classifications. -/
theorem strong_and_super_of_records_and_upper (base : EightRecords)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (upper : Upper) : Claim ∧ SuperClaim :=
  strong_and_super_of_records base early windows determinant_verified upper

/-- The remaining analytic input is local to five positive hit positions.
The passage to the averaged step bound is part of the proof. -/
theorem strong_and_super_of_actual_five_windows (hs : Through52) (hu : Unique52)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (estimates : ActualFiveWindowEstimates) : Claim ∧ SuperClaim :=
  strong_and_super_of_windows_and_upper hs hu early windows
    (upper_of_actual_five_windows estimates)

/-- The same reduction with the two base cases grouped as EightRecords. -/
theorem strong_and_super_of_records_and_five_windows (base : EightRecords)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (estimates : ActualFiveWindowEstimates) : Claim ∧ SuperClaim :=
  strong_and_super_of_records_and_upper base early windows
    (upper_of_actual_five_windows estimates)

/-- The archimedean value is fixed and its upper bound is proved. -/
theorem strong_and_super_of_three_local_estimates (hs : Through52) (hu : Unique52)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (estimates : ThreeLocalEstimates) : Claim ∧ SuperClaim :=
  strong_and_super_of_windows_and_upper hs hu early windows
    (upper_of_three_local_estimates estimates)

/-- Group the two small-length classifications as eight records. -/
theorem strong_and_super_of_records_and_three_local_estimates (base : EightRecords)
    (early : Certificate 8 12) (windows : Certificate 20 101)
    (estimates : ThreeLocalEstimates) : Claim ∧ SuperClaim :=
  strong_and_super_of_records_and_upper base early windows
    (upper_of_three_local_estimates estimates)

/-- No separate base-case hypothesis. Both the small masks and the
nine-hit search use the same table, whose arithmetic must be justified. -/
theorem strong_and_super_of_fixed_pivot (early : SmallCertificate)
    (windows : Certificate 20 101) (est : FixedPivot.Estimates) : Claim ∧ SuperClaim :=
  let base := early.records est
  strong_and_super_of_gap base.through base.unique early.early windows determinant_verified
    (FixedPivot.gap est)

end StrongRudin

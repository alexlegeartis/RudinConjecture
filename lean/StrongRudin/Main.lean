import StrongRudin.ThreeColumn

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

end StrongRudin

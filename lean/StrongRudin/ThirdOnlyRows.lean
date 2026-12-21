import StrongRudin.ThirdCertificateGuard
import StrongRudin.SparseRowReplay

/-! A conservative row made of independently justified 3T-only cuts.
This is not the mixed-multiplier production row. No untagged quartet
is excluded within its declared span. -/
namespace StrongRudin.ThirdShortModel.ThirdOnlyRows

open StrongRudin.Search ThirdEarlyRecords

def row (cuts : List Shape) (span : Nat) : Rows :=
  rowsFromKeys (Compact.keepExcept cuts) span

theorem permitted_iff {cuts : List Shape} {span i j k l : Nat} (fits : l-i≤span) :
    ((row cuts span) (j-i) (k-i)).testBit (l-i) = true ↔
      key (j-i) (k-i) (l-i) ∉ cuts := by
  simp [row,rowsFromKeys,shapeBits_testBit,Compact.keepExcept,Nat.lt_succ_of_le fits]

variable {K : Nat}

/-- Literal statement of the C++ tiny branch *before* taking abs of
the recovered numerator. The two cross-products rescale by the
physical dilation. Recovering the unsigned q by itself is not enough. -/
def SignedRecovery (D : IntSource K) (P : NormalizedAt D.n) : Prop :=
  ∃ n z : Int, n=P.e*D.stepZ ∧ z=D.pivotSq P ∧
    ((D.thirdPair P).1-((P.b:Int)*P.c)*(D.thirdPair P).2)*z =
      (((P.b:Int)*P.c*P.d)*(D.thirdPair P).2)*(P.g:Int)*n

theorem physical_of_signed_recovery (D : IntSource K) (P : NormalizedAt D.n)
    (r : SignedRecovery D P) : D.PhysicalThird P := by
  obtain ⟨_,_,rfl,rfl,slope⟩ := r
  apply D.physicalThird_of_homogeneous P
  dsimp only
  calc
    D.pivotSq P*((D.thirdPair P).1-(P.b:Int)*P.c*(D.thirdPair P).2) =
      ((D.thirdPair P).1-(P.b:Int)*P.c*(D.thirdPair P).2)*D.pivotSq P :=
        Int.mul_comm _ _
    _ = _ := slope.trans (by ac_rfl)

/-- Exactly what a 3T-only tag certifies: descent leaves an odd
multiplier >1, all alternatives above 3 have been excluded, and the
single surviving multiplier supplies the signed slope at this anchor.
No support for these three statements is inferred from the tag. -/
def ThreeOnlyEvidence (D : IntSource K) (P : NormalizedAt D.n) : Prop :=
  ∃ m : Nat, 1 < m ∧ m%2=1 ∧ m ≤ 3 ∧ (m=3 → SignedRecovery D P)

theorem physical_of_three_only (D : IntSource K) (P : NormalizedAt D.n)
    (h : ThreeOnlyEvidence D P) : D.PhysicalThird P := by
  obtain ⟨m,more,odd,cap,recovery⟩ := h
  exact physical_of_signed_recovery D P (recovery (by omega))

/-- A tagged quartet may be rejected only once actual authenticated
orbit evidence has been supplied for that exact quartet and anchor.
The span bound, orientation, and dilation are inherited from the
calling window; no separate table-arithmetic hypothesis is used. -/
theorem sound (D : IntSource K) (h9 : 9≤K) (h248 : K≤248)
    {span : Nat} {cuts : List Shape}
    (i j k l : Fin K) (ij : D.n i<D.n j) (jk : D.n j<D.n k) (kl : D.n k<D.n l)
    (width : IntSource.CertificateWidth K (D.n l-D.n i))
    (tableFits : D.n l-D.n i≤span)
    (provenance : ∀ P : NormalizedAt D.n,
      (P.b,P.c,P.d)=key (D.n j-D.n i) (D.n k-D.n i) (D.n l-D.n i) →
      (∀ s ∈ [P.pivot,P.slotB,P.slotC,P.endpoint],
        s∈[i,j,k,l] ∧ D.n i≤D.n s ∧ D.n s≤D.n l) →
      ((P.e=1 ∧ P.pivot=i) ∨ (P.e= -1 ∧ P.pivot=l)) →
      (P.b,P.c,P.d) ∈ cuts → ThreeOnlyEvidence D P) :
    ((row cuts span) (D.n j-D.n i) (D.n k-D.n i)).testBit (D.n l-D.n i) = true := by
  apply D.guarded_row h9 h248 i j k l ij jk kl width
  intro P keyEq inFour orientation
  by_cases tag : (P.b,P.c,P.d) ∈ cuts
  · exact Or.inr (physical_of_three_only D P (provenance P keyEq inFour orientation tag))
  · apply Or.inl
    apply permitted_iff tableFits |>.mpr
    rwa [← keyEq]

/-- A single chosen tag is interpreted identically under translation,
dilation and reflection, and an untagged key stays live. These are
format controls, not claims of provenance for (0,1,2,4). -/
theorem format_control :
    ((row [(1,2,4)] 96) (19-17) (21-17)).testBit (25-17) = false ∧
    ((row [(1,2,4)] 96) (21-17) (23-17)).testBit (25-17) = false ∧
    ((row [(1,2,4)] 96) 1 2).testBit 5 = true := by decide +kernel

end StrongRudin.ThirdShortModel.ThirdOnlyRows

#print axioms StrongRudin.ThirdShortModel.ThirdOnlyRows.permitted_iff
#print axioms StrongRudin.ThirdShortModel.ThirdOnlyRows.physical_of_signed_recovery
#print axioms StrongRudin.ThirdShortModel.ThirdOnlyRows.physical_of_three_only
#print axioms StrongRudin.ThirdShortModel.ThirdOnlyRows.sound
#print axioms StrongRudin.ThirdShortModel.ThirdOnlyRows.format_control

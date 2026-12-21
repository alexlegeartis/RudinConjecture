import StrongRudin.ThirdEarlyIngress
import StrongRudin.ThirdShortIntIngress

/-! A single projective equation for the third multiple suffices.
The physical quartet supplies the integer flags, without an
all-multiples curve law or cancellation of a projective denominator. -/
namespace StrongRudin.ThirdShortModel

open ThirdEarlyRecords Quartet

namespace IntSource

variable {K : Nat}

abbrev stepZ (D : IntSource K) : Int := ((4*D.Q : Nat):Int)

def pivotSq (D : IntSource K) (P : NormalizedAt D.n) : Int :=
  (D.x P.pivot)^2

def hitNumerator (D : IntSource K) (P : NormalizedAt D.n) : Int :=
  (P.b:Int)*P.c*(D.x P.endpoint)^2

def thirdPair (D : IntSource K) (P : NormalizedAt D.n) : Int × Int :=
  ThirdSlope.third (P.b:Int) (P.c:Int) (P.d:Int)

/-- This is the only projective identification tested. It deliberately
does not divide by the denominator of the recurrence. -/
def projectiveThirdFlag (D : IntSource K) (P : NormalizedAt D.n) : Bool :=
  decide (D.pivotSq P*(D.thirdPair P).1 = D.hitNumerator P*(D.thirdPair P).2)

theorem pivot_gcd (D : IntSource K) (P : NormalizedAt D.n) :
    Int.gcd (D.pivotSq P) (D.stepZ) = 1 := by
  unfold pivotSq
  rw [D.hit P.pivot,Int.gcd_add_mul_left_left]
  exact D.primitive

theorem pivot_pos (D : IntSource K) (P : NormalizedAt D.n) :
    0 < D.pivotSq P := by
  have nonneg : 0 ≤ D.pivotSq P := Int.sq_nonneg _
  have cop := D.pivot_gcd P
  by_cases hz : D.pivotSq P=0
  · rw [hz,Int.gcd_zero_left] at cop
    change 4*D.Q=1 at cop
    have := D.positive
    omega
  · omega

private theorem square_at_relative (D : IntSource K) (P : NormalizedAt D.n)
    {i : Fin K} {t : Nat}
    (h : (D.n i : Int) = (D.n P.pivot:Int)+P.e*(P.g:Int)*(t:Int)) :
    (D.x i)^2 = D.pivotSq P+(P.e*D.stepZ*(P.g:Int))*(t:Int) := by
  rw [D.hit i,h,pivotSq,D.hit P.pivot]
  grind

/-- The three literal square factors at the physical hits. No condition
on the sign of the orientation is needed for these identities. -/
theorem projective_square_flags (D : IntSource K) (P : NormalizedAt D.n) :
    let X := D.hitNumerator P
    let A := D.pivotSq P
    let b : Int := P.b
    let c : Int := P.c
    let d : Int := P.d
    X = b*c*(D.x P.endpoint)^2 ∧
    X + b*(d-c)*A = b*d*(D.x P.slotC)^2 ∧
    X + c*(d-b)*A = c*d*(D.x P.slotB)^2 := by
  have h₁ := D.square_at_relative P P.slotB_eq
  have h₂ := D.square_at_relative P P.slotC_eq
  have h₃ := D.square_at_relative P P.endpoint_eq
  dsimp only [hitNumerator]
  exact ⟨rfl, by rw [h₃,h₂]; grind, by rw [h₃,h₁]; grind⟩

/-- Convert actual squared roots and one projective comparison into the
literal homogeneous signed slope expected by ThirdSlope. -/
theorem slope_of_projective_flag (D : IntSource K) (P : NormalizedAt D.n)
    (h : D.projectiveThirdFlag P = true) :
    let T := D.thirdPair P
    D.pivotSq P*(T.1-(P.b:Int)*P.c*T.2) =
      ((P.b:Int)*P.c*P.d)*T.2*(P.e*D.stepZ*P.g) := by
  have F := of_decide_eq_true h
  change D.pivotSq P*(D.thirdPair P).1 = D.hitNumerator P*(D.thirdPair P).2 at F
  have q := D.square_at_relative P P.endpoint_eq
  unfold hitNumerator at F
  rw [q] at F
  dsimp only
  grind

/-- The physical span gives the normalized width; choice of the
physical endpoint on a reflected shape is handled exactly. -/
theorem normalized_width (D : IntSource K) (P : NormalizedAt D.n) {M : Nat}
    (fwd : D.n P.endpoint ≤ D.n P.pivot + M)
    (back : D.n P.pivot ≤ D.n P.endpoint + M) : P.d ≤ M := by
  have hfit := P.endpoint_eq
  have sz : P.g*P.d ≤ M := by
    have j := P.sign
    rcases j with pos | neg
    · rw [pos,Int.one_mul,← Int.natCast_mul] at hfit
      omega
    · rw [neg] at hfit
      have hn : (-1:Int)*(P.g:Int)*(P.d:Int) = -((P.g*P.d:Nat):Int) := by
        rw [Int.natCast_mul]
        grind
      rw [hn] at hfit
      omega
  exact Nat.le_trans (Nat.le_mul_of_pos_left P.d P.scale) sz

/-- The exact same finite roots produce the certified integer model.
A true projective m=3 flag is impossible in its three supported
Short windows once the actual normalized width is in range. -/
theorem projectiveThirdFlag_false (D : IntSource K) (P : NormalizedAt D.n)
    (h9 : 9≤K) (h248 : K≤248) (width : P.d ≤ Data.width K) :
    D.projectiveThirdFlag P = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have cop : Int.gcd (D.pivotSq P) (4*(D.toData.Q:Int)) = 1 := D.pivot_gcd P
  have hG : 0 < (P.g:Int) := by have := P.scale; omega
  apply D.toData.uniform_third_exclusion (a := D.pivotSq P)
    h9 h248 hG P.sign P.shape width cop
  exact D.slope_of_projective_flag P h

theorem projectiveThirdFlag_false_in_window (D : IntSource K) (P : NormalizedAt D.n)
    (h9 : 9≤K) (h248 : K≤248)
    (fwd : D.n P.endpoint ≤ D.n P.pivot + Data.width K)
    (back : D.n P.pivot ≤ D.n P.endpoint + Data.width K) :
    D.projectiveThirdFlag P = false :=
  D.projectiveThirdFlag_false P h9 h248 (D.normalized_width P fwd back)

end IntSource

/-- A cheap rejection filter for any proposed third-multiple shape and
scale: reconstruct the primitive step and pivot, then test all four
literal integer square flags. No finite table is involved. -/
def primitiveRootFlags (b c d g : Nat) : Bool :=
  let p := ThirdEarlyRecords.primitiveSlope (numerator b c d) (g*denominator b c d)
  square (p.2:Int) &&
    square ((p.2:Int)+(p.1:Int)*g*b) &&
    square ((p.2:Int)+(p.1:Int)*g*c) &&
    square ((p.2:Int)+(p.1:Int)*g*d)

namespace IntSource

theorem primitiveRootFlags_of_projective {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)
    (trueFlag : D.projectiveThirdFlag P = true) :
    primitiveRootFlags P.b P.c P.d P.g = true := by
  let A := D.pivotSq P
  let B := A.toNat
  let q := 4*D.Q
  have Apos : 0 < A := D.pivot_pos P
  have castB : (B:Int)=A := Int.toNat_of_nonneg (by omega)
  have prim := D.pivot_gcd P
  change Int.gcd A (q:Int)=1 at prim
  rw [← castB,Int.gcd_natCast_natCast] at prim
  have Bpos : 0 < B := by omega
  have qpos : 0 < q := by dsimp [q]; have := D.positive; omega
  have slope := D.slope_of_projective_flag P trueFlag
  change (let T := ThirdSlope.third (P.b:Int) (P.c:Int) (P.d:Int)
    A*(T.1-(P.b:Int)*P.c*T.2) = ((P.b:Int)*P.c*P.d)*T.2*(P.e*(q:Int)*P.g)) at slope
  rw [← castB] at slope
  obtain ⟨eOne,numP,eq⟩ :=
    orient_homogeneous Bpos qpos P.scale P.sign P.shape slope
  have recover := primitive_recovered qpos numP prim eq
  have termB := D.square_at_relative P P.slotB_eq
  have termC := D.square_at_relative P P.slotC_eq
  have termD := D.square_at_relative P P.endpoint_eq
  rw [eOne,Int.one_mul] at termB termC termD
  unfold primitiveRootFlags
  rw [recover]
  change (square (B:Int) && square ((B:Int)+(q:Int)*P.g*P.b) &&
    square ((B:Int)+(q:Int)*P.g*P.c) && square ((B:Int)+(q:Int)*P.g*P.d)) = true
  rw [castB]
  have flag0 : square A = true := square_of_int_root (r := D.x P.pivot) rfl
  have flagB := square_of_int_root termB
  have flagC := square_of_int_root termC
  have flagD := square_of_int_root termD
  rw [flag0,flagB,flagC,flagD]
  rfl

theorem not_projective_if_primitive_flags_fail {K : Nat} (D : IntSource K)
    (P : NormalizedAt D.n) (bad : primitiveRootFlags P.b P.c P.d P.g = false) :
    D.projectiveThirdFlag P = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have good := D.primitiveRootFlags_of_projective P h
  rw [bad] at good
  exact Bool.noConfusion good

end IntSource
end StrongRudin.ThirdShortModel

#print axioms StrongRudin.ThirdShortModel.IntSource.pivot_pos
#print axioms StrongRudin.ThirdShortModel.IntSource.projective_square_flags
#print axioms StrongRudin.ThirdShortModel.IntSource.slope_of_projective_flag
#print axioms StrongRudin.ThirdShortModel.IntSource.projectiveThirdFlag_false_in_window
#print axioms StrongRudin.ThirdShortModel.IntSource.primitiveRootFlags_of_projective
#print axioms StrongRudin.ThirdShortModel.IntSource.not_projective_if_primitive_flags_fail

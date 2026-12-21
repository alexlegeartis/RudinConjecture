import Lean

/-! Kernel arithmetic for the (0,1,2,11) curve, with no Mathlib,
Sage, external solver or unproved native computation. The local-to-global
and reduction assertions are not taken as axioms in this module. -/
namespace StrongRudin.Quartet.Pilot01211.Finite

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

/-- Enumerate squarefree representatives for a fixed support. -/
def masks : List Int → List Int
  | [] => [1]
  | a :: as => let old := masks as; old ++ old.map (a * ·)

def support : List Int := masks [-1,2,3,5,11]

def supportPairs : List (Int × Int) :=
  support.flatMap fun a => support.map fun b => (a,b)

/-- The valuations of the inputs to this function are 0 or 1. The function
is used only on the explicitly enumerated squarefree representatives and
the three exact rational point classes. -/
def oddLabel (p n : Int) : Int × Int :=
  let e : Int := if n % p = 0 then 1 else 0
  let unit := if e = 0 then n else n / p
  let square := (List.range p.toNat).any fun r => ((r: Int)*(r: Int)) % p == unit % p
  (e, if square then 0 else 1)

/-- The odd Hilbert pairing written additively in F₂. -/
def oddSymbol (p a b : Int) : Int :=
  let (e,s) := oddLabel p a
  let (f,t) := oddLabel p b
  (e*f*((p-1)/2)+e*t+f*s) % 2

def rationalClasses : List (Int × Int) := [(5,1),(-1,-11),(2,11)]

/-- Six checks suffice; there is no need for the dyadic Hilbert symbol
or for approximate local samples on this row. -/
def oddTests : List (Int × (Int × Int)) :=
  [(3,(5,1)),(3,(2,11)),(5,(5,1)),(5,(2,11)),(11,(-1,-11)),(11,(2,11))]

def passes (ab : Int × Int) : Bool :=
  decide ((ab.1 < 0) ↔ (ab.2 < 0)) &&
    oddTests.all (fun (p,cd) => (oddSymbol p ab.1 cd.2 + oddSymbol p ab.2 cd.1) % 2 == 0)

/-- Coefficient order is the five exponents of the first factor followed
by the five exponents of the second factor, each in order -1,2,3,5,11. -/
def bitColumns : List Int := [-1,2,3,5,11]

def hilbertRows : List (List Int) :=
  oddTests.map fun (p,cd) =>
    bitColumns.map (fun a => oddSymbol p a cd.2) ++
      bitColumns.map (fun b => oddSymbol p b cd.1)

theorem hilbert_rows_exact :
    hilbertRows =
     [[0,0,0,0,0, 0,0,1,0,0],
      [0,0,1,0,0, 0,0,1,0,0],
      [0,0,0,0,0, 0,1,1,0,0],
      [0,0,0,0,0, 0,0,0,1,0],
      [1,1,0,0,0, 0,0,0,0,1],
      [1,1,0,0,1, 0,0,0,0,1]] := by
  decide +kernel

def eightClasses : List (Int × Int) :=
  [(1,1),(2,11),(5,1),(10,11),(-1,-11),(-2,-1),(-5,-11),(-10,-1)]

/-- Finite local certificate once semantically valid rational factor
squareclasses have been placed in supportPairs. Membership only, not
identification of the Kummer homomorphism or its kernel. -/
theorem exact_eight (ab : Int × Int) (h : ab ∈ supportPairs) (hp : passes ab = true) :
    ab ∈ eightClasses := by
  have allPass : (supportPairs.filter passes).all (fun x => decide (x ∈ eightClasses)) = true := by
    decide +kernel
  have hm := List.mem_filter.mpr ⟨h,hp⟩
  have hdec := List.all_eq_true.mp allPass ab hm
  exact of_decide_eq_true hdec

theorem each_survives :
    eightClasses.all (fun ab => decide (ab ∈ supportPairs) && passes ab) = true := by
  decide +kernel

/-- Count affine pairs exhaustively and add the single point at infinity. -/
def finiteOrder (p : Nat) : Nat :=
  1 + ((List.range p).flatMap fun x =>
    (List.range p).filter fun y => (y*y)%p == (x*(x+9)*(x+20))%p).length

def discriminant : Nat := 16*9^2*20^2*11^2

theorem good_counts :
    discriminant % 7 ≠ 0 ∧ discriminant % 19 ≠ 0 ∧
    finiteOrder 7 = 12 ∧ finiteOrder 19 = 16 ∧ Nat.gcd (finiteOrder 7) (finiteOrder 19) = 4 := by
  decide +kernel

/-- The pair of good reductions rules out every odd prime order,
provided prime-to-p injectivity and the finite group count have
already supplied the indicated divisibilities. -/
theorem odd_order_impossible {l : Nat} (hl : 1 < l) (hOdd : l % 2 = 1)
    (h7 : l ≠ 7 → l ∣ finiteOrder 7) (h19 : l ≠ 19 → l ∣ finiteOrder 19) : False := by
  by_cases e : l = 19
  · have hd := h7 (by omega)
    rw [good_counts.2.2.1] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 12) hd
    omega
  · have hd := h19 e
    rw [good_counts.2.2.2.1] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 16) hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    have hc : l = 3 ∨ l = 5 ∨ l = 7 ∨ l = 9 ∨ l = 11 ∨ l = 13 ∨ l = 15 := by omega
    rcases hc with h | h | h | h | h | h | h <;> subst l <;> contradiction

def squareDivisorRoots (n : Nat) : List Nat :=
  (List.range (n+1)).filter fun r => decide (0 < r ∧ n % (r*r) = 0)

theorem endpoint_roots :
    squareDivisorRoots 22 = [1] ∧ squareDivisorRoots 990 = [1,3] := by
  decide +kernel

theorem root_mem {n r : Nat} (hn : 0 < n) (hr : 0 < r) (hd : r*r ∣ n) :
    r ∈ squareDivisorRoots n := by
  have hm : r ≤ r*r := by
    calc
      r = r*1 := (Nat.mul_one r).symm
      _ ≤ r*r := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hr)
  have hb := Nat.le_trans hm (Nat.le_of_dvd hn hd)
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.lt_succ_of_le hb),
    decide_eq_true ⟨hr,Nat.mod_eq_zero_of_dvd hd⟩⟩

/-- The only possible two translated square divisors give the zero slope.
The rational-group and integral-reduction arguments supply the premises. -/
theorem endpoint_forces_zero {A C : Int} {r s : Nat}
    (hr : 0 < r) (hs : 0 < s)
    (eA : A = ((r: Int)*(r: Int))) (eD : A+11*C = ((s: Int)*(s: Int)))
    (dA : r*r ∣ 22) (dD : s*s ∣ 990) : C = 0 := by
  have rmem := root_mem (by decide : 0 < 22) hr dA
  have smem := root_mem (by decide : 0 < 990) hs dD
  rw [endpoint_roots.1] at rmem
  rw [endpoint_roots.2] at smem
  have r1 : r = 1 := by simpa using rmem
  have s13 : s = 1 ∨ s = 3 := by simpa using smem
  subst r
  rcases s13 with h | h <;> subst s <;> simp at eA eD <;> omega

end StrongRudin.Quartet.Pilot01211.Finite

#print axioms StrongRudin.Quartet.Pilot01211.Finite.hilbert_rows_exact
#print axioms StrongRudin.Quartet.Pilot01211.Finite.exact_eight
#print axioms StrongRudin.Quartet.Pilot01211.Finite.each_survives
#print axioms StrongRudin.Quartet.Pilot01211.Finite.good_counts
#print axioms StrongRudin.Quartet.Pilot01211.Finite.endpoint_forces_zero
#print axioms StrongRudin.Quartet.Pilot01211.Finite.odd_order_impossible

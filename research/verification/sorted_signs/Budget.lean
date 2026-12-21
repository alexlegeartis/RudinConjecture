import Std
namespace StrongRudin.SortedSigns
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

/-- All primes up to 43. For larger candidates coprimality to their
product suffices, even without exact recognition of the primes. -/
def small : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]

def line (n : Nat) : Nat :=
  let i := Nat.log2 (n^64)
  (i+1)*(704-i)*(4800-i)

def candidates : List Nat := (List.range 2048).filter
    (fun n => decide (47 ≤ n ∧ Nat.gcd n 13082761331670030 = 1))

theorem certified_sum :
    small.prod = 13082761331670030 ∧ candidates.length = 295 ∧
    (candidates.map line).sum = 64156770174 ∧
    64156770174 < 3825 * 64^4 ∧
    13*121*75 + 3825*4*64 < 4300*4*64 := by decide +kernel

/-- Filtered ordered container for the first 28 primes. -/
def initial : List Nat := small ++ ((List.range 108).filter
    (fun n => decide (47 ≤ n ∧ Nat.gcd n 13082761331670030 = 1)))

theorem first28 : initial.length = 28 ∧ 2^(5*28) < initial.prod := by decide +kernel

def lowQ : List Nat := [0,2,10,30,210,2310,30030,510510]

theorem seven : ∀ i : Fin 8, 0 < i.val →
    3*220^2 * 4^i.val < 8*(220-2^i.val)^2 * lowQ[i.val]! := by decide +kernel

def fact : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fact i

abbrev exp16 (n a b : Nat) :=
  n * fact 16 * b^16 <
    ((List.range 17).map (fun j => a^j * b^(16-j) * (fact 16 / fact j))).sum

theorem logs :
    (2*(5*3^4+5*3+1))*1000 > 693*5*3^5 ∧
    exp16 337 5821 1000 ∧ exp16 1839 76 10 ∧
    337*1200 < 1839*220 ∧ 1200^2 < 2^21 ∧
    3*220^2 < 337*2*(220-4) ∧
    100*(4292*5821 + 2388000) < 105*693*171*220 ∧
    100*(4292*7600 + 2388000) < 105*693*45*1200 := by decide +kernel

/-- Only the interval left between the proposed and current thresholds.
    The two ratios use the project's K-5 and the paper's K-4. -/
theorem project_band : ∀ k : Fin 249, 220 ≤ k.val →
    3*k.val^2 ≤ 380*2*(k.val-5) ∧
    3*k.val^2 ≤ 380*2*(k.val-4) ∧
    3*k.val^2 < 8*2^15 ∧ k.val < 2^8 ∧ 215 ≤ k.val-5 := by decide +kernel

theorem project_constants :
    5951*384-4*1000 < 5941*384 ∧ 15*694 < 49*215 ∧
    (43*5941+17700+490)*200 = 54730600 ∧
    54730600 < 21*693*(220*171/10) := by decide +kernel

#print axioms project_band
#print axioms project_constants
#print axioms certified_sum
#print axioms first28
#print axioms seven
#print axioms logs
end StrongRudin.SortedSigns

import Lean
namespace StrongRudin.RudinStableTrace
def rowSum (a b n : Int) : Nat → Int
  | 0 => 0
  | k+1 => rowSum a b n k + (b+a*(k:Int))*(2*(k:Int)-n)
theorem prefix_formula (a b n : Int) (k : Nat) :
    6*rowSum a b n k =
      6*b*k*((k:Int)-1-n) +
      a*k*((k:Int)-1)*(4*(k:Int)-2-3*n) := by
  induction k with
  | zero => simp [rowSum]
  | succ k ih =>
    simp only [rowSum,Int.natCast_succ,Int.mul_add]
    rw [ih]
    grind
theorem centered_monomial_sum (a b : Int) (n : Nat) :
    6*rowSum a b n (n+1) = a*(n:Int)*((n:Int)+1)*((n:Int)+2) := by
  rw [prefix_formula]
  simp only [Int.natCast_succ]
  grind
end StrongRudin.RudinStableTrace

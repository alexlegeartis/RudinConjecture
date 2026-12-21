import Std

namespace StrongRudin.Quartet.Pilot01211.Core
def dbl (a : Nat × Nat) (p : Nat) : Nat × Nat :=
  let x : Int := a.1
  let z : Int := a.2
  (((x^2-180*z^2)^2).natAbs % p, (4*x*z*(x+9*z)*(x+20*z)).natAbs % p)
def adj (a b : Nat × Nat) (p : Nat) : Nat × Nat :=
  let x : Int := a.1
  let z : Int := a.2
  let y : Int := b.1
  let w : Int := b.2
  (((x*y-180*z*w)^2).natAbs % p, (2*(x*w-y*z)^2).natAbs % p)
def value (p n : Nat) : Nat × Nat :=
  if n ≤ 1 then (2,1)
  else if n % 2 = 0 then dbl (value p (n/2)) p
  else adj (value p (n/2)) (value p (n/2+1)) p
termination_by n
decreasing_by all_goals omega

def valid (m : Nat) (r : Nat × Nat) : Bool :=
  let (p,c) := r
  let (a,z) := value p m
  decide (0 < p ∧ Nat.gcd (22*z) p = 1 ∧
    ((a : Int)-2*z) % p = ((22*z*c : Nat):Int) % p)

def mask (p : Nat) : Nat :=
  (List.range p).foldl (fun b i => b ||| (2^(i*i%p))) 0
def accepts (r : Nat × Nat) (i : Nat) : Bool :=
  let (p,c) := r
  (mask p).testBit ((1+(c:Int)*((i:Int)-96)) % p).toNat

def check (m : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.all (valid m) && decide (((List.range 193).filter (fun i => rs.all (fun r => accepts r i))).length ≤ 8)

def rows : List (Nat × List (Nat × Nat)) := [(23, [(193, 82), (197, 3), (199, 131), (211, 177), (223, 65), (227, 70)]),
(25, [(193, 13), (197, 40), (199, 93), (211, 100), (223, 16)]),
(27, [(193, 54), (197, 133), (199, 103), (211, 80), (223, 8), (227, 9)]),
(29, [(193, 189), (197, 100), (199, 24), (211, 112), (223, 177), (227, 69)]),
(31, [(193, 160), (197, 177), (199, 171), (211, 108), (223, 67), (227, 218)]),
(33, [(197, 9), (199, 115), (211, 18), (223, 3), (227, 130), (233, 12)]),
(35, [(197, 53), (199, 62), (211, 23), (223, 52), (227, 77), (229, 152), (233, 84)]),
(37, [(193, 160), (197, 48), (199, 57), (211, 113), (223, 174)]),
(39, [(193, 189), (197, 14), (199, 45), (211, 58), (223, 180), (227, 48)]),
(41, [(193, 54), (197, 60), (199, 164), (211, 86), (223, 176), (227, 168)]),
(43, [(193, 13), (197, 50), (199, 55), (211, 43), (223, 63)]),
(45, [(193, 82), (197, 192), (199, 161), (211, 24), (223, 125), (227, 11)]),
(47, [(193, 80), (197, 54), (199, 30), (211, 5), (223, 127), (227, 119), (229, 4)]),
(49, [(193, 146), (197, 196), (199, 4), (211, 120), (223, 142), (227, 42)]),
(51, [(193, 96), (197, 54), (199, 4), (211, 92), (223, 108)]),
(53, [(193, 146), (197, 192), (199, 30), (211, 54), (223, 32), (227, 165)]),
(55, [(193, 80), (197, 50), (199, 161), (211, 4), (223, 40), (227, 3)]),
(57, [(193, 82), (197, 60), (199, 55), (211, 4), (223, 40), (227, 42), (229, 93)]),
(59, [(193, 13), (197, 14), (199, 164), (211, 54), (223, 32), (227, 119)]),
(61, [(193, 54), (197, 48), (199, 45), (211, 92), (223, 108), (227, 11), (229, 152)]),
(63, [(193, 189), (197, 53), (199, 57), (211, 120), (223, 142)]),
(65, [(193, 160), (197, 9), (199, 62), (211, 5), (223, 127)]),
(67, [(197, 177), (199, 115), (211, 24), (223, 125), (227, 48), (229, 152)]),
(69, [(197, 100), (199, 171), (211, 43), (223, 63), (227, 39)])]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rows_checked : rows.all (fun r => check r.1 r.2) = true := by decide +kernel

def exactDbl (a : Nat × Nat) : Nat × Nat :=
  let (x,z) := dbl a 0
  let d := Nat.gcd x z
  (x/d,z/d)
def x32 := exactDbl (exactDbl (exactDbl (exactDbl (exactDbl (2,1)))))
set_option maxRecDepth 100000 in
theorem height32 : (max x32.1 x32.2).log2 = 995 := by decide +kernel

theorem cap (m : Nat) (h : m*m*2918 ≤ 1024*13824) : m ≤ 69 := by
  by_cases good : m ≤ 69
  · exact good
  have hm : 70 ≤ m := by omega
  have sq : 70*70 ≤ m*m := Nat.mul_le_mul hm hm
  have mul := Nat.mul_le_mul_right 2918 sq
  omega

#print axioms rows_checked
#print axioms height32
#print axioms cap
end StrongRudin.Quartet.Pilot01211.Core

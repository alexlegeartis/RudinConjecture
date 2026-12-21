import Lean

namespace StrongRudin.Symmetric71926
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

abbrev Triple := Nat × Nat × Nat
abbrev SignedTriple := Int × Int × Int

def mulIf (x : Nat) (i : Nat) (factor : Int) : Int :=
  if x.testBit i then factor else 1
def candidate (x : Nat) : SignedTriple :=
  let q := mulIf x 0 (-1)
  let a := mulIf x 1 7
  let b := mulIf x 2 19
  let c := mulIf x 3 2 * mulIf x 4 3 * mulIf x 5 13
  (q*a*b, q*a*c, b*c)

def unitCode (p : Nat) (x : Int) : Nat :=
  if p=2 then (((x % 8).toNat-1)/2)
  else if (List.range p).any (fun y => ((y*y : Nat) : Int) % p == x % p) then 0
  else 1

/-- Unit classes plus a valuation-parity bit. `none` only means
that the available precision does not determine the entire class. -/
def code (p : Nat) : Nat → Int → Option Nat
  | 0, _ => none
  | n+1, x =>
    if x % p = 0 then (code p n (x/p)).map (fun c => c ^^^ (if p=2 then 4 else 2))
    else if p=2 ∧ n<2 then none
    else some (unitCode p x)

def fitProduct (u v w : Option Nat) : Option Triple :=
  match u,v,w with
  | some a, some b, some c => if a ^^^ b ^^^ c = 0 then some (a,b,c) else none
  | none, some b, some c => some (b ^^^ c,b,c)
  | some a, none, some c => some (a,a ^^^ c,c)
  | some a, some b, none => some (a,b,a ^^^ b)
  | _,_,_ => none

def possible (p prec : Nat) : List Triple :=
  (0,0,0) :: ((List.range (p^prec)).filterMap (fun (r : Nat) =>
    fitProduct (code p prec r) (code p prec ((r:Int)+49)) (code p prec ((r:Int)+361)))).eraseDups

def enoughPrecision (p prec : Nat) : Bool :=
  (List.range (p^prec)).all (fun r =>
    ((([code p prec r, code p prec (r+49), code p prec (r+361)]).filter
      (fun c => c.isNone)).length ≤ 1))

def accepts (p prec : Nat) (d : SignedTriple) : Bool :=
  match fitProduct (code p 12 d.1) (code p 12 d.2.1) (code p 12 d.2.2) with
  | none => false
  | some c => (possible p prec).contains c

def descentStages : List (List SignedTriple) :=
  let t := (List.range 64).map candidate
  let a := t.filter (accepts 2 6)
  let b := a.filter (accepts 3 2)
  let c := b.filter (accepts 7 3)
  let d := c.filter (accepts 13 2)
  [t,a,b,c,d]

theorem local_precision :
    enoughPrecision 2 6 = true ∧ enoughPrecision 3 2 = true ∧
    enoughPrecision 7 3 = true ∧ enoughPrecision 13 2 = true := by decide +kernel

/-- At 2, a denominator with valuation two allows the extra unit
pattern from residues (1,5,5), in addition to the all-square case. -/
theorem negative_valuation_classes :
    (0,0,0) ∈ possible 2 6 ∧ (0,2,2) ∈ possible 2 6 ∧
    (0,0,0) ∈ possible 3 2 ∧ (0,0,0) ∈ possible 7 3 ∧
    (0,0,0) ∈ possible 13 2 := by decide +kernel

theorem class_upper_receipt :
    descentStages.map List.length = [64,20,10,5,4] ∧
    descentStages.getLast? =
      some [(1,1,1),(-133,-21,57),(133,182,494),(-1,-78,78)] := by decide +kernel

theorem arithmetic_classes {i : Fin 64}
    (h₂ : accepts 2 6 (candidate i.val)=true)
    (h₃ : accepts 3 2 (candidate i.val)=true)
    (h₇ : accepts 7 3 (candidate i.val)=true)
    (h₁₃ : accepts 13 2 (candidate i.val)=true) :
    candidate i.val ∈ [(1,1,1),(-133,-21,57),(133,182,494),(-1,-78,78)] := by
  have final := class_upper_receipt.2
  simp only [descentStages, List.getLast?_cons, Option.some.injEq] at final
  have hi : candidate i.val ∈ (List.range 64).map candidate :=
    List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  rw [← final]
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hi,h₂⟩,h₃⟩,h₇⟩,h₁₃⟩

def fiberCounts (p : Nat) : List Nat :=
  (List.range p).map (fun x =>
    ((List.range p).filter (fun y => y*y%p == (x*(x+49)*(x+361))%p)).length)

theorem good_reduction_counts :
    fiberCounts 5=[1,1,2,2,1] ∧ fiberCounts 11=[1,2,1,0,0,0,1,0,0,0,2] ∧
    (fiberCounts 5).sum+1=8 ∧ (fiberCounts 11).sum+1=8 := by decide +kernel

/-- Integer form of the homogeneous map from squares at 0,7,19,26. -/
theorem point_of_quartet {A q r0 r7 r19 r26 : Int}
    (e0 : r0^2=A) (e7 : r7^2=A+7*q) (e19 : r19^2=A+19*q) (e26 : r26^2=A+26*q) :
    (3458*r7*r19*r26)^2 =
      (133*r26^2)*(133*r26^2+49*r0^2)*(133*r26^2+361*r0^2) := by
  have h1 : 133*r26^2+49*r0^2=182*r19^2 := by rw [e26,e0,e19]; omega
  have h2 : 133*r26^2+361*r0^2=494*r7^2 := by rw [e26,e0,e7]; omega
  rw [h1,h2]
  grind

/-- The remaining elliptic-curve theorem, proved mathematically but
not a kernel result of this file. -/
def PositiveClassifier : Prop :=
  ∀ X Y Z : Int, 0<X → Z≠0 →
    Y^2=X*(X+49*Z^2)*(X+361*Z^2) → X=133*Z^2

theorem no_actual_0_455_1235_1690_of_classifier (ec : PositiveClassifier)
    {A q r0 r7 r19 r26 : Int} (q0 : q≠0) (pos0 : 0<A) (pos26 : 0<A+1690*q)
    (e0 : r0^2=A) (e7 : r7^2=A+455*q) (e19 : r19^2=A+1235*q) (e26 : r26^2=A+1690*q) :
    False := by
  have p := point_of_quartet (q:=65*q) e0 (by rw [e7]; omega)
    (by rw [e19]; omega) (by rw [e26]; omega)
  have h := ec (133*r26^2) (3458*r7*r19*r26) r0 (by omega)
    (by intro r; rw [r] at e0; simp at e0; omega) p
  rw [e26,e0] at h
  omega

end StrongRudin.Symmetric71926

#print axioms StrongRudin.Symmetric71926.local_precision
#print axioms StrongRudin.Symmetric71926.negative_valuation_classes
#print axioms StrongRudin.Symmetric71926.class_upper_receipt
#print axioms StrongRudin.Symmetric71926.arithmetic_classes
#print axioms StrongRudin.Symmetric71926.good_reduction_counts
#print axioms StrongRudin.Symmetric71926.no_actual_0_455_1235_1690_of_classifier

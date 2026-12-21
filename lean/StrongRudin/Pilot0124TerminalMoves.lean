import StrongRudin.Pilot0124TerminalRoster

namespace StrongRudin.Quartet.Pilot0124.InverseHeight

open TorsionReduction

/-- Coordinates of T, 2T, and 3T, indexed by 0, 1, 2.
The two named chart identities below certify the latter entries. -/
def basePoint (n : Fin 3) : Rat × Rat :=
  if n.val=0 then (2,8) else
  if n.val=1 then (1/4,-15/8) else (1058/49,-40664/343)

theorem base_double :
    TangentLift (basePoint 0).1 (basePoint 0).2 (basePoint 1).1 (basePoint 1).2 := by
  refine ⟨by decide +kernel,by decide +kernel,7/2,?_⟩
  decide +kernel

theorem base_third_minus_first :
    MinusTChart (basePoint 2).1 (basePoint 2).2 (basePoint 1).1 (basePoint 1).2 := by
  refine ⟨-79/14,?_⟩
  decide +kernel

def signedOrdinate (n : Fin 3) (negative : Bool) : Rat :=
  if negative then -(basePoint n).2 else (basePoint n).2

private def rootAt (pick : Fin 4) : Rat :=
  if pick.val=1 then 0 else if pick.val=2 then -2 else -6

private theorem rootAt_torsion (pick : Fin 4) : IsTorsionRoot (rootAt pick) := by
  unfold rootAt
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def shiftTo (x y : Rat) (pick : Fin 4) : Rat × Rat :=
  if pick.val=0 then (x,y) else
    let e := rootAt pick
    let m := y/(x-e)
    let X := m^2-8-x-e
    (X,m*(e-X))

private def verifiedMove (p : Terminal) (n : Fin 3) (sgn : Bool) (pick : Fin 4) : Bool :=
  let x := (basePoint n).1
  let e := rootAt pick
  let res := shiftTo x (signedOrdinate n sgn) pick
  decide ((pick.val=0 ∨ x≠e) ∧
    res.1 = Rat.divInt p.1 ((p.2.1:Int)*(p.2.1:Int)) ∧
    res.2 = Rat.divInt p.2.2 ((p.2.1:Int)^3) ∧
    res.2^2 = E res.1)

private theorem all_moves :
    (terminals.all fun p => (List.finRange 3).any fun n =>
      [false,true].any fun sgn => (List.finRange 4).any (verifiedMove p n sgn))=true := by
  decide +kernel

private theorem verifiedMove_sound {p : Terminal} {n : Fin 3} {sgn : Bool} {pick : Fin 4}
    (h : verifiedMove p n sgn pick=true) :
    TorsionShift (basePoint n).1 (signedOrdinate n sgn)
      (Rat.divInt p.1 ((p.2.1:Int)*(p.2.1:Int)))
      (Rat.divInt p.2.2 ((p.2.1:Int)^3)) := by
  let x := (basePoint n).1
  let y := signedOrdinate n sgn
  let e := rootAt pick
  obtain ⟨allowed,coordinate,ordinate,curve⟩ := of_decide_eq_true h
  rw [← coordinate,← ordinate]
  by_cases k : pick.val=0
  · exact Or.inl (by simp [shiftTo,k])
  · have neq : x≠e := allowed.resolve_left k
    have nn : x-e≠0 := by intro hz; apply neq; grind
    let m := y/(x-e)
    let X := m^2-8-x-e
    change TorsionShift x y (shiftTo x y pick).1 (shiftTo x y pick).2
    rw [show shiftTo x y pick=(X,m*(e-X)) by simp only [shiftTo,k,if_false]; rfl]
    refine Or.inr ⟨e,rootAt_torsion pick,neq,⟨m,Rat.div_mul_cancel nn,rfl,rfl⟩,?_⟩
    simpa only [shiftTo,k,if_false] using curve

theorem torsionShift_reflection {x y X Y : Rat} (h : TorsionShift x y X Y) :
    TorsionShift x (-y) X (-Y) := by
  rcases h with ⟨rfl,rfl⟩|⟨e,c⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · obtain ⟨root,neq,⟨m,line,R,S⟩,on⟩ := c
    have negOn : (-Y)^2=E X := by
      calc
        _ = Y^2 := by grind
        _ = _ := on
    exact Or.inr ⟨e,root,neq,⟨-m,by grind,by grind,by grind⟩,negOn⟩

theorem terminal_generated {x y : Rat} (on : y^2=E x) (yn : y≠0)
    (height : H x≤1018) :
    ∃ n : Fin 3, ∃ sgn : Bool, TorsionShift (basePoint n).1 (signedOrdinate n sgn) x y := by
  obtain ⟨B,dx,dy,member⟩ := rational_terminals on yn height
  obtain ⟨n,_,hn⟩ := List.any_eq_true.mp (List.all_eq_true.mp all_moves _ member)
  obtain ⟨sgn,_,hs⟩ := List.any_eq_true.mp hn
  obtain ⟨pick,_,h⟩ := List.any_eq_true.mp hs
  have path := verifiedMove_sound h
  dsimp at path
  have CX : Rat.divInt x.num ((B:Int)*(B:Int))=x := by
    rw [← Int.natCast_mul,← dx,Rat.num_divInt_den]
  have CY : Rat.divInt y.num ((B:Int)^3)=y := by
    rw [← Int.natCast_pow,← dy,Rat.num_divInt_den]
  rw [CX] at path
  rcases Int.natAbs_eq y.num with pos|neg
  · rw [← pos,CY] at path
    exact ⟨n,sgn,path⟩
  · have refl := torsionShift_reflection path
    rw [Rat.neg_divInt,← neg,CY] at refl
    exact ⟨n,!sgn,by cases sgn <;> simpa [signedOrdinate] using refl⟩

/-- Complete coordinate-form descent: all regular rational points
are linked to the three explicit multiples by the exact charts. -/
theorem falls_to_base {x y : Rat} (on : y^2=E x) (yn : y≠0) :
    ∃ u v, DescentPath x y u v ∧
      ∃ n : Fin 3, ∃ sgn : Bool, TorsionShift (basePoint n).1 (signedOrdinate n sgn) u v := by
  obtain ⟨u,v,path,curve,regular,small⟩ := descent_to_terminal on yn
  exact ⟨u,v,path,terminal_generated curve regular small⟩

end StrongRudin.Quartet.Pilot0124.InverseHeight

#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.base_double
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.base_third_minus_first
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.terminal_generated
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.falls_to_base
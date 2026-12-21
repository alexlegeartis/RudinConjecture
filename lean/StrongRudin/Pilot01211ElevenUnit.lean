import Lean

namespace StrongRudin.Quartet.Pilot01211.ElevenUnit

private theorem mulCong {a b c d : Int} (h : a%11=b%11) (g : c%11=d%11) :
    (a*c)%11=(b*d)%11 := by
  calc
    _ = (a%11*(c%11))%11 := Int.mul_emod _ _ _
    _ = _ := by rw [h,g,← Int.mul_emod]

private theorem addCong {a b c d : Int} (h : a%11=b%11) (g : c%11=d%11) :
    (a+c)%11=(b+d)%11 := by
  calc
    _ = (a%11+c%11)%11 := Int.add_emod _ _ _
    _ = _ := by rw [h,g,← Int.add_emod]

private def I (n : Fin 11) : Int := n.val

/-- Allowed unit residues for the divided second factor when both
colliding factors have exact 11-order one. -/
abbrev residues (u s : Int) : Prop :=
  u%11=s%11 ∨ u%11=(2*s)%11 ∨ u%11=(5*s)%11 ∨
  u%11=(8*s)%11 ∨ u%11=(9*s)%11

theorem unitPair (u Z v : Int) (hz : Z%11≠0) (hu : u%11≠0)
    (hc : (u+Z*Z)%11≠0)
    (h : v*v = (11*u-9*(Z*Z))*u*(u+Z*Z)) :
    residues u (Z*Z) := by
  have tab : ∀ U S V : Fin 11, I S≠0 → I U≠0 →
      (I U+I S*I S)%11≠0 →
      (I V*I V)%11=(2*(I S*I S)*I U*(I U+I S*I S))%11 →
      residues (I U) (I S*I S) := by decide +kernel
  let U : Fin 11 := ⟨(u%11).toNat, by omega⟩
  let S : Fin 11 := ⟨(Z%11).toNat, by omega⟩
  let V : Fin 11 := ⟨(v%11).toNat, by omega⟩
  have ue : I U=u%11 := Int.toNat_of_nonneg (by omega)
  have ze : I S=Z%11 := Int.toNat_of_nonneg (by omega)
  have ve : I V=v%11 := Int.toNat_of_nonneg (by omega)
  have um : (I U)%11=u%11 := by rw [ue,Int.emod_emod]
  have zm : (I S)%11=Z%11 := by rw [ze,Int.emod_emod]
  have vm : (I V)%11=v%11 := by rw [ve,Int.emod_emod]
  have sz := mulCong zm zm
  have tail := addCong um sz
  have head : (2*(I S*I S))%11=(11*u-9*(Z*Z))%11 := by
    calc
      _ = (2*(Z*Z))%11 := mulCong rfl sz
      _ = _ := by omega
  have eq := (mulCong vm vm).trans
    ((congrArg (fun q : Int => q%11) h).trans (mulCong (mulCong head um) tail).symm)
  have got := tab U S V (by omega) (by omega) (by rwa [tail]) eq
  unfold residues at got ⊢
  rwa [um,sz,mulCong (a:=2) (b:=2) rfl sz,mulCong (a:=5) (b:=5) rfl sz,
    mulCong (a:=8) (b:=8) rfl sz,mulCong (a:=9) (b:=9) rfl sz] at got

private theorem squareUnit (z : Int) (h : z%11≠0) : (z*z)%11≠0 := by
  have v : z%11=1 ∨ z%11=2 ∨ z%11=3 ∨ z%11=4 ∨ z%11=5 ∨
      z%11=6 ∨ z%11=7 ∨ z%11=8 ∨ z%11=9 ∨ z%11=10 := by omega
  rw [Int.mul_emod]
  rcases v with e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide

theorem originalUnitPair (X Z Y u : Int) (primitive : Z%11=0 → X%11≠0)
    (hb : X+9*(Z*Z)=11*u) (hoB : (X+9*(Z*Z))%121≠0)
    (hoC : (X+20*(Z*Z))%121≠0)
    (h : Y*Y=X*(X+9*(Z*Z))*(X+20*(Z*Z))) :
    residues u (Z*Z) := by
  have z0 : Z%11≠0 := by
    intro q
    have zsq : (Z*Z)%11=0 := by rw [Int.mul_emod,q]; decide
    exact primitive q (by omega)
  have hu : u%11≠0 := by omega
  have hc : (u+Z*Z)%11≠0 := by omega
  have y0 : Y%11=0 := by
    apply Classical.byContradiction
    intro hy
    have z := squareUnit Y hy
    rw [h] at z
    have mid : (X+9*(Z*Z))%11=0 := by omega
    exact z (by
      rw [Int.mul_emod (X*(X+9*(Z*Z))),Int.mul_emod X,mid]
      simp)
  let v := Y/11
  have hv : Y=11*v := by dsimp [v]; omega
  have xeq : X=11*u-9*(Z*Z) := by omega
  have hn : (121:Int)*(v*v)=121*((11*u-9*(Z*Z))*u*(u+Z*Z)) := by
    rw [hv,hb,xeq] at h
    grind
  exact unitPair u Z v z0 hu hc (Int.eq_of_mul_eq_mul_left (by decide) hn)

end StrongRudin.Quartet.Pilot01211.ElevenUnit

#print axioms StrongRudin.Quartet.Pilot01211.ElevenUnit.unitPair
#print axioms StrongRudin.Quartet.Pilot01211.ElevenUnit.originalUnitPair

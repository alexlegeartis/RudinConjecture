import StrongRudin.Pilot01211OddStep
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.Pure31
open OddStep
private def Cong (a b : Int) : Prop := a%61=b%61
private theorem cm {a b c d : Int} (h : Cong a b) (k : Cong c d) :
    Cong (a*c) (b*d) := by
  unfold Cong at *
  rw [Int.mul_emod a c,Int.mul_emod b d,h,k]
private theorem ca {a b c d : Int} (h : Cong a b) (k : Cong c d) :
    Cong (a+c) (b+d) := by
  unfold Cong at *
  rw [Int.add_emod a c,Int.add_emod b d,h,k]
private theorem cs {a b c d : Int} (h : Cong a b) (k : Cong c d) :
    Cong (a-c) (b-d) := by
  unfold Cong at *
  rw [Int.sub_emod a c,Int.sub_emod b d,h,k]
private theorem c2 {a b : Int} (h : Cong a b) : Cong (a^2) (b^2) := by
  have ea : a^2=a*a := by grind
  have eb : b^2=b*b := by grind
  rw [ea,eb]
  exact cm h h
private def CongP (P Q : Hom) : Prop :=
  Cong P.1 Q.1 ∧ Cong P.2.1 Q.2.1 ∧ Cong P.2.2 Q.2.2
def red (P : Hom) : Hom := (P.1%61,P.2.1%61,P.2.2%61)
private theorem cong_red (P : Hom) : CongP P (red P) := by
  unfold CongP Cong red
  simp
private theorem cong_trans {P Q U : Hom} (h : CongP P Q) (k : CongP Q U) : CongP P U :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩

private theorem step_congr {P Q : Hom} (H : CongP P Q) :
    CongP (step P.1 P.2.1 P.2.2) (step Q.1 Q.2.1 Q.2.2) := by
  obtain ⟨hx,hy,hz⟩ := H
  have HH : Cong (h P.1 P.2.2) (h Q.1 Q.2.2) := cs hx (cm rfl hz)
  have LL : Cong (l P.2.1 P.2.2) (l Q.2.1 Q.2.2) := cs hy (cm rfl hz)
  have AA := cs (cm hz (c2 LL)) (cm (ca (cm (show Cong 31 31 from rfl) hz) hx) (c2 HH))
  have BB := cm hz (c2 HH)
  exact ⟨cm AA HH,cs (cm LL (cs (cm rfl BB) AA)) (cm (cm rfl HH) BB),cm BB HH⟩

def boundedRun (P : Hom) : Nat → Hom
  | 0 => red P
  | n+1 => let Q := boundedRun P n; red (step Q.1 Q.2.1 Q.2.2)

private theorem trace_congr (P : Hom) (n : Nat) : CongP (run P n) (boundedRun P n) := by
  induction n with
  | zero => exact cong_red P
  | succ n ih =>
    exact cong_trans (step_congr ih) (cong_red _)

def seed2 : Hom := (16,-120,1)
def modGuards (Q : Hom) : Prop := Q.2.2%61≠0 ∧ Q.1%61≠(2*Q.2.2)%61

set_option maxRecDepth 16000 in
theorem checked_guards : ∀ n : Fin 29, modGuards (boundedRun seed2 n.val) := by
  unfold modGuards
  decide +kernel

theorem guard_lift {P Q : Hom} (H : CongP P Q) (g : modGuards Q) :
    P.2.2≠0 ∧ P.1≠2*P.2.2 := by
  obtain ⟨hx,_,hz⟩ := H
  have h2 := cm (show Cong 2 2 from rfl) hz
  unfold Cong at *
  constructor
  · intro e
    exact g.1 (by rw [← hz,e]; decide)
  · intro e
    exact g.2 (by rw [← hx,← h2,e])

theorem nonexception_through_30 {n : Nat} (hn : n≤28) :
    let P := run seed2 n
    P.2.2≠0 ∧ P.1≠2*P.2.2 :=
  guard_lift (trace_congr seed2 n) (checked_guards ⟨n,by omega⟩)

theorem point31_finite_on_curve :
    let P := run seed2 29
    P.2.2≠0 ∧ residual P.1 P.2.1 P.2.2=0 := by
  have C (n : Nat) : let P := run seed2 n; residual P.1 P.2.1 P.2.2=0 := by
    induction n with
    | zero => decide +kernel
    | succ n ih => exact step_on_curve ih
  have g := nonexception_through_30 (n := 28) (by decide)
  exact ⟨step_den_nonzero g.1 g.2,C 29⟩

theorem certificate_boundary :
    let Q := boundedRun seed2 29
    Q.2.2%61≠0 ∧ Q.1%61=(2*Q.2.2)%61 ∧ Q.2.1%61=(39*Q.2.2)%61 := by
  decide +kernel

#print axioms nonexception_through_30
#print axioms point31_finite_on_curve
#print axioms certificate_boundary
end StrongRudin.Quartet.Pilot01211.Pure31

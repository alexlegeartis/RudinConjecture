import StrongRudin.ShapeLift
import Lean

namespace StrongRudin.Search.BoundedShape

def forward (Dead : Nat → Nat → Nat → Nat → Prop)
    (B C D g x : Nat) : Prop :=
  Dead x (x+g*B) (x+g*C) (x+g*D)

def reflected (Dead : Nat → Nat → Nat → Nat → Prop)
    (B C D g x : Nat) : Prop :=
  Dead x (x+g*(D-C)) (x+g*(D-B)) (x+g*D)

def rawSafe (Dead : Nat → Nat → Nat → Nat → Prop)
    (M B C D : Nat) : Prop :=
  ∀ g x, 0<g → x+g*D≤M → forward Dead B C D g x ∧ reflected Dead B C D g x

/-- For positive normalized diameter D, there are at most M/D positive
dilations; translation is then bounded by M−gD. Each orientation is checked. -/
def finiteSafe (Dead : Nat → Nat → Nat → Nat → Prop)
    (M B C D : Nat) : Prop :=
  ∀ g : Fin (M/D+1), 0<g.val →
    ∀ x : Fin (M-g.val*D+1),
      forward Dead B C D g.val x.val ∧ reflected Dead B C D g.val x.val

theorem finite_iff_raw {Dead : Nat → Nat → Nat → Nat → Prop}
    {M B C D : Nat} (hD : 0<D) :
    finiteSafe Dead M B C D ↔ rawSafe Dead M B C D := by
  constructor
  · intro cert g x hg hx
    have hd : g≤M/D := (Nat.le_div_iff_mul_le hD).2 (by omega)
    have ht : x≤M-g*D := by omega
    exact cert ⟨g, Nat.lt_succ_of_le hd⟩ hg ⟨x,Nat.lt_succ_of_le ht⟩
  · intro cert g hg x
    have hg' : g.val*D≤M := (Nat.le_div_iff_mul_le hD).1 (by have := g.isLt; omega)
    have h : x.val+g.val*D≤M := by have := x.isLt; omega
    exact cert g.val x.val hg h

/-- The Boolean test certifies both orientations, and cannot exclude
a malformed zero-diameter key. -/
def check (dead : Nat → Nat → Nat → Nat → Bool) (M B C D : Nat) : Bool :=
  decide (0<D) &&
    (List.range (M/D+1)).all fun g =>
      if g=0 then true else
        (List.range (M-g*D+1)).all fun x =>
          dead x (x+g*B) (x+g*C) (x+g*D) &&
          dead x (x+g*(D-C)) (x+g*(D-B)) (x+g*D)

theorem check_iff {dead : Nat → Nat → Nat → Nat → Bool} {M B C D : Nat} :
    check dead M B C D = true ↔
      0<D ∧ rawSafe (fun x b c d => dead x b c d = true) M B C D := by
  unfold check
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨hD,h⟩
    refine ⟨hD, (finite_iff_raw hD).1 ?_⟩
    intro g hg x
    have p := h g.val g.isLt
    have nz : g.val ≠ 0 := by omega
    rw [if_neg nz] at p
    simpa only [forward,reflected,Bool.and_eq_true] using List.all_eq_true.mp p x.val (List.mem_range.mpr x.isLt)
  · rintro ⟨hD,h⟩
    refine ⟨hD,?_⟩
    intro g hg
    by_cases hz : g=0
    · simp [hz]
    · rw [if_neg hz,List.all_eq_true]
      intro x hx
      have f := (finite_iff_raw hD).2 h
      change (g:Nat)<M/D+1 at hg
      simpa only [forward,reflected,Bool.and_eq_true] using f ⟨g,hg⟩ (Nat.pos_of_ne_zero hz) ⟨x,List.mem_range.mp hx⟩

/-- Keep malformed or unchecked keys, and clear only keys that have a
complete finite witness. `sound` links the arithmetic test to real
candidates, rather than substituting for that still-separate proof. -/
theorem rows_safe {dead : Nat → Nat → Nat → Nat → Bool}
    {Live : Nat → Nat → Nat → Nat → Prop} (M : Nat)
    (sound : ∀ i j k l, dead i j k l = true → ¬Live i j k l)
    {i j k l : Nat} (ij : i<j) (jl : j<l) (kl : k<l)
    (ik : i<k) (bd : l≤M) (live : Live i j k l) :
    ((rowsFromKeys (fun | (B,C,D) => !check dead M B C D) M) (j-i) (k-i)).testBit (l-i) = true := by
  apply good_quartet_kept (last := M) _ ij jl kl ik bd live
  intro B C D x g hg hbd hclear
  have checkTrue : check dead M B C D = true := by
    change (!check dead M B C D) = false at hclear
    cases hh : check dead M B C D <;> simp_all
  have ok := (check_iff.mp checkTrue).2 g x hg hbd
  exact ⟨sound _ _ _ _ ok.1,sound _ _ _ _ ok.2⟩

/-- The progressions used by the endpoint tests still have actual
step q. The effective step q*g belongs only to the normalized curve
coordinates. -/
theorem forward_anchor (b q : Int) (x g z : Nat) :
    b+q*((x+g*z:Nat):Int) =
      (b+q*(x:Int))+(q*(g:Int))*(z:Int) := by
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

theorem reflected_anchor (b q : Int) (x g D z : Nat) (hz : z≤D) :
    b+q*((x+g*(D-z):Nat):Int) =
      (b+q*((x+g*D:Nat):Int))-(q*(g:Int))*(z:Int) := by
  simp only [Int.natCast_add,Int.natCast_mul,Int.ofNat_sub hz]
  grind

end StrongRudin.Search.BoundedShape

#print axioms StrongRudin.Search.BoundedShape.finite_iff_raw
#print axioms StrongRudin.Search.BoundedShape.check_iff
#print axioms StrongRudin.Search.BoundedShape.rows_safe

#print axioms StrongRudin.Search.BoundedShape.forward_anchor
#print axioms StrongRudin.Search.BoundedShape.reflected_anchor

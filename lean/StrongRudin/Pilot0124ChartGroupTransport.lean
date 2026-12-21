import StrongRudin.Pilot0124TerminalMoves
import StrongRudin.Pilot0124ActualHalf

namespace StrongRudin.Quartet.Pilot0124.InverseHeight

open TorsionReduction

/-- The additive commutative group laws and the map n ↦ nT,
spelled out so only Lean Core is needed. A Mathlib AddCommGroup
instantiates this with its actual integer scalar multiples. -/
structure Line (G : Type) [Zero G] [Add G] [Neg G] where
  assoc : ∀ a b c : G, (a+b)+c=a+(b+c)
  comm : ∀ a b : G, a+b=b+a
  zero_add : ∀ a : G, 0+a=a
  add_neg : ∀ a : G, a+-a=0
  term : Int → G
  term_zero : term 0=0
  term_add : ∀ m n : Int, term (m+n)=term m+term n

variable {G : Type} [Zero G] [Add G] [Neg G]

namespace Line

def span (L : Line G) (x : G) : Prop :=
  ∃ n : Int, ∃ S : G, S+S=0 ∧ x=L.term n+S

private theorem neg_add_self (L : Line G) (a : G) : -a+a=0 := by
  rw [L.comm, L.add_neg]

private theorem add_zero_self (L : Line G) (a : G) : a+0=a := by
  rw [L.comm, L.zero_add]

private theorem cancel (L : Line G) {a b c : G} (h : a+b=a+c) : b=c := by
  have e := congrArg (fun s : G => -a+s) h
  rwa [← L.assoc,← L.assoc,L.neg_add_self,L.zero_add,L.zero_add] at e

private theorem eq_neg_of_add_eq_zero (L : Line G) {a b : G} (h : a+b=0) : b= -a :=
  L.cancel (h.trans (L.add_neg a).symm)

private theorem neg_neg (L : Line G) (a : G) : -(-a)=a :=
  (L.eq_neg_of_add_eq_zero (L.neg_add_self a)).symm

private theorem neg_zero (L : Line G) : -(0:G)=0 :=
  (L.eq_neg_of_add_eq_zero (L.zero_add (0:G))).symm

private theorem cross_sum (L : Line G) (a b c d : G) :
    (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [L.assoc,L.assoc,← L.assoc b c d, L.comm b c, L.assoc c b d]

private theorem neg_distrib (L : Line G) (a b : G) : -(a+b)= -a+-b := by
  symm
  apply L.eq_neg_of_add_eq_zero
  rw [L.cross_sum,L.add_neg,L.add_neg,L.zero_add]

private theorem term_neg (L : Line G) (n : Int) : L.term (-n)= -L.term n := by
  apply L.eq_neg_of_add_eq_zero
  rw [← L.term_add,show n+ -n=0 by omega,L.term_zero]

theorem span_term (L : Line G) (n : Int) : L.span (L.term n) :=
  ⟨n,0,L.zero_add 0,(L.add_zero_self _).symm⟩

theorem span_two_torsion (L : Line G) {S : G} (two : S+S=0) : L.span S :=
  ⟨0,S,two,by rw [L.term_zero,L.zero_add]⟩

theorem span_add (L : Line G) {x y : G} (hx : L.span x) (hy : L.span y) : L.span (x+y) := by
  obtain ⟨m,S,S2,rfl⟩ := hx
  obtain ⟨n,R,R2,rfl⟩ := hy
  exact ⟨m+n,S+R,by rw [L.cross_sum,S2,R2,L.zero_add],
    by rw [L.cross_sum,L.term_add]⟩

theorem span_neg (L : Line G) {x : G} (hx : L.span x) : L.span (-x) := by
  obtain ⟨n,S,S2,rfl⟩ := hx
  exact ⟨-n,-S,by rw [← L.neg_distrib,S2,L.neg_zero],by rw [L.neg_distrib,L.term_neg]⟩

theorem span_cancel_torsion_right (L : Line G) {x S : G}
    (h : L.span (x+S)) (two : S+S=0) : L.span x := by
  have c := L.span_add h (L.span_two_torsion two)
  rwa [L.assoc,two,L.add_zero_self] at c

theorem twice_span (L : Line G) {x : G} (h : L.span x) :
    ∃ n : Int, x+x=L.term (2*n) := by
  obtain ⟨n,S,two,rfl⟩ := h
  exact ⟨n,by rw [L.cross_sum,two,L.add_zero_self,← L.term_add]; congr 1; omega⟩

theorem odd_from_span (L : Line G) {p q : G}
    (h : p=(q+q)+L.term 1) (hq : L.span q) :
    ∃ n : Int, p=L.term (2*n+1) := by
  obtain ⟨n,eq⟩ := L.twice_span hq
  exact ⟨n,by rw [h,eq,L.term_add]⟩

end Line

/-- Exactly the local geometric obligations not checked here:
ordinary chord, ordinary tangent, the chord by -T, reflection,
the three torsion points, and the chosen base generator.  No
uniform rank, saturation, height, orbit, or group conclusion is assumed. -/
structure ChartTransport (L : Line G) where
  pt : Rat → Rat → G
  root_two : ∀ e : Rat, IsTorsionRoot e → pt e 0+pt e 0=0
  secant : ∀ {e x y X Y : Rat}, y^2=E x → Secant e x y X Y →
    pt X Y=pt x y+pt e 0
  reflection : ∀ {x y : Rat}, y^2=E x → pt x (-y)= -pt x y
  tangent : ∀ {u v R S : Rat}, TangentLift u v R S → pt R S=pt u v+pt u v
  subtract_T : ∀ {X Y R S : Rat}, Y^2=E X → MinusTChart X Y R S →
    pt X Y=pt R S+L.term 1
  generator : pt (basePoint 0).1 (basePoint 0).2=L.term 1

namespace ChartTransport

variable {L : Line G} (F : ChartTransport L)

theorem shift_backward {x y X Y : Rat} (on : y^2=E x)
    (shift : TorsionShift x y X Y) (target : L.span (F.pt X Y)) : L.span (F.pt x y) := by
  rcases shift with ⟨rfl,rfl⟩|⟨e,c⟩
  · exact target
  · rw [F.secant on c] at target
    exact L.span_cancel_torsion_right target (F.root_two e c.torsion)

theorem shift_forward {x y X Y : Rat} (on : y^2=E x)
    (shift : TorsionShift x y X Y) (input : L.span (F.pt x y)) : L.span (F.pt X Y) := by
  rcases shift with ⟨rfl,rfl⟩|⟨e,c⟩
  · exact input
  · rw [F.secant on c]
    exact L.span_add input (L.span_two_torsion (F.root_two e c.torsion))

theorem inverse_step {x y u v : Rat} (on : y^2=E x) (chart : InverseChart x y u v) :
    (v^2=E u) ∧ (L.span (F.pt u v) → L.span (F.pt x y)) := by
  obtain ⟨X,Y,shift,curve,half|⟨W,R,S,sign,minus,half⟩⟩ := chart
  · exact ⟨half.2.1,fun ih => F.shift_backward on shift
      (by rw [F.tangent half]; exact L.span_add ih ih)⟩
  · have onW : W^2=E X := by rcases sign with rfl|rfl <;> grind
    refine ⟨half.2.1,fun ih => F.shift_backward on shift ?_⟩
    have w : L.span (F.pt X W) := by
      rw [F.subtract_T onW minus,F.tangent half]
      exact L.span_add (L.span_add ih ih) (L.span_term 1)
    rcases sign with rfl|rfl
    · exact w
    · rw [F.reflection curve] at w
      have neg := L.span_neg w
      rwa [L.neg_neg] at neg

theorem inverse_path {x y u v : Rat} (chart : DescentPath x y u v) :
    y^2=E x → L.span (F.pt u v) → L.span (F.pt x y) := by
  induction chart with
  | refl _ _ => exact fun _ span => span
  | step h tail ih =>
    intro on span
    obtain ⟨next,back⟩ := F.inverse_step on h
    exact back (ih next span)

private theorem base_on_curve : ∀ n : Fin 3, (basePoint n).2^2=E (basePoint n).1 := by
  decide +kernel

private theorem base_terms (n : Fin 3) : F.pt (basePoint n).1 (basePoint n).2=L.term ((n.val:Int)+1) := by
  have one : F.pt (basePoint 0).1 (basePoint 0).2=L.term 1 := F.generator
  have two : F.pt (basePoint 1).1 (basePoint 1).2=L.term 2 := by
    rw [F.tangent base_double,one,← L.term_add]; rfl
  have three : F.pt (basePoint 2).1 (basePoint 2).2=L.term 3 := by
    rw [F.subtract_T (base_on_curve 2) base_third_minus_first,two,← L.term_add]; rfl
  have casesN : n=0 ∨ n=1 ∨ n=2 := by
    have H : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 := by decide +kernel
    exact H n
  rcases casesN with rfl|rfl|rfl
  · exact one
  · exact two
  · exact three

theorem base_signed {n : Fin 3} (sgn : Bool) :
    (signedOrdinate n sgn)^2=E (basePoint n).1 ∧
      L.span (F.pt (basePoint n).1 (signedOrdinate n sgn)) := by
  have ht := base_on_curve n
  have bt := F.base_terms n
  cases sgn
  · exact ⟨ht,by change L.span (F.pt (basePoint n).1 (basePoint n).2); rw [bt]; exact L.span_term _⟩
  · change (-(basePoint n).2)^2=E (basePoint n).1 ∧
      L.span (F.pt (basePoint n).1 (-(basePoint n).2))
    exact ⟨by grind,by rw [F.reflection ht,bt]; exact L.span_neg (L.span_term _)⟩

theorem all_regular_span {x y : Rat} (on : y^2=E x) (yn : y≠0) :
    ∃ n : Int, ∃ S : G, S+S=0 ∧ F.pt x y=L.term n+S := by
  obtain ⟨u,v,path,n,sgn,atBase⟩ := falls_to_base on yn
  obtain ⟨baseOn,baseSpan⟩ := F.base_signed (n := n) sgn
  exact F.inverse_path path on (F.shift_forward baseOn atBase baseSpan)

/-- A physical point already has a literal half after subtracting T.
At exactly ±T, use n=0 or n=-1. The group interpretation of
the charts is the only parameter, not any odd-multiple input. -/
theorem odd_of_direct_half {x y R S u v : Rat} (on : y^2=E x)
    (minus : MinusTChart x y R S) (half : TangentLift u v R S) :
    ∃ n : Int, F.pt x y=L.term (2*n+1) := by
  apply L.odd_from_span (q := F.pt u v)
  · rw [F.subtract_T on minus,F.tangent half]
  · exact F.all_regular_span half.2.1 half.1

theorem odd_of_physical_chart {x y : Rat} (on : y^2=E x)
    (evidence : (x=2 ∧ (y=8 ∨ y= -8)) ∨
      ∃ R S u v : Rat, MinusTChart x y R S ∧ TangentLift u v R S) :
    ∃ n : Int, F.pt x y=L.term (2*n+1) := by
  rcases evidence with ⟨rfl,rfl|rfl⟩|⟨R,S,u,v,minus,half⟩
  · exact ⟨0,F.generator⟩
  · refine ⟨-1,?_⟩
    have h : (8:Rat)^2=E 2 := by decide +kernel
    have fa := F.reflection h
    change F.pt 2 (-8)= -F.pt 2 8 at fa
    have base : F.pt 2 8=L.term 1 := F.generator
    rw [fa,base,← L.term_neg]
    rfl
  · exact F.odd_of_direct_half on minus half

end ChartTransport

end StrongRudin.Quartet.Pilot0124.InverseHeight

#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.ChartTransport.inverse_path
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.ChartTransport.all_regular_span
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.ChartTransport.odd_of_physical_chart

namespace StrongRudin.ThirdShortModel.Pilot0124ActualHalf

open ThirdEarlyRecords StrongRudin.Quartet.Pilot0124
open TorsionReduction InverseHeight

/-- Conditional only on the explicit curve-chart transport. The
physical coordinates and all their half's witnesses are from the
actual four hits in the exact existing 0124 construction. -/
theorem physical_odd_from_chart_transport
    {G : Type} [Zero G] [Add G] [Neg G] {L : Line G} (F : ChartTransport L)
    {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)
    (b : P.b=1) (c : P.c=2) (d : P.d=4) :
    ∃ n : Int, F.pt (xPhys D P) (yPhys D P)=L.term (2*n+1) := by
  let X := xPhys D P
  let Y := yPhys D P
  let m := (Y+8)/(X-2)
  let R := m^2-10-X
  let S := -(m*(R-2)-8)
  have H := data D P b c d
  have xn : X-2≠0 := by
    intro bad
    apply H.x_nonT
    change X=2
    grind
  have shift : MinusTChart X Y R S := by
    refine ⟨m,H.x_nonT,Rat.div_mul_cancel xn,rfl,?_⟩
    dsimp only [S]
    grind
  obtain ⟨u,v,l,nonzero,curve,tangent,rx,ry⟩ := same_root_half D P b c d
  have half : TangentLift u v R S := ⟨nonzero,curve,l,tangent,rx,ry⟩
  exact F.odd_of_direct_half H.curve shift half

end StrongRudin.ThirdShortModel.Pilot0124ActualHalf

#print axioms StrongRudin.ThirdShortModel.Pilot0124ActualHalf.physical_odd_from_chart_transport
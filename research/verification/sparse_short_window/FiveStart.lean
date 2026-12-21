import StrongRudin.Checker
namespace StrongRudin.Search.FiveStart

def chosen (b c d : Nat) : Bool :=
  let s := key b c d
  s == (1,2,3) || s == (1,2,4) || s == (1,2,6) ||
  s == (1,3,5) || s == (1,4,6) || s == (2,3,6)

/-- Any five offsets 0 < a < b < c < d ≤ 7 contain a quartet of one
of six types. Each type other than (1,2,3) can occur only at scale one. -/
theorem five_sets :
  ∀ a b c d : Fin 8, 0 < a.val → a.val < b.val → b.val < c.val → c.val < d.val →
     (chosen a.val b.val c.val || chosen a.val b.val d.val ||
      chosen a.val c.val d.val || chosen b.val c.val d.val ||
      chosen (b.val-a.val) (c.val-a.val) (d.val-a.val)) = true := by
  decide +kernel

theorem five (a b c d : Nat) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d≤7) :
     (chosen a b c || chosen a b d || chosen a c d || chosen b c d ||
      chosen (b-a) (c-a) (d-a)) = true :=
  five_sets ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ ha hab hbc hcd

theorem one_scale (D g : Nat) (wide : 4 ≤ D) (pos : 0<g) (fit : g*D≤7) : g=1 := by
  have le := Nat.mul_le_mul_left g wide
  omega
#print axioms five
#print axioms one_scale
end StrongRudin.Search.FiveStart

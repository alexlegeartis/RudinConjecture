import TaggedReplay
import Early1578Tag
import Tail1912Tag
import Parent65Tag

namespace StrongRudin.Search.Compact

def currentCuts : Tag := fun p a =>
  Early1578.tag (a::p) || Tail1912.tag (a::p) || Parent65.tag (a::p)

theorem cuts_false_of_hits {A q : Nat} (q0 : 0<q) (cap : q≤2^4000)
    {p : List Nat} {a : Nat} (hits : ∀ i∈a::p, ∃ z : Nat, z*z=A+q*i) :
    currentCuts p a = false := by
  have h₁ : Early1578.tag (a::p)=false := by
    cases t : Early1578.tag (a::p)
    · rfl
    · exact False.elim (Early1578.no_physical_extension_of_tag q0 cap t hits)
  have h₂ : Tail1912.tag (a::p)=false := by
    cases t : Tail1912.tag (a::p)
    · rfl
    · exact False.elim (Tail1912.no_physical_extension_of_tag q0 cap t hits)
  have h₃ : Parent65.tag (a::p)=false := by
    cases t : Parent65.tag (a::p)
    · rfl
    · exact False.elim (Parent65.no_physical_extension_of_tag q0 cap t hits)
  simp [currentCuts,h₁,h₂,h₃]

theorem avoids_cuts_of_hits {A q : Nat} (q0 : 0<q) (cap : q≤2^4000)
    {p xs : List Nat} (sq : ∀ i∈p++xs, ∃ z : Nat, z*z=A+q*i) :
    avoids currentCuts p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    refine ⟨cuts_false_of_hits (A:=A) q0 cap (fun i hi => ?_), ih (p:=a::p) (fun i hi => ?_)⟩
    · exact sq i (by
        rcases List.mem_cons.mp hi with eq|hp
        · subst i
          exact List.mem_append.mpr (.inr (by simp))
        · exact List.mem_append.mpr (.inl hp))
    · simp only [List.cons_append,List.mem_cons] at hi
      rcases hi with eq|hp
      · subst i
        exact sq a (List.mem_append.mpr (.inr (by simp)))
      · rcases List.mem_append.mp hp with hp|hx
        · exact sq i (List.mem_append.mpr (.inl hp))
        · exact sq i (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hx)))

theorem no_certified_replay_with_actual_witness {row : Rows} {s r v A q : Nat}
    {p xs : List Nat} (path : WitnessPath row s r p v xs)
    (q0 : 0<q) (cap : q≤2^4000)
    (sq : ∀ i∈p++xs, ∃ z : Nat, z*z=A+q*i) :
    taggedWalk currentCuts row s r p v = false :=
  (path.to_tagged (avoids_cuts_of_hits q0 cap sq)).no_success

#print axioms cuts_false_of_hits
#print axioms no_certified_replay_with_actual_witness
end StrongRudin.Search.Compact

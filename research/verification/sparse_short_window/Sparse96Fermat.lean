import Sparse96Roster
import StrongRudin.Fermat0123Descent

namespace StrongRudin.Search.ShortPlan

/-- Supply actual square-progression exclusions only for the non-Fermat
candidate keys. The single Fermat key is supplied by the classical
four-square descent in both canonical orientations. -/
theorem table_bit_of_candidate_sources {a q : Int} (q0 : q ≠ 0) {last : Nat}
    (candidate : ∀ B C D x g : Nat, 0<g → x+g*D≤last →
      candidateKey (B,C,D) = true →
      ¬Fermat0123.Live a q x (x+g*B) (x+g*C) (x+g*D) ∧
      ¬Fermat0123.Live a q x (x+g*(D-C)) (x+g*(D-B)) (x+g*D))
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (hLast : l≤last)
    (span : l-i≤96) (live : Fermat0123.Live a q i j k l) :
    (table (j-i) (k-i)).testBit (l-i) = true := by
  have actualSafe (B C D x g : Nat) (hg : 0<g) (endpoint : x+g*D≤last)
      (missing : keepRoster (B,C,D)=false) :
      ¬Fermat0123.Live a q x (x+g*B) (x+g*C) (x+g*D) ∧
      ¬Fermat0123.Live a q x (x+g*(D-C)) (x+g*(D-B)) (x+g*D) := by
    rcases (roster_sources _).mp missing with f | c
    · have eqs : B=1 ∧ C=2 ∧ D=3 := by simpa only [Prod.mk.injEq] using f
      obtain ⟨rfl,rfl,rfl⟩ := eqs
      exact ⟨Fermat0123.impossible q0 x g hg, Fermat0123.impossible q0 x g hg⟩
    · exact candidate B C D x g hg endpoint c
  have shape := good_quartet_kept (keep:=keepRoster) actualSafe ij
    (by omega : j<l) kl (by omega : i<k) hLast live
  have loc : l-i < last+1 := by omega
  have key_ok : keepRoster (key (j-i) (k-i) (l-i)) = true := by
    simpa only [rowsFromKeys,shapeBits_testBit,decide_eq_true loc,Bool.true_and] using shape
  exact key_roster_to_bit (by omega) (by omega) (by omega) span key_ok

end StrongRudin.Search.ShortPlan

#print axioms StrongRudin.Search.ShortPlan.table_bit_of_candidate_sources


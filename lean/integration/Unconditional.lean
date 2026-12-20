import RudinABC.PinnedDeepMind
import OAI.NumberTheory.ABC.Main

/-!
Ordinary Rudin, with the classical integer abc input discharged by OpenAI's Lean proof.
The 24n+1 maximizer conjecture is not covered.
-/

namespace RudinABC

open Filter Asymptotics

private theorem classicalABC_proved : ClassicalABC := by
  intro ε hε
  simpa only [ABCExceptions, radical, OAI.NumberTheory.ABC.radical] using
    OAI.NumberTheory.ABC.abc ε hε

/-- A uniform square-root bound for all integer arithmetic progressions of nonzero step. -/
theorem uniformIntegerRudin : UniformIntegerRudin :=
  uniformIntegerRudin_of_classicalABC classicalABC_proved

/-- The exact pinned Formal Conjectures statement, without an abc hypothesis. -/
theorem formalConjectures_rudin :
    (fun N : ℕ => (RudinsConjecture.Qmax N : ℝ)) =O[atTop]
      (fun N : ℕ => Real.sqrt N) :=
  formalConjectures_abc_implies_rudin fun ε hε => by
    simpa only [ABC.radical, OAI.NumberTheory.ABC.radical] using
      OAI.NumberTheory.ABC.abc ε hε

end RudinABC

#print axioms RudinABC.uniformIntegerRudin
#print axioms RudinABC.formalConjectures_rudin

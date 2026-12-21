import Phase49Archive
import UnitPhaseTransport
import Phase49JoinCompat

namespace StrongRudin.MultiPhase
open StrongRudin.Phase120
set_option autoImplicit false
set_option Elab.async false

theorem phase49_ratio_at {A q s : Nat} (q0 : 0<q) (qcap : q≤2^4000)
    (coreRoots : ∀ i∈phase49Core, ∃ z : Nat,z*z=A+q*(s+i)) :
    120*(A+q*s)=289*q := by
  apply phase49_ratio q0 qcap
  intro i hi
  simpa only [Nat.mul_add,Nat.add_assoc] using coreRoots i hi

/-- The three possible placements of this particular common core
have base 289, 169, or 49 times the same square factor. -/
theorem phase49_shape_at {A q s : Nat} (q0 : 0<q) (qcap : q≤2^4000)
    (coreRoots : ∀ i∈phase49Core, ∃ z : Nat,z*z=A+q*(s+i)) :
    ∃ k : Nat, 0<k ∧ s≤2 ∧ q=120*(k*k) ∧ A=(49+120*(2-s))*(k*k) := by
  have anchor : ∃ z : Nat,z*z=A+q*s := by simpa using coreRoots 0 (by decide +kernel)
  exact transport_unit_phase (rho:=49) (u:=17) (h:=2)
    (by decide) (by decide) (by decide) q0 (by decide) anchor
    (by simpa using phase49_ratio_at q0 qcap coreRoots)

theorem phase49_three_archived_shapes {A q : Nat} {w : List Nat}
    (q0 : 0<q) (qcap : q≤2^4000) (hw : w∈phase49Archive)
    (parentRoots : ∀ i∈w.take 17, ∃ z : Nat,z*z=A+q*i) :
    ∃ k : Nat, 0<k ∧ q=120*(k*k) ∧ A=289*(k*k) := by
  have p : ∀ i∈phase49Core, ∃ z : Nat,z*z=A+q*(0+i) := by
    intro i hi
    simpa using parentRoots i (phase49_cluster_contains hw i hi)
  obtain ⟨k,k0,_,hq,ha⟩ := phase49_shape_at q0 qcap p
  exact ⟨k,k0,hq,(by simpa using ha)⟩

theorem no_short_of_phase49_core {A q s K : Nat} {n : Nat→Nat}
    (q0 : 0<q) (qcap : q≤2^4000) (many : 10≤K)
    (coreRoots : ∀ i∈phase49Core, ∃ z : Nat,z*z=A+q*(s+i))
    (ordered : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K)) : False := by
  have anchor : ∃ z : Nat,z*z=A+q*s := by simpa using coreRoots 0 (by decide +kernel)
  exact phase49_no_ambient_short_of_ratio (u:=17) (h:=2) q0 (by decide) anchor
    (by simpa using phase49_ratio_at q0 qcap coreRoots)
    many ordered roots span

/-- Prunes a same-stock Short subtree physically, not a bare quartet
bit or a raw square-hit path. Any translation of a listed parent is allowed. -/
theorem no_short_of_phase49_archive {A q t K : Nat} {w : List Nat} {n : Nat→Nat}
    (q0 : 0<q) (qcap : q≤2^4000) (many : 10≤K)
    (hw : w∈phase49Archive)
    (parentRoots : ∀ i∈w.take 17, ∃ z : Nat,z*z=A+q*(t+i))
    (ordered : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K)) : False :=
  no_short_of_phase49_core (s:=t) q0 qcap many
    (fun i hi => parentRoots i (phase49_cluster_contains hw i hi)) ordered roots span

end StrongRudin.MultiPhase

#print axioms StrongRudin.MultiPhase.phase49_three_archived_shapes
#print axioms StrongRudin.MultiPhase.no_short_of_phase49_archive

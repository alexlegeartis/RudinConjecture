import Parent3ShortGap

namespace StrongRudin.Search.Parent3
open StrongRudin.Recorded3

/-- The old parent cannot occur inside one Short stock. For stock sizes
15–17 mere interval containment contradicts the benchmark span. For
18 or more hits the q=120A root-rank estimate gives the contradiction. -/
theorem no_contained_short_of_parent {A q s K : Nat} {n : Nat→Nat}
    (q0 : 0<q) (qcap : q≤2^4000) (count : 15≤K)
    (parentRoots : ∀ i∈parent, ∃ z : Nat,z*z=A+q*(s+i))
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (first : n 0≤s) (last : s+1197≤n (K-1))
    (span : 8*n (K-1)≤8*n 0+3*(K*K)) : False := by
  by_cases large : 18≤K
  · exact no_ambient_short_of_parent q0 qcap large parentRoots order roots span
  · have choices : K=15 ∨ K=16 ∨ K=17 := by omega
    rcases choices with e | e | e <;> subst K <;> omega

end StrongRudin.Search.Parent3

#print axioms StrongRudin.Search.Parent3.no_contained_short_of_parent

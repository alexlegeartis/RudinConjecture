import StrongRudin.Abscissa

namespace StrongRudin.Quartet.Abscissa
open RudinABC

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
/-- Exact modular witness lists for the pilot (0,1,2,11), at dilation
one and odd multipliers from 7 through 21. The curve law and the
candidate signed slope remain premises. -/
theorem exclude_pilot_odd_7_to_21 {q a e : ℤ} {x : ℕ → ℚ} {j m : ℕ}
    (hl : 7 ≤ m) (hu : m ≤ 21) (hm : Odd m) (hj : j ≤ 96)
    (cop : IsCoprime a q) (hit : IsSquare (a+q*j))
    (sign : e=1 ∨ e = -1) (law : Law 2 9 20 x)
    (rel : ((a+q*j:ℤ):ℚ)*(x m-2) = 22*((e*q:ℤ):ℚ)) : QZ 97 q a ≤ 8 := by
  have choices : m=7 ∨ m=9 ∨ m=11 ∨ m=13 ∨ m=15 ∨ m=17 ∨ m=19 ∨ m=21 := by
    rw [Nat.odd_iff] at hm
    omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude (m := 7) law (by decide) hj cop hit sign rel [⟨193,54⟩,⟨197,84⟩,⟨199,127⟩,⟨211,136⟩,⟨223,18⟩,⟨227,128⟩]
      (by decide +kernel) (by decide +kernel)
  · exact exclude (m := 9) law (by decide) hj cop hit sign rel [⟨193,13⟩,⟨197,27⟩,⟨199,17⟩,⟨211,162⟩,⟨223,15⟩,⟨227,159⟩,⟨229,137⟩]
      (by decide +kernel) (by decide +kernel)
  · exact exclude (m := 11) law (by decide) hj cop hit sign rel [⟨193,82⟩,⟨197,80⟩,⟨199,160⟩,⟨211,195⟩,⟨223,171⟩]
      (by decide +kernel) (by decide +kernel)
  · exact exclude (m := 13) law (by decide) hj cop hit sign rel [⟨193,80⟩,⟨197,167⟩,⟨199,101⟩,⟨211,52⟩,⟨223,31⟩,⟨227,35⟩]
      (by decide +kernel) (by decide +kernel)
  · exact exclude (m := 15) law (by decide) hj cop hit sign rel [⟨193,146⟩,⟨197,95⟩,⟨199,78⟩,⟨211,75⟩,⟨223,129⟩,⟨227,181⟩]
      (by decide +kernel) (by decide +kernel)
  · exact exclude (m := 17) law (by decide) hj cop hit sign rel [⟨193,96⟩,⟨197,171⟩,⟨199,156⟩,⟨211,202⟩,⟨223,152⟩]
      (by decide +kernel) (by decide +kernel)
  · exact exclude (m := 19) law (by decide) hj cop hit sign rel [⟨193,146⟩,⟨197,106⟩,⟨199,125⟩,⟨211,168⟩,⟨223,105⟩,⟨227,133⟩]
      (by decide +kernel) (by decide +kernel)
  · exact exclude (m := 21) law (by decide) hj cop hit sign rel [⟨193,80⟩,⟨197,187⟩,⟨199,60⟩,⟨211,29⟩,⟨223,126⟩]
      (by decide +kernel) (by decide +kernel)

end StrongRudin.Quartet.Abscissa

#print axioms StrongRudin.Quartet.Abscissa.exclude_pilot_odd_7_to_21

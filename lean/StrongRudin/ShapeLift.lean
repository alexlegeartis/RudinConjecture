import StrongRudin.Checker
namespace StrongRudin.Search

theorem key_lift {b c d : Nat} (hb : b ≤ d) (hc : c ≤ d) (hd : 0 < d) :
    ∃ g : Nat, 0 < g ∧
      let (B,C,D) := key b c d
      (b=g*B ∧ c=g*C ∧ d=g*D) ∨ (b=g*(D-C) ∧ c=g*(D-B) ∧ d=g*D) := by
  let g := Nat.gcd b (Nat.gcd c d)
  have hgb : g ∣ b := Nat.gcd_dvd_left _ _
  have hgc : g ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgd : g ∣ d := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgd hd
  have muldiv (n : Nat) (h : g ∣ n) : g * (n/g) = n := by
    exact (Nat.mul_comm ..).trans (Nat.div_mul_cancel h)
  refine ⟨g,hg,?_⟩
  change (let (B,C,D) := if b+c≤d then (b/g,c/g,d/g) else ((d-c)/g,(d-b)/g,d/g)
          (b=g*B ∧ c=g*C ∧ d=g*D) ∨ (b=g*(D-C) ∧ c=g*(D-B) ∧ d=g*D))
  by_cases h : b+c≤d
  · simp only [if_pos h]
    exact Or.inl ⟨(muldiv b hgb).symm,(muldiv c hgc).symm,(muldiv d hgd).symm⟩
  · simp only [if_neg h]
    right
    refine ⟨?_,?_,(muldiv d hgd).symm⟩
    · rw [Nat.mul_sub,muldiv d hgd,muldiv (d-b) (Nat.dvd_sub hgd hgb),Nat.sub_sub_self hb]
    · rw [Nat.mul_sub,muldiv d hgd,muldiv (d-c) (Nat.dvd_sub hgd hgc),Nat.sub_sub_self hc]

end StrongRudin.Search
#print axioms StrongRudin.Search.key_lift

namespace StrongRudin.Search

def shapeBits (keep : Shape → Bool) (b c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => shapeBits keep b c n ||| (if keep (key b c n) then 2^n else 0)

def rowsFromKeys (keep : Shape → Bool) (last : Nat) : Rows :=
  fun b c => shapeBits keep b c (last+1)

theorem shapeBits_testBit (keep : Shape → Bool) (b c d n : Nat) :
    (shapeBits keep b c n).testBit d = (decide (d<n) && keep (key b c d)) := by
  induction n with
  | zero => simp [shapeBits]
  | succ n ih =>
    rw [shapeBits,Nat.testBit_or,ih]
    by_cases he : n=d
    · subst d
      cases keep (key b c n) <;> simp
    · have hn : (d<n+1) ↔ d<n := by omega
      simp only [hn]
      cases h : keep (key b c n)
      · simp
      · rw [if_pos rfl, Nat.testBit_two_pow_of_ne he, Bool.or_false]

/-- A normalized exclusion is sound when it is proved for both orientations
and for every actual dilation/translation in the bounded search domain. -/
theorem good_quartet_kept {last : Nat} {keep : Shape → Bool} {Live : Nat → Nat → Nat → Nat → Prop}
    (safe : ∀ (B C D x g : Nat), 0<g → x+g*D≤last → keep (B,C,D)=false →
      ¬Live x (x+g*B) (x+g*C) (x+g*D) ∧
      ¬Live x (x+g*(D-C)) (x+g*(D-B)) (x+g*D))
    {i j k l : Nat} (ij : i<j) (jl : j<l) (kl : k<l)
    (ik : i<k) (bd : l≤last) (hi : Live i j k l) :
    ((rowsFromKeys keep last) (j-i) (k-i)).testBit (l-i) = true := by
  let b := j-i
  let c := k-i
  let d := l-i
  have hb : b≤d := by dsimp [b,d]; omega
  have hc : c≤d := by dsimp [c,d]; omega
  have hd : 0<d := by dsimp [d]; omega
  have jdef : j=i+b := by dsimp [b]; omega
  have kdef : k=i+c := by dsimp [c]; omega
  have ldef : l=i+d := by dsimp [d]; omega
  have sz : d<last+1 := by dsimp [d]; omega
  change ((rowsFromKeys keep last) b c).testBit d = true
  simp only [rowsFromKeys,shapeBits_testBit,decide_eq_true sz,Bool.true_and]
  obtain ⟨g,hg,hbcd⟩ := key_lift hb hc hd
  obtain ⟨B,C,D,hkey⟩ : ∃ B C D, key b c d=(B,C,D) := by
    rcases hk : key b c d with ⟨v,w,t⟩
    exact ⟨v,w,t,rfl⟩
  rw [hkey] at hbcd ⊢
  cases hk : keep (B,C,D) with
  | true => rfl
  | false =>
      exfalso
      dsimp only at hbcd
      have e : d=g*D := hbcd.elim (fun h => h.2.2) (fun h => h.2.2)
      have bound : i+g*D≤last := by rw [← e,← ldef]; exact bd
      obtain ⟨up,down⟩ := safe B C D i g hg bound hk
      rw [jdef,kdef,ldef] at hi
      rcases hbcd with ⟨eb,ec,ed⟩ | ⟨eb,ec,ed⟩
      · exact up (eb ▸ ec ▸ ed ▸ hi)
      · exact down (eb ▸ ec ▸ ed ▸ hi)

end StrongRudin.Search
#print axioms StrongRudin.Search.shapeBits_testBit
#print axioms StrongRudin.Search.good_quartet_kept

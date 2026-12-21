import Lean

namespace StrongRudin.Quartet.Pilot01211.LongGap

def slot (s : Nat) : Nat :=
  if s=3 then 1 else if s=7 then 2 else if s=13 then 3 else 4

def rank (r : Nat) : Nat := 4*(r/20)+slot (r%20)

private theorem residue {r : Nat} (h : r^2 % 20 = 9) :
    r%20=3 ∨ r%20=7 ∨ r%20=13 ∨ r%20=17 := by
  have e : (r%20)*(r%20)%20=9 := by rw [← Nat.mul_mod,← Nat.pow_two,h]
  have check : ∀ s : Fin 20, s.val*s.val%20=9 →
      s.val=3 ∨ s.val=7 ∨ s.val=13 ∨ s.val=17 := by decide +kernel
  exact check ⟨r%20,Nat.mod_lt _ (by decide)⟩ e

private theorem rank_interval {r : Nat} (h : r^2%20=9) :
    2*r+4 ≤ 10*rank r ∧ 10*rank r ≤ 2*r+6 := by
  have e := Nat.mod_add_div r 20
  rcases residue h with h | h | h | h <;>
    simp [rank,slot,h] <;> omega

private theorem rank_strict {r t : Nat} (hr : r^2%20=9) (ht : t^2%20=9)
    (lt : r<t) : rank r < rank t := by
  have er := Nat.mod_add_div r 20
  have et := Nat.mod_add_div t 20
  have qr : r/20 ≤ t/20 := Nat.div_le_div_right (Nat.le_of_lt lt)
  have diff : r/20=t/20 → r%20 < t%20 := by omega
  rcases residue hr with a|a|a|a <;> rcases residue ht with b|b|b|b <;>
    simp [rank,slot,a,b] at * <;> omega

/-- For step forty and anchor class 49, any k≥13 square hits violate
the quadratic span bound, including when the first hit is on the
negative side of the anchor. -/
theorem wide_at_step40 {k : Nat} (hk : 13≤k)
    (b : Int) (hb : b % 20 = 9) (x r : Nat → Nat)
    (inc : ∀ i, i+1<k → x i < x (i+1))
    (root : ∀ i, i<k → ((r i):Int)^2=b+40*(x i:Int)) :
    3*k*k-2*k < 8*(x (k-1)-x 0) := by
  have res (i : Nat) (hi:i<k) : (r i)^2%20=9 := by
    have e := congrArg (fun t : Int => t%20) (root i hi)
    rw [← Int.natCast_pow] at e
    change ((r i ^ 2 : Nat):Int) % ((20:Nat):Int) = _ at e
    rw [← Int.natCast_emod] at e
    exact Int.ofNat_inj.mp (e.trans (by omega))
  have lo : ∀ i, i<k → rank (r 0)+i≤rank (r i) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi
      have step := inc i hi
      have h₀ := root i (by omega)
      have h₁ := root (i+1) hi
      have rl : r i < r (i+1) := by
        by_cases z : r i < r (i+1)
        · exact z
        · exfalso
          have p := Nat.pow_le_pow_left (show r (i+1) ≤ r i by omega) 2
          have p' : ((r (i+1)):Int)^2 ≤ ((r i):Int)^2 := by
            rw [← Int.natCast_pow,← Int.natCast_pow]
            exact Int.ofNat_le.mpr p
          rw [h₀,h₁] at p'
          omega
      have s := rank_strict (res i (by omega)) (res (i+1) hi) rl
      have p := ih (by omega)
      omega
  let U : Int := r (k-1)
  let T : Int := r 0
  let K : Int := k
  have hfirst : 3≤T := by
    have e := Nat.mod_le (r 0) 20
    rcases residue (res 0 (by omega)) with a|a|a|a <;> rw [a] at e <;>
      dsimp [T] <;> omega
  have hdiff : 5*K-6 ≤ U-T := by
    have e := lo (k-1) (by omega)
    have a := (rank_interval (res 0 (by omega))).1
    have c := (rank_interval (res (k-1) (by omega))).2
    dsimp [K,U,T]
    omega
  have hsum : 5*K ≤ U+T := by omega
  have nn₁ : 0 ≤ 5*K-6 := by dsimp [K]; omega
  have nn₂ : 0 ≤ U+T := by dsimp [U,T]; omega
  have mul₁ := Int.mul_le_mul_of_nonneg_right hdiff nn₂
  have mul₂ := Int.mul_le_mul_of_nonneg_left hsum nn₁
  have m := Int.le_trans mul₂ mul₁
  have left : (5*K-6)*(5*K) = 25*(K*K)-30*K := by grind
  have right : (U-T)*(U+T)=U^2-T^2 := by grind
  rw [left,right] at m
  dsimp [U,T] at m
  rw [root (k-1) (by omega),root 0 (by omega)] at m
  have p := Int.mul_nonneg (show 0≤K by dsimp [K]; omega)
    (show 0≤K-13 by dsimp [K]; omega)
  rw [Int.mul_sub,show K*13=13*K from Int.mul_comm _ _] at p
  have lt : 3*(K*K)-2*K<8*((x (k-1):Int)-(x 0:Int)) := by omega
  have xmono : ∀ i, i<k → x 0≤x i := by
    intro i; induction i with
    | zero => omega
    | succ i ih => intro h; exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (inc i h))
  have xle : x 0 ≤ x (k-1) := xmono _ (by omega)
  have kn : 2*k≤3*k*k := by
    have p := Nat.mul_le_mul_right k (show 2≤3*k by omega)
    simpa only [Nat.mul_assoc] using p
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_sub kn,Int.natCast_sub xle,Int.natCast_mul]
  dsimp [K] at lt
  rw [← Int.mul_assoc] at lt
  exact lt
end StrongRudin.Quartet.Pilot01211.LongGap

#print axioms StrongRudin.Quartet.Pilot01211.LongGap.wide_at_step40

namespace StrongRudin.Quartet.Pilot01211.LongGap

/-- Classify every admissible dilation of the third multiple across
the 97-term window, using the actual anchor square and primitive step. -/
theorem classify_third_in_97 {q b g r : Nat}
    (hq : 0<q) (hg : 0<g) (gmax : g≤8)
    (h8 : q%8=0) (prim : Nat.Coprime b q) (rel : 120*b=49*(q*g))
    (sq : r*r=b) (hne : q≠24) :
    (g=1 ∧ q=120 ∧ b=49) ∨ (g=3 ∧ q=40 ∧ b=49) := by
  let s := (q*g)/120
  have eq : q*g=120*s := by dsimp [s]; omega
  have eb : b=49*s := by omega
  have hs : 0<s := by have hp := Nat.mul_pos hq hg; omega
  have d : s ∣ q*g := ⟨120, by rw [eq, Nat.mul_comm 120 s]⟩
  have db : s ∣ b := ⟨49, by rw [eb, Nat.mul_comm 49 s]⟩
  obtain ⟨h,hg'⟩ := (Nat.Coprime.coprime_dvd_left db prim).dvd_of_dvd_mul_left d
  have hh : 0<h := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hg'
    omega
  have eh : q*h=120 := by
    apply Nat.mul_left_cancel hs
    calc
      s*(q*h) = q*(s*h) := by rw [Nat.mul_left_comm]
      _ = q*g := by rw [← hg']
      _ = s*120 := by rw [eq,Nat.mul_comm]
  have pp : Nat.gcd (49*s) q = 1 := by rw [← eb]; exact prim
  have sle : s≤g := by rw [hg']; exact Nat.le_mul_of_pos_right _ hh
  have hle : h≤g := by rw [hg']; exact Nat.le_mul_of_pos_left _ hs
  have qle : q≤120 := by rw [← eh]; exact Nat.le_mul_of_pos_right _ hh
  have odd : s%2=1 := by
    by_cases H : s%2=1
    · exact H
    · exfalso
      have e : 2 ∣ s := by omega
      have sq' : 2 ∣ 49*s := Nat.dvd_mul_left_of_dvd e _
      have qq : 2 ∣ q := by omega
      have ng := Nat.dvd_gcd sq' qq
      rw [pp] at ng
      omega
  have rr : r<20 := by
    by_cases H : r<20
    · exact H
    · have hx : 20≤r := by omega
      have p := Nat.mul_le_mul hx hx
      rw [sq,eb] at p
      omega
  have vals : ∀ S : Fin 9, ∀ R : Fin 20, S.val%2=1 → R.val*R.val=49*S.val → S.val=1 := by
    decide +kernel
  have s1 : s=1 := vals ⟨s,by omega⟩ ⟨r,rr⟩ odd (by rw [sq,eb])
  have table : ∀ H : Fin 9, ∀ Q : Fin 121,
      Q.val*H.val=120 → Q.val%8=0 → Q.val≠24 →
      (H.val=1 ∧ Q.val=120) ∨ (H.val=3 ∧ Q.val=40) := by decide +kernel
  rcases table ⟨h,by omega⟩ ⟨q,by omega⟩ eh h8 hne with ⟨hh,hq⟩ | ⟨hh,hq⟩
  · change h=1 at hh
    exact Or.inl ⟨by simp [hg',s1,hh],hq,by simp [eb,s1]⟩
  · change h=3 at hh
    exact Or.inr ⟨by simp [hg',s1,hh],hq,by simp [eb,s1]⟩

end StrongRudin.Quartet.Pilot01211.LongGap

#print axioms StrongRudin.Quartet.Pilot01211.LongGap.classify_third_in_97

namespace StrongRudin.Quartet.Pilot01211.LongGap

/-- The step-forty case really has a stride-12 chain of nine hits
containing raw quartet (1,4,7,34). The anchor condition cannot be
replaced by claiming this quartet or the nine-hit chain is impossible. -/
def shortOffsets : Array Nat := #[0,1,4,7,13,18,27,34,46]
def shortRoots : Array Nat := #[3,7,13,17,23,27,33,37,43]

theorem nine_hit_control :
    (∀ i : Fin 9, shortRoots[i.val]!^2 = 9+40*shortOffsets[i.val]! ∧
      shortOffsets[i.val]!≤12*i.val) ∧
    (∀ i j : Fin 9, i.val<j.val → shortOffsets[i.val]! < shortOffsets[j.val]!) ∧
    (shortOffsets[1]! = 1 ∧ shortOffsets[2]! = 4 ∧
      shortOffsets[3]! = 7 ∧ shortOffsets[7]! = 34) := by
  decide +kernel

end StrongRudin.Quartet.Pilot01211.LongGap

#print axioms StrongRudin.Quartet.Pilot01211.LongGap.nine_hit_control

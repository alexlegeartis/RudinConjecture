import Lean

namespace StrongRudin.ThirdTailSpan

/-- An integer certificate for the difference of two roots, without
real square roots. The same nonnegative intercept occurs in both hits. -/
theorem span_of_indices {a q x y u v lo hi M : Nat}
    (hq : 0<q) (ord : x≤y) (hu : lo≤u) (hv : v≤hi)
    (hx : x^2=a+q*u) (hy : y^2=a+q*v)
    (cert : (hi-lo-M)^2≤4*M*lo) :
    (y-x)^2≤q*M := by
  by_cases small : (y-x)^2≤q*M
  · exact small
  · let S := y-x
    have eq : y=x+S := by dsimp [S]; omega
    have bad : q*M<S^2 := by dsimp [S]; omega
    have uv : u≤v := by
      have HH := Nat.pow_le_pow_left ord 2
      rw [hx,hy] at HH
      exact Nat.le_of_mul_le_mul_left (by omega : q*u≤q*v) hq
    have cube : q*(v-u)=S^2+2*x*S := by
      have h : q*(v-u)+x^2=y^2 := by
        rw [hx,hy,Nat.mul_sub_left_distrib]
        have hz := Nat.mul_le_mul_left q uv
        omega
      rw [eq] at h
      have e : (x+S)^2 = x^2+S^2+2*x*S := by grind
      rw [e] at h
      omega
    have Mv : M≤v-u := by
      have m : q*M≤q*(v-u) := by omega
      exact Nat.le_of_mul_le_mul_left m hq
    let G := v-u-M
    have hG : q*G>2*x*S := by
      have eq : (v-u)-M=G := rfl
      have z : q*G+q*M=q*(v-u) := by
        have H : G+M = v-u := by dsimp [G]; omega
        rw [←Nat.mul_add,H]
      omega
    have up : G≤hi-lo-M := by dsimp [G]; omega
    have uh := Nat.pow_le_pow_left up 2
    have strong := Nat.pow_lt_pow_left hG (by decide : 2≠0)
    have lhs : (2*x*S)^2=4*x^2*S^2 := by grind
    have rhs : (q*G)^2=q^2*G^2 := by grind
    rw [lhs,rhs] at strong
    have goal : 4*x^2*S^2<q^2*(4*M*lo) :=
      Nat.lt_of_lt_of_le strong (Nat.mul_le_mul_left _ (Nat.le_trans uh cert))
    have lx : q*lo≤x^2 := by
      rw [hx]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hu) (by omega)
    have m := Nat.mul_le_mul (Nat.mul_le_mul_left 4 lx) (Nat.le_of_lt bad)
    have eq1 : 4*(q*lo)*(q*M)=q^2*(4*M*lo) := by grind
    rw [eq1] at m
    omega

def R (n : Nat) : Nat := 3*n+(if n%2=0 then 1 else 2)
def I (n : Nat) : Nat := (R n)^2/24

set_option maxRecDepth 100000 in
theorem nine_tail_cert {K : Nat} (lo : 13≤K) (hi : K≤248) :
    (I (K-1)-I (K-9)-25)^2≤4*25*I (K-9) := by
  have c : ∀ n : Fin 249, 13≤n.val →
      (I (n.val-1)-I (n.val-9)-25)^2≤4*25*I (n.val-9) := by decide +kernel
  exact c ⟨K,by omega⟩ lo

set_option maxRecDepth 100000 in
theorem seventeen_tail_cert {K : Nat} (lo : 22≤K) (hi : K≤248) :
    (I (K-1)-I (K-17)-98)^2≤4*98*I (K-17) := by
  have c : ∀ n : Fin 249, 22≤n.val →
      (I (n.val-1)-I (n.val-17)-98)^2≤4*98*I (n.val-17) := by decide +kernel
  exact c ⟨K,by omega⟩ lo

/-- Use monotonicity of indices for 9,10,11, and forbid four
consecutive squares in the initial positions of the 12-hit case. -/
def earlyLower (K : Nat) : Nat := if K=12 then 4 else K-9

theorem early_tail_cert {K : Nat} (lo : 9≤K) (hi : K≤12) :
    (I (K-1)-earlyLower K-27)^2≤4*27*earlyLower K := by
  have c : ∀ n : Fin 13, 9≤n.val →
      (I (n.val-1)-earlyLower n.val-27)^2≤4*27*earlyLower n.val := by decide +kernel
  exact c ⟨K,by omega⟩ lo

end StrongRudin.ThirdTailSpan

#print axioms StrongRudin.ThirdTailSpan.span_of_indices
#print axioms StrongRudin.ThirdTailSpan.nine_tail_cert
#print axioms StrongRudin.ThirdTailSpan.seventeen_tail_cert
#print axioms StrongRudin.ThirdTailSpan.early_tail_cert

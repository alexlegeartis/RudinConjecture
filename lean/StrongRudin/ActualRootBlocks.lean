import StrongRudin.ThirdShortIntIngress

/-! Certify the literal arithmetic of a RootData prime label in Lean
core. The only prime interface is gcd(p,z)=1 when p does not divide z.
No factorization library or replacement RootData type is introduced. -/
namespace StrongRudin.ThirdShortModel.ActualRootBlocks

def rootSign (w : Nat) (x b : Int) : Bool :=
  decide ((2*(w:Int))∣x-b)

private theorem peer_parity {x b : Int} (h : (4:Int)∣x^2-b^2) :
    (2:Int)∣x-b := by
  have ez : (x^2-b^2)%2=0 := Int.emod_eq_zero_of_dvd
    (Int.dvd_trans (by decide : (2:Int)∣4) h)
  rw [Int.sub_emod] at ez
  have pow_mod (r : Int) : r^2%2=(r%2)^2%2 := by
    rw [show r^2=r*r by grind, show (r%2)^2=(r%2)*(r%2) by grind]
    exact Int.mul_emod r r 2
  rw [pow_mod x,pow_mod b] at ez
  have even (r : Int) : r%2=0 ∨ r%2=1 := by
    have lo := Int.emod_nonneg r (by decide : (2:Int)≠0)
    have hi := Int.emod_lt_of_pos r (by decide : (0:Int)<2)
    omega
  apply Int.dvd_of_emod_eq_zero
  rw [Int.sub_emod]
  rcases even x with ex|ex <;> rcases even b with eb|eb <;> rw [ex,eb] at ez ⊢ <;>
    simp_all only [Int.zero_pow (by decide : (2:Nat)≠0),Int.one_pow] <;> omega

private theorem product_halved {x b Q n : Int} (h : x^2=b^2+4*Q*n) :
    ∃ u : Int, x-b=2*u ∧ x+b=2*(u+b) ∧ u*(u+b)=Q*n := by
  have d : (4:Int)∣x^2-b^2 := ⟨Q*n,by rw [h]; grind⟩
  obtain ⟨u,hu⟩ := peer_parity d
  have hu' : x+b=2*(u+b) := by omega
  refine ⟨u,hu,hu',?_⟩
  apply Int.eq_of_mul_eq_mul_left (a:=4) (by decide)
  calc
    4*(u*(u+b))=(2*u)*(2*(u+b)) := by grind
    _ = (x-b)*(x+b) := by rw [← hu,← hu']
    _ = x^2-b^2 := by grind
    _ = 4*(Q*n) := by rw [h]; grind

private theorem not_prime_divisor_of_anchor {a b Q p : Int} (hp : 2≤p)
    (div : p∣Q) (gcd : Int.gcd a (4*Q)=1) (base : b^2=a) : ¬ p∣b := by
  intro bad
  have da : p∣a := by rw [← base,Int.pow_succ,Int.pow_one]; exact Int.dvd_mul_of_dvd_left bad
  have dq : p∣4*Q := Int.dvd_mul_of_dvd_right div
  have d1 := (Int.gcd_eq_one_iff.mp gcd) p da dq
  have h := Int.le_of_dvd (by decide : (0:Int)<1) d1
  omega

private theorem cancel_power {p u v : Int} {e : Nat}
    (co : Int.gcd p u=1) (h : p^e∣u*v) :
    p^e∣v := by
  have c := Int.gcd_pow_left_of_gcd_eq_one (k:=e) co
  have q := (Int.dvd_gcd_mul_iff_dvd_mul (k:=p^e) (n:=u) (m:=v)).mpr h
  rwa [c,Int.ofNat_one,Int.one_mul] at q

/-- This is the exact signed block condition of IntSource, derived
from the actual square and primitive gcd, not required of the caller.
The derivation works at p=2 as well as at all odd primes. -/
theorem signed_of_actual_square {x b a : Int} {Q p e n : Nat}
    (hp : 2≤p) (pQ : p∣Q) (blockQ : p^e∣Q)
    (primeGcd : ∀ z : Int, ¬ (p:Int)∣z → Int.gcd (p:Int) z=1)
    (prim : Int.gcd a (4*(Q:Int))=1) (base : b^2=a)
    (hit : x^2=a+4*(Q:Int)*(n:Int)) :
    (2*((p^e:Nat):Int))∣x-(if rootSign (p^e) x b then (1:Int) else -1)*b := by
  have pe : ¬(p:Int)∣b := not_prime_divisor_of_anchor (by omega)
    (Int.ofNat_dvd.mpr pQ) prim base
  obtain ⟨u,eu,ep,prod⟩ := product_halved (base ▸ hit)
  have mul : (p:Int)^e∣u*(u+b) := by
    rw [prod,← Int.natCast_pow]
    exact Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr blockQ)
  by_cases f : (2*((p^e:Nat):Int))∣x-b
  · have bits : rootSign (p^e) x b=true := decide_eq_true f
    rw [bits]
    change 2*((p^e:Nat):Int)∣x-1*b
    simpa only [Int.one_mul] using f
  · have left : ¬ (p:Int)^e∣u := by
      intro bad
      apply f
      rw [eu,Int.natCast_pow]
      exact Int.mul_dvd_mul_left 2 bad
    have right : (p:Int)^e∣u+b := by
      by_cases du : (p:Int)∣u
      · have other : ¬ (p:Int)∣u+b := by
          intro dv
          have k := Int.dvd_sub dv du
          have eq : u+b-u=b := by omega
          rw [eq] at k
          exact pe k
        have E : (p:Int)^e∣(u+b)*u := by rwa [Int.mul_comm (u+b) u]
        exact False.elim (left (cancel_power (primeGcd (u+b) other) E))
      · exact cancel_power (primeGcd u du) mul
    have E : 2*((p^e:Nat):Int)∣x+b := by
      rw [ep,Int.natCast_pow]
      exact Int.mul_dvd_mul_left 2 right
    simpa only [rootSign,decide_eq_false f,Bool.false_eq_true,if_false,Int.neg_one_mul,
      Int.sub_neg] using E

/-- Half-gap from two original signed roots, with exactly one factor
2 removed. The Nat difference is valid because the roots are ordered. -/
theorem half_gap_of_common_sign {x y b s : Int} {w : Nat}
    (x0 : 0≤x) (xy : x≤y)
    (hx : 2*(w:Int)∣x-s*b) (hy : 2*(w:Int)∣y-s*b) :
    w∣(y.toNat-x.toNat)/2 := by
  have dy : 0≤y := by omega
  have xC := Int.toNat_of_nonneg x0
  have yC := Int.toNat_of_nonneg dy
  have diff : ((y.toNat-x.toNat:Nat):Int)=y-x := by
    have L : x.toNat≤y.toNat := by omega
    rw [Int.natCast_sub L,yC,xC]
  have E := Int.dvd_sub hy hx
  have e : y-s*b-(x-s*b)=y-x := by grind
  rw [e,← diff] at E
  have dn : 2*w∣y.toNat-x.toNat := by
    apply Int.ofNat_dvd.mp
    rw [Int.natCast_mul]
    exact E
  obtain ⟨k,hk⟩ := dn
  refine ⟨k,?_⟩
  rw [hk,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]

/-- Exact list of the actual prime power labels, with no inverse map
from block values to labels required. -/
def blocks (labels : List Nat) (e : Nat→Nat) : List Nat :=
  labels.map fun p => p^(e p)

theorem blocks_pairwise {labels : List Nat} {e : Nat→Nat}
    (h : labels.Pairwise Nat.Coprime) :
    (blocks labels e).Pairwise Nat.Coprime := by
  unfold blocks
  rw [List.pairwise_map]
  exact h.imp (fun {a b} hp => hp.pow (e a) (e b))

theorem blocks_weights {labels : List Nat} {e : Nat→Nat}
    (p : ∀ t∈labels, 2≤t) (pos : ∀ t∈labels, 0<e t) :
    ∀ w∈blocks labels e, 2≤w := by
  intro w hw
  obtain ⟨t,tin,rfl⟩ := List.mem_map.mp hw
  have ht := p t tin
  have he := pos t tin
  calc
    2≤t := ht
    _ = t^1 := (Nat.pow_one t).symm
    _ ≤ t^e t := Nat.pow_le_pow_right (by omega) (by omega)


/-- Signed IntSource field for the exact image of the list of prime
labels. Weight keys may be used directly, with no choice of an inverse. -/
theorem signed_block_list_of_actual {K Q : Nat} {a b : Int}
    {x : Fin K→Int} {n : Fin K→Nat} {labels : List Nat} {e : Nat→Nat}
    (p2 : ∀ p∈labels, 2≤p) (pQ : ∀ p∈labels, p∣Q)
    (powerQ : ∀ p∈labels, p^e p∣Q)
    (primeGcd : ∀ p∈labels, ∀ z : Int, ¬ (p:Int)∣z → Int.gcd (p:Int) z=1)
    (prim : Int.gcd a (4*(Q:Int))=1) (base : b^2=a)
    (hits : ∀ i, (x i)^2=a+4*(Q:Int)*(n i:Int)) :
    ∀ w∈blocks labels e, ∀ i : Fin K,
      2*(w:Int)∣x i-(if rootSign w (x i) b then (1:Int) else -1)*b := by
  intro w hw i
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp hw
  exact signed_of_actual_square (p2 p mp) (pQ p mp) (powerQ p mp) (primeGcd p mp)
    prim base (hits i)

/-- A signed weight table on the original integer roots immediately
gives the natural half-gap condition on those same roots. -/
theorem half_gap_of_equal_bits {K w : Nat} {x : Fin K→Int} {b : Int}
    {i j : Fin K} (xi : 0≤x i) (cmp : x i≤x j)
    (signed : ∀ k : Fin K, 2*(w:Int)∣x k-(if rootSign w (x k) b then (1:Int) else -1)*b)
    (same : rootSign w (x i) b=rootSign w (x j) b) :
    w∣((x j).toNat-(x i).toNat)/2 := by
  have hi := signed i
  have hj := signed j
  rw [same] at hi
  exact half_gap_of_common_sign xi cmp hi hj

end StrongRudin.ThirdShortModel.ActualRootBlocks

#print axioms StrongRudin.ThirdShortModel.ActualRootBlocks.signed_of_actual_square
#print axioms StrongRudin.ThirdShortModel.ActualRootBlocks.half_gap_of_common_sign
#print axioms StrongRudin.ThirdShortModel.ActualRootBlocks.blocks_pairwise
#print axioms StrongRudin.ThirdShortModel.ActualRootBlocks.blocks_weights

#print axioms StrongRudin.ThirdShortModel.ActualRootBlocks.signed_block_list_of_actual
#print axioms StrongRudin.ThirdShortModel.ActualRootBlocks.half_gap_of_equal_bits

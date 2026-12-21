import Std
namespace StrongRudin.OddChord
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 40000

def wheel : List Nat := [2,3,5,7,11,13] ++ ((List.range 1700).filter
   (fun x => 13 < x && Nat.gcd x 30030 == 1))
def weight (i : Nat) := ((wheel.take i).prod).log2
def oddprod (l : Nat) := (wheel.tail.take (l-6)).prod
def lowSq (l : Nat) := 4^(l-7) * (oddprod l)^12
def extra (k a : Nat) := (3*a+(k-2))/(k-1)
def highSq (l a e : Nat) := l^l*23064^42*4^(3*a+e)
def improves (k i j : Nat) := (j-1) * ((weight i)^2 + k*256) < k*(weight i)^2

structure BandInput (k s r q : Nat) : Prop where
  size : k ≤ 8*(s-1)
  span : r ≤ s+1
  trace : ∀ i, i ≤ s → k*(weight i)^2 ≤ r*((weight i)^2 + k*256)
  minor : ∀ l a e, 7 ≤ l → l+2 ≤ r → q ≤ 2^a → 3*a ≤ e*(k-1) →
        lowSq l ≤ highSq l a e

variable {k s r q : Nat}
theorem boost (h : BandInput k s r q) {i j : Nat} (inS : i ≤ s) (ok : improves k i j) :
    j ≤ r := by
  have t := h.trace i inS
  have u := Nat.lt_of_lt_of_le ok t
  by_cases v : j ≤ r
  · exact v
  · have w : r ≤ j-1 := by omega
    exact False.elim ((Nat.not_lt_of_ge (Nat.mul_le_mul_right _ w)) u)

theorem certify (h : BandInput k s r q) (l a : Nat) (l7 : 7 ≤ l)
    (hi : l+2 ≤ r) (ex : 3*a ≤ extra k a*(k-1))
    (gap : highSq l a (extra k a) < lowSq l) : 2^a < q := by
  apply Nat.gt_of_not_le
  intro lo
  exact (Nat.not_le_of_gt gap) (h.minor l a _ l7 hi lo ex)

theorem floor145 (h : BandInput 145 s r q) : 2^1748 < q := by
  have ks := h.size
  have rs := h.span
  have b0 := boost h (i:=20) (j:=26) (by omega) (by unfold improves; decide +kernel)
  have b1 := boost h (i:=25) (j:=41) (by omega) (by unfold improves; decide +kernel)
  have b2 := boost h (i:=40) (j:=84) (by omega) (by unfold improves; decide +kernel)
  have b3 := boost h (i:=83) (j:=131) (by omega) (by unfold improves; decide +kernel)
  have b4 := boost h (i:=130) (j:=140) (by omega) (by unfold improves; decide +kernel)
  have b5 := boost h (i:=139) (j:=141) (by omega) (by unfold improves; decide +kernel)
  exact certify h 139 1748 (by decide) b5 (by decide +kernel) (by decide +kernel)

theorem floor168 (h : BandInput 168 s r q) : 2^2179 < q := by
  have ks := h.size
  have rs := h.span
  have b0 := boost h (i:=22) (j:=33) (by omega) (by unfold improves; decide +kernel)
  have b1 := boost h (i:=32) (j:=67) (by omega) (by unfold improves; decide +kernel)
  have b2 := boost h (i:=66) (j:=137) (by omega) (by unfold improves; decide +kernel)
  have b3 := boost h (i:=136) (j:=162) (by omega) (by unfold improves; decide +kernel)
  have b4 := boost h (i:=161) (j:=164) (by omega) (by unfold improves; decide +kernel)
  exact certify h 162 2179 (by decide) b4 (by decide +kernel) (by decide +kernel)

theorem floor196 (h : BandInput 196 s r q) : 2^2658 < q := by
  have ks := h.size
  have rs := h.span
  have b0 := boost h (i:=26) (j:=48) (by omega) (by unfold improves; decide +kernel)
  have b1 := boost h (i:=47) (j:=120) (by omega) (by unfold improves; decide +kernel)
  have b2 := boost h (i:=119) (j:=185) (by omega) (by unfold improves; decide +kernel)
  have b3 := boost h (i:=184) (j:=192) (by omega) (by unfold improves; decide +kernel)
  have b4 := boost h (i:=191) (j:=193) (by omega) (by unfold improves; decide +kernel)
  exact certify h 191 2658 (by decide) b4 (by decide +kernel) (by decide +kernel)

theorem floor220 (h : BandInput 220 s r q) : 2^3185 < q := by
  have ks := h.size
  have rs := h.span
  have b0 := boost h (i:=29) (j:=62) (by omega) (by unfold improves; decide +kernel)
  have b1 := boost h (i:=61) (j:=161) (by omega) (by unfold improves; decide +kernel)
  have b2 := boost h (i:=160) (j:=213) (by omega) (by unfold improves; decide +kernel)
  have b3 := boost h (i:=212) (j:=217) (by omega) (by unfold improves; decide +kernel)
  exact certify h 215 3185 (by decide) b3 (by decide +kernel) (by decide +kernel)

theorem floor248 (h : BandInput 248 s r q) : 2^3760 < q := by
  have ks := h.size
  have rs := h.span
  have b0 := boost h (i:=32) (j:=77) (by omega) (by unfold improves; decide +kernel)
  have b1 := boost h (i:=76) (j:=201) (by omega) (by unfold improves; decide +kernel)
  have b2 := boost h (i:=200) (j:=243) (by omega) (by unfold improves; decide +kernel)
  have b3 := boost h (i:=242) (j:=245) (by omega) (by unfold improves; decide +kernel)
  exact certify h 243 3760 (by decide) b3 (by decide +kernel) (by decide +kernel)

#print axioms floor145
#print axioms floor168
#print axioms floor196
#print axioms floor220
#print axioms floor248
end StrongRudin.OddChord

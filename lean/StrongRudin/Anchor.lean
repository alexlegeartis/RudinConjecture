import StrongRudin.Window
import Mathlib.Data.Nat.Sqrt

/-! The small-multiplier test. A reduced rational slope recovers the
original progression at one hit, up to orientation. The two sides need
only the closest 247 positive distances in each direction. -/
namespace StrongRudin
open RudinABC Finset

namespace Anchor

/-- The radius in the program is the largest admissible span. -/
def radius : ℕ := (3*248*248-2*248)/8

/-- The two lists include zero at index zero. -/
def Fits (q b : ℤ) : Prop :=
  let L := squareIndices (radius+1) (-q) b
  let R := squareIndices (radius+1) q b
  ∃ (i : Fin L.card) (j : Fin R.card),
    let k := i.val+j.val+1
    13 ≤ k ∧ k ≤ 248 ∧
    8 * (L.orderEmbOfFin rfl i + R.orderEmbOfFin rfl j) ≤ 3*k*k - 2*k

/-- If a list contains t distinct entries up to d, its t-th smallest
entry is at most d. The injection need not respect the ordering. -/
theorem closest {S T : Finset ℕ} {d : ℕ} (hs : S.Nonempty)
    (f : ℕ → ℕ) (hf : ∀ x ∈ S, f x ∈ T ∧ f x ≤ d)
    (inj : Set.InjOn f S) :
    ∃ i : Fin T.card, i.val+1 = S.card ∧ T.orderEmbOfFin rfl i ≤ d := by
  have hp := card_pos.mpr hs
  have hle := card_le_card_of_injOn f (show Set.MapsTo f S T from fun x h => (hf x h).1) inj
  let i : Fin T.card := ⟨S.card-1,by omega⟩
  refine ⟨i, by dsimp [i]; omega, ?_⟩
  by_contra! bad
  let g := fun j => if hj : j < T.card then T.orderEmbOfFin rfl ⟨j,hj⟩ else 0
  have sub : Set.MapsTo f S ((range i.val).image g) := by
    intro x hx
    obtain ⟨hm,hd⟩ := hf x hx
    have hm' : f x ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact hm
    obtain ⟨j,hj⟩ := hm'
    have lt := (T.orderEmbOfFin rfl).lt_iff_lt.mp (hj.trans_le hd |>.trans_lt bad)
    exact mem_image.mpr ⟨j.val,mem_range.mpr lt,by simpa [g] using hj⟩
  have := (card_le_card_of_injOn f sub inj).trans (card_image_le.trans (card_range _).le)
  dsimp [i] at this
  omega

/-- Uniqueness of the reduced positive numerator and denominator.
The numerator here is taken in absolute value. -/
theorem recover {q b n d : ℤ} (hq : 0 < q) (hn : 0 < n)
    (hb : IsCoprime b q) (hd : IsCoprime d n) (e : n*b = q*d) :
    n = q ∧ d = b := by
  have nq := hd.symm.dvd_of_dvd_mul_right (show n ∣ q*d by rw [← e]; exact dvd_mul_right _ _)
  have qn := hb.symm.dvd_of_dvd_mul_right (show q ∣ n*b by rw [e]; exact dvd_mul_right _ _)
  obtain rfl := Int.dvd_antisymm hn.le hq.le nq qn
  exact ⟨rfl, (mul_left_cancel₀ hn.ne' e).symm⟩

theorem quadratic_span {N K : ℕ} (h : bench N < K) (hu : K < 249) :
    N ≤ radius ∧ 8*N ≤ 3*K*K - 2*K := by
  have le := span_bound h
  have hk : 0 < K := Nat.zero_lt_of_lt h
  have rad := le.trans (idx_strict.monotone (show K-1 ≤ 247 by omega))
  have p : root (K-1)+1 ≤ 3*K := by unfold root; split <;> omega
  refine ⟨rad.trans (by decide), ?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 3*K ≠ 0 by omega)
  have sq := Nat.pow_le_pow_left (show root (K-1) ≤ m by omega) 2
  have eq : (3*K)^2+1 = m^2+2*(3*K) := by rw [hm,Nat.succ_eq_add_one]; ring
  have : 2*K+8*N ≤ 3*K*K := by nlinarith [root_identity (K-1)]
  omega

/-- Every hit of the original progression passes the two-sided test.
Both the step and the origin are kept in the statement. -/
theorem fits {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (hu : K < 249) {b : ℕ} (hb : b ∈ squareIndices N q a) :
    Fits q (a+q*b) := by
  let S := squareIndices N q a
  let L := S.filter (fun n => n ≤ b)
  let R := S.filter (fun n => b ≤ n)
  have hbn := ((mem_squareIndices ..).mp hb).1
  obtain ⟨rad,span⟩ := quadratic_span h.excess hu
  have hL : L.Nonempty := ⟨b,mem_filter.mpr ⟨hb,le_rfl⟩⟩
  have hR : R.Nonempty := ⟨b,mem_filter.mpr ⟨hb,le_rfl⟩⟩
  have hsum : L.card + R.card = K+1 := by
    have u : L ∪ R = S := by
      ext x
      simp only [L,R,mem_union,mem_filter]
      exact ⟨fun hx => hx.elim And.left And.left,fun hx =>
        (le_total x b).imp (And.intro hx) (And.intro hx)⟩
    have w : L ∩ R = {b} := by
      ext x
      simp only [L,R,mem_inter,mem_filter,mem_singleton]
      exact ⟨fun hx => le_antisymm hx.1.2 hx.2.2,fun hx => by
        subst x; exact ⟨⟨hb,le_rfl⟩,hb,le_rfl⟩⟩
    rw [← card_union_add_card_inter,u,w,card_singleton,show S.card=K from h.count]
  have l (n) (hn : n ∈ L) :
      b-n ∈ squareIndices (radius+1) (-q) (a+q*b) ∧ b-n ≤ b := by
    obtain ⟨hs,le⟩ := mem_filter.mp hn
    refine ⟨(mem_squareIndices ..).mpr ⟨by omega,?_⟩,by omega⟩
    rw [Nat.cast_sub le,show -q*((b:ℤ)-n)+(a+q*b)=q*n+a by ring]
    exact ((mem_squareIndices ..).mp hs).2
  have r (n) (hn : n ∈ R) :
      n-b ∈ squareIndices (radius+1) q (a+q*b) ∧ n-b ≤ N-1-b := by
    obtain ⟨hs,le⟩ := mem_filter.mp hn
    obtain ⟨lt,sq⟩ := (mem_squareIndices ..).mp hs
    refine ⟨(mem_squareIndices ..).mpr ⟨by omega,?_⟩,by omega⟩
    rw [Nat.cast_sub le,show q*((n:ℤ)-b)+(a+q*b)=q*n+a by ring]
    exact sq
  obtain ⟨i,hi,li⟩ := closest hL (b-·) l (by
    intro x hx y hy ee
    have := (mem_filter.mp (show x ∈ L from hx)).2
    have := (mem_filter.mp (show y ∈ L from hy)).2
    dsimp at ee; omega)
  obtain ⟨j,hj,rj⟩ := closest hR (·-b) r (by
    intro x hx y hy ee
    have := (mem_filter.mp (show x ∈ R from hx)).2
    have := (mem_filter.mp (show y ∈ R from hy)).2
    dsimp at ee; omega)
  refine ⟨i,j,?_⟩
  dsimp only
  rw [show i.val+j.val+1 = K by omega]
  exact ⟨h.many,by omega,by omega⟩

/-- A reduced exact slope surviving the modular sieve must pass all
the step and span tests if it really came from a short progression. -/
theorem necessary {N K : ℕ} {q a n d : ℤ} (h : Short N K q a)
    (h8 : 8 ∣ q) (hu : K < 249) {b : ℕ}
    (hb : b ∈ squareIndices N q a) (hn : 0 < n)
    (hd : IsCoprime d n) (e : n*(a+q*b) = q*d) :
    8 ∣ n ∧ n ≠ 24 ∧ Fits n d := by
  obtain ⟨rfl,rfl⟩ := recover h.positive hn (h.primitive.add_mul_left_left b) hd e
  exact ⟨h8,h.ne24,fits h hu hb⟩

/-- The executable local test uses exact square roots and integer arithmetic. -/
def isSq (x : ℤ) : Bool :=
  decide (0 ≤ x ∧ x.toNat = x.toNat.sqrt * x.toNat.sqrt)

theorem isSq_iff (x : ℤ) : isSq x = true ↔ IsSquare x := by
  rw [isSq, decide_eq_true_eq]
  by_cases h : 0 ≤ x
  · have t : IsSquare x ↔ IsSquare x.toNat := by
      rw [← isSquare_intNatCast_iff, Int.toNat_of_nonneg h]
    rw [t, and_iff_right h]
    constructor
    · exact fun he => ⟨_,he⟩
    · rintro ⟨n,hn⟩
      rw [hn, Nat.sqrt_eq]
  · refine iff_of_false (fun ht => h ht.1) ?_
    rintro ⟨n,hn⟩
    exact h (hn.symm ▸ mul_self_nonneg n)

def side (q b : ℤ) : List ℕ :=
  (((range (radius+1)).filter fun i : ℕ => isSq (q*i+b)).sort).take 248

def scan (q b : ℤ) : Bool :=
  let L := side (-q) b
  let R := side q b
  (List.range L.length).any fun i =>
    (List.range R.length).any fun j =>
      let k := i+j+1
      decide (13 ≤ k ∧ k ≤ 248 ∧
        8 * (L[i]?.getD 0 + R[j]?.getD 0) ≤ 3*k*k - 2*k)

private theorem side_eq (q b : ℤ) :
    side q b = ((squareIndices (radius+1) q b).sort).take 248 := by
  have h : ((range (radius+1)).filter fun i : ℕ => isSq (q*i+b)) =
      squareIndices (radius+1) q b := by
    ext i
    rw [mem_filter, mem_range, isSq_iff, mem_squareIndices]
  rw [side, h]

private theorem lookup {q b : ℤ} (i : Fin (squareIndices (radius+1) q b).card)
    (hi : i.val < 248) :
    i.val < (side q b).length ∧ ((side q b)[i.val]?).getD 0 =
      (squareIndices (radius+1) q b).orderEmbOfFin rfl i := by
  rw [side_eq, List.length_take, length_sort, List.getElem?_take, if_pos hi,
    List.getElem?_eq_getElem (by rw [length_sort]; exact i.isLt),orderEmbOfFin_apply]
  exact ⟨lt_min hi i.isLt,rfl⟩

theorem scan_of_fits {q b : ℤ} (h : Fits q b) : scan q b = true := by
  obtain ⟨i,j,lo,hi,hle⟩ := h
  obtain ⟨li,ei⟩ := lookup i (by omega)
  obtain ⟨lj,ej⟩ := lookup j (by omega)
  exact List.any_eq_true.mpr ⟨i.val, List.mem_range.mpr li, List.any_eq_true.mpr
    ⟨j.val, List.mem_range.mpr lj, decide_eq_true ⟨lo,hi, by rw [ei,ej]; exact hle⟩⟩⟩

/-- A Boolean rejection is a proof of exclusion, given the verified
reduced slope. Absorbing the orientation into n uses its absolute value. -/
def check (n d : ℤ) : Bool :=
  decide (0 < n ∧ 8 ∣ n ∧ n ≠ 24) && scan n d

theorem check_required {N K : ℕ} {q a n d : ℤ} (h : Short N K q a)
    (h8 : 8 ∣ q) (hu : K < 249) {b : ℕ}
    (hb : b ∈ squareIndices N q a) (hn : 0 < n)
    (hd : IsCoprime d n) (e : n*(a+q*b) = q*d) :
    check n d = true := by
  obtain ⟨dv,ne,fit⟩ := necessary h h8 hu hb hn hd e
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hn,dv,ne⟩,scan_of_fits fit⟩

end Anchor
end StrongRudin

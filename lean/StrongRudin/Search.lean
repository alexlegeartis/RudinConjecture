import StrongRudin.Checker
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Image

/-! A reference verifier for increasing lists with forbidden quartets.
A successful run returns true. A missing arithmetic certificate always
leaves the quartet available. -/
namespace StrongRudin.Search
open Finset

theorem affine (keep : Shape → Bool) (x r b c d : ℕ) (hr : 0 < r) :
    lookup keep x (x+r*b) (x+r*c) (x+r*d) = keep (key b c d) := by
  simp only [lookup,Nat.add_sub_cancel_left,key,Nat.gcd_mul_left,
    ← Nat.mul_add, ← Nat.mul_sub, Nat.mul_div_mul_left _ _ hr]
  have h : r * (b+c) ≤ r*d ↔ b+c ≤ d :=
    ⟨fun he => Nat.le_of_mul_le_mul_left he hr, Nat.mul_le_mul_left _⟩
  simp only [h]

private theorem flip_dvd (b c d : ℕ) :
    Nat.gcd b (Nat.gcd c d) ∣ Nat.gcd (d-c) (Nat.gcd (d-b) d) := by
  have hb := Nat.gcd_dvd_left b (Nat.gcd c d)
  have h := Nat.gcd_dvd_right b (Nat.gcd c d)
  have hc := h.trans (Nat.gcd_dvd_left _ _)
  have hd := h.trans (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_gcd (Nat.dvd_sub hd hc) (Nat.dvd_gcd (Nat.dvd_sub hd hb) hd)

theorem reflection {b c d : ℕ} (hb : b ≤ d) (hc : c ≤ d) :
    key (d-c) (d-b) d = key b c d := by
  have rev := flip_dvd (d-c) (d-b) d
  rw [Nat.sub_sub_self hb, Nat.sub_sub_self hc] at rev
  have g := Nat.dvd_antisymm rev (flip_dvd b c d)
  simp only [key,g,Nat.sub_sub_self hb,Nat.sub_sub_self hc]
  split <;> split <;> first | rfl | simp only [show d-c=b by omega, show d-b=c by omega]

/-- A prefix satisfying these invariants still has a completion. -/
theorem complete {ok : Test} {pick : Pick} {limit x : ℕ → ℕ} {last : ℕ}
    (inc : ∀ i j, i < j → j ≤ last → x i < x j)
    (bd : ∀ i ≤ last, x i ≤ limit i)
    (safe : ∀ i j k l, i < j → j < k → k < l → l ≤ last →
      ok (x i) (x j) (x k) (x l) = true)
    (r : ℕ) (p v : List ℕ) (len : p.length + r = last+1)
    (used : ∀ a ∈ p, ∃ i < p.length, x i = a)
    (live : ∀ i, p.length ≤ i → i ≤ last → x i ∈ v) :
    empty ok pick limit r p v = false := by
  induction r generalizing p v with
  | zero =>
    rw [empty,finish]
    generalize pick p = z
    obtain ⟨a,b,c,d⟩ := z
    dsimp only
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨hit,reject⟩ := Bool.and_eq_true_iff.mp bad
    obtain ⟨ha,hb,hc,hd,ab,bc,cd⟩ := of_decide_eq_true hit
    obtain ⟨i,hi,rfl⟩ := used a ha
    obtain ⟨j,hj,rfl⟩ := used b hb
    obtain ⟨k,hk,rfl⟩ := used c hc
    obtain ⟨l,hl,rfl⟩ := used d hd
    have order {u v} (hu : u < p.length) (lt : x u < x v) : u < v := by
      rcases lt_trichotomy u v with huv|rfl|hvu
      · exact huv
      · exact (lt_irrefl _ lt).elim
      · exact (lt.asymm (inc v u hvu (by omega))).elim
    have good := safe i j k l (order hi ab) (order hj bc) (order hk cd) (by omega)
    simp [good] at reject
  | succ r ih =>
    let h := p.length
    have eq : h+r = last := by dsimp [h]; omega
    have le : h ≤ last := by omega
    have inj : Set.InjOn (fun i => x (h+i)) (range (r+1)) := by
      intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      dsimp at he
      rcases lt_trichotomy i j with lt | e | gt
      · exact False.elim ((inc (h+i) (h+j) (by omega) (by omega)).ne he)
      · exact e
      · exact False.elim ((inc (h+j) (h+i) (by omega) (by omega)).ne he.symm)
    have sub : Set.MapsTo (fun i => x (h+i)) (range (r+1)) v.toFinset := by
      intro i hi
      have := mem_range.mp hi
      exact List.mem_toFinset.mpr (live _ (Nat.le_add_right h i) (by omega))
    have card := (card_le_card_of_injOn _ sub inj).trans (List.toFinset_card_le _)
    rw [card_range] at card
    rw [empty, decide_eq_false (not_lt.mpr card), Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro he
    have hnext := List.all_eq_true.mp he (x h) (live h le_rfl le)
    rw [decide_eq_false (not_lt.mpr (bd h le)), Bool.false_or] at hnext
    suffices empty ok pick limit r (x h :: p) (extend (early ok) p v (x h)) = false by
      rw [this] at hnext
      contradiction
    apply ih
    · simp only [List.length_cons]; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨h, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨i,hi,ei⟩ := used a ha
        exact ⟨i, Nat.lt_succ_of_lt hi, ei⟩
    · intro l hl hu
      have hlt : h < l := hl
      refine List.mem_filter.mpr ⟨live l hlt.le hu, Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (inc _ _ hlt hu), List.all_eq_true.mpr ?_⟩⟩
      intro a ha
      obtain ⟨i,hi,rfl⟩ := used a ha
      apply List.all_eq_true.mpr
      intro b hb
      obtain ⟨j,hj,rfl⟩ := used b hb
      apply Bool.or_eq_true_iff.mpr
      rcases lt_or_ge i j with lt|ge
      · exact Or.inr (Bool.or_eq_true_iff.mpr (Or.inr (safe i j h l lt hj hlt hu)))
      · left
        apply decide_eq_true
        rcases ge.eq_or_lt with e|gt
        · exact (congrArg x e).le
        · exact (inc j i gt (hi.le.trans le)).le

theorem check_sound {ok : Test} {pick : Pick} {limit x : ℕ → ℕ} {last : ℕ}
    (zero : x 0 = 0) (inc : ∀ i j, i < j → j ≤ last → x i < x j)
    (bd : ∀ i ≤ last, x i ≤ limit i)
    (safe : ∀ i j k l, i < j → j < k → k < l → l ≤ last →
      ok (x i) (x j) (x k) (x l) = true) (pass : check ok limit last pick = true) :
    False := by
  have bad : check ok limit last pick = false := by
    apply complete inc bd safe
    · simp [Nat.add_comm]
    · intro a ha
      simp only [List.mem_singleton] at ha
      exact ⟨0, by decide, zero.trans ha.symm⟩
    · intro i lo hi
      have pos := inc 0 i lo hi
      have hle : x i ≤ limit last := by
        rcases hi.eq_or_lt with e|lt
        · exact e ▸ bd i hi
        · exact (inc i last lt le_rfl).le.trans (bd last le_rfl)
      exact List.mem_map.mpr ⟨x i-1,List.mem_range.mpr (by omega), by omega⟩
  simp [pass] at bad

end StrongRudin.Search

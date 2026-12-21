import StrongRudin.Search
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace StrongRudin.Search.BoundedPilot

def p : List Nat := [63,6,5,4,3,2,1,0]
def q : List Nat := [63,59,58,57,56,55,54,0]
def tail : List Nat := [64,65,71,72,80,96,100,101,102,127,128,129,2020]
def mask : Nat := tail.foldl (fun z a => z ||| (2^a)) 0

/-- Synthetic fixture: remove only the normalized shape (1,16,20).
Given b,c, the unreflected dilation is (b,16b,20b) and the
reflected dilation is (4h,19h,20h). No arithmetic claim is made. -/
def row (b c : Nat) : Nat :=
  let full := 2^2021-1
  let forward := if c == 16*b then 2^(20*b) else 0
  let h := b/4
  let backward := if b == 4*h && c == 19*h then 2^(20*h) else 0
  full ^^^ (full &&& (forward ||| backward))

def oldSafe (xs : List Nat) : Bool :=
  xs.all fun k => xs.all fun j => xs.all fun i =>
    if i < j && j < k then
      (xs ++ tail).all fun l => l ≤ k || ok row i j k l
    else true

-- Not a forged initial tail: both prefixes and all 13 proposed next
-- labels really pass every quartet involving at least three old hits.
theorem p_incoming : oldSafe p = true := by decide +kernel
theorem q_incoming : oldSafe q = true := by decide +kernel

theorem same_summary :
    (p.length,p.head?,mask) = (q.length,q.head?,mask) := by decide +kernel

-- The tail has just enough room for all 13 hits. The first forward
-- branch on p removes 80 via the actual pair (0,4), whereas on q
-- the full suggested tail survives all tests.
theorem q_not_excluded : walk row 101 13 q mask = false := by decide +kernel
theorem p_excluded : walk row 101 13 p mask = true := by decide +kernel
theorem same_summary_not_sound :
    ∀ summarize : Nat × Option Nat × Nat → Bool,
      summarize (p.length,p.head?,mask) ≠ walk row 101 13 p mask ∨
      summarize (q.length,q.head?,mask) ≠ walk row 101 13 q mask := by
  intro f
  rw [same_summary,p_excluded,q_not_excluded]
  cases f (q.length,q.head?,mask) <;> decide

end StrongRudin.Search.BoundedPilot

#print axioms StrongRudin.Search.BoundedPilot.p_incoming
#print axioms StrongRudin.Search.BoundedPilot.q_incoming
#print axioms StrongRudin.Search.BoundedPilot.same_summary_not_sound

namespace StrongRudin.Search.BoundedPilot

def lateRed : Nat := (List.range 10).foldl (fun z a => z ||| 2^(74+a)) 0
def lateMask : Nat := ((List.range 20).foldl (fun z a => z ||| 2^(64+a)) 0) ||| 2^2020
def lateRow (b c : Nat) : Nat :=
  let full := 2^2021-1
  if b == 1 && 74 ≤ c && c ≤ 83 then full ^^^ lateRed else full

end StrongRudin.Search.BoundedPilot

namespace StrongRudin.Search.BoundedPilot

/-- On a selected prefix with old pair i < j, equal-color live future
hits are incompatible. This is a local completion certificate, not an
arithmetic certification of any rejected table bit. -/
theorem excludes_tail_of_fixed_pair_coloring
    {row : Rows} {v s : Finset Nat} {i j r c : Nat} (color : Nat → Fin c)
    (ncol : c < r) (enough : r ≤ s.card) (live : s ⊆ v)
    (blocked : ∀ a ∈ v, ∀ b ∈ v, a < b → color a = color b →
      ok row i j a b = false)
    (safe : ∀ a ∈ s, ∀ b ∈ s, a < b → ok row i j a b = true) : False := by
  have H : Set.InjOn color (s : Set Nat) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with ab | ab | ba
    · have X := blocked a (live ha) b (live hb) ab eq
      rw [safe a ha b hb ab] at X
      contradiction
    · exact ab
    · have X := blocked b (live hb) a (live ha) ba eq.symm
      rw [safe b hb a ha ba] at X
      contradiction
  have A : s.card ≤ (Finset.univ : Finset (Fin c)).card :=
    Finset.card_le_card_of_injOn color (fun _ _ => Finset.mem_univ _) H
  rw [Finset.card_fin] at A
  exact (Nat.not_le_of_gt ncol) (enough.trans A)

def pack : List Nat → Nat
  | [] => 0
  | a :: xs => (2^a) ||| pack xs

theorem pack_test (xs : List Nat) (a : Nat) :
    (pack xs).testBit a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [pack]
  | cons b xs ih =>
    simp only [pack,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def lateTail : List Nat := ((List.range 20).map (64+·)) ++ [2020]
def lateLive : Finset Nat := lateTail.toFinset

def lateColor (a : Nat) : Fin 12 :=
  if a < 74 then ⟨min (a-64) 9, by omega⟩
  else if a ≤ 83 then 10 else 11

theorem late_exact_bitmap : lateMask = pack lateTail := by decide +kernel

theorem late_color_certificate :
    ∀ a ∈ lateLive, ∀ b ∈ lateLive, a < b → lateColor a = lateColor b →
      ok lateRow 0 1 a b = false := by decide +kernel

theorem late_excluded_compact (s : Finset Nat) (enough : 13 ≤ s.card)
    (live : ∀ a ∈ s, lateMask.testBit a = true)
    (safe : ∀ a ∈ s, ∀ b ∈ s, a < b → ok lateRow 0 1 a b = true) : False := by
  refine excludes_tail_of_fixed_pair_coloring lateColor (by decide) enough ?_
    late_color_certificate safe
  intro a ha
  have h := live a ha
  rw [late_exact_bitmap,pack_test] at h
  simpa [lateLive] using h

theorem late_forged_color_rejected :
    ¬ (∀ a ∈ lateLive, ∀ b ∈ lateLive, a < b →
      (0 : Fin 12) = 0 → ok lateRow 0 1 a b = false) := by
  intro H
  have K := H 64 (by decide +kernel) 65 (by decide +kernel) (by decide) rfl
  have T : ok lateRow 0 1 64 65 = true := by decide +kernel
  exact Bool.noConfusion (T.symm.trans K)

end StrongRudin.Search.BoundedPilot

#print axioms StrongRudin.Search.BoundedPilot.excludes_tail_of_fixed_pair_coloring
#print axioms StrongRudin.Search.BoundedPilot.late_excluded_compact
#print axioms StrongRudin.Search.BoundedPilot.late_forged_color_rejected

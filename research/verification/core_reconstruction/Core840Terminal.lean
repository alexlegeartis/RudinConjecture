import StrongRudin.Checker
import CoreSingletonJoin

namespace StrongRudin.Search.Core840Terminal
open StrongRudin.Recorded1578
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 10000

def parent : List Nat :=
  [0,37,57,154,179,220,332,387,455,488,519,564,635,1053,1168,1235,1284,1463,1576,1598]

def completion (d : Nat) : List Nat := parent ++ [d]

def coreTag (xs : List Nat) : Bool :=
  coreOffsets.all (fun a => xs.contains a)

def rawSafe (row : Rows) (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, ∀ d ∈ xs,
    a<b → b<c → c<d → (row (b-a) (c-a)).testBit (d-a) = true

def leftBit (row : Rows) : Bool := (row 1056 1419).testBit 1617
def rightBit (row : Rows) : Bool := (row 113 135).testBit 335

/-- Only the two actual queried quartet entries. This row check does
not include the list-aware test used for the middle child. -/
def rowCut (left right : Bool) (d : Nat) : Bool :=
  ((d==1796) && !left) || ((d==1798) && !right)

def mixedCut (left right : Bool) (d : Nat) : Bool :=
  rowCut left right d || coreTag (completion d)

def lastBand : Nat := (2^1796) ||| (2^1797) ||| (2^1798)

/-- Actual parent, not a virtual geometry fixture. -/
theorem parent_control :
    parent.length=20 ∧ parent.Pairwise (· < ·) ∧
    parent.zipIdx.all (fun p => decide (p.1≤90*p.2))=true ∧
    ∀ i∈parent, ∃ z : Nat, z*z=961+840*i := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  have same : completion 1797 = actual21 := by decide +kernel
  have inV : i∈completion 1797 := by simp [completion,hi]
  exact actual21_control.2.2 i (same ▸ inV)

/-- Both oracle keys are canonical up to the specified reflection and
dilation. The tuple values are not positions in the length-21 list. -/
theorem two_canonical_keys :
    key (1235-179) (1598-179) (1796-179) = (6,17,49) ∧
    key (1576-1463) (1598-1463) (1798-1463) = (113,135,335) := by decide +kernel

/-- This is only a normalizing ingress, not the arithmetic correctness
of the archived Boolean oracle. -/
theorem raw_zeros_of_normalized {row : Rows} {keep : Shape → Bool}
    (lookup : ∀ b c d : Nat, 0<b → b<c → c<d → d≤2020 →
      (row b c).testBit d = keep (key b c d))
    (l : keep (6,17,49)=false) (r : keep (113,135,335)=false) :
    leftBit row=false ∧ rightBit row=false := by
  have a := lookup 1056 1419 1617 (by decide) (by decide) (by decide) (by decide)
  have b := lookup 113 135 335 (by decide) (by decide) (by decide) (by decide)
  change leftBit row = keep (key (1235-179) (1598-179) (1796-179)) at a
  change rightBit row = keep (key (1576-1463) (1598-1463) (1798-1463)) at b
  exact ⟨a.trans ((congrArg keep two_canonical_keys.1).trans l),
    b.trans ((congrArg keep two_canonical_keys.2).trans r)⟩

theorem exact_band_outcome :
    coreTag (completion 1796)=false ∧
    coreTag (completion 1797)=true ∧
    coreTag (completion 1798)=false ∧
    rowCut false false 1797=false ∧
    bits (mixedCut false false) 3 lastBand=true := by decide +kernel

/-- Exact reference loop on the three candidate bits, conditional
only on the two actual recorded comparisons. -/
theorem band_loop {row : Rows} (l : leftBit row=false) (r : rightBit row=false) :
    bits (mixedCut (leftBit row) (rightBit row)) 3 lastBand=true := by
  rw [l,r]
  exact exact_band_outcome.2.2.2.2

/-- The middle cannot be excluded as a mere square window. -/
theorem middle_real :
    (completion 1797).length=21 ∧
    (completion 1797).zipIdx.all (fun p => decide (p.1≤90*p.2))=true ∧
    (∀ i∈completion 1797, ∃ z : Nat, z*z=961+840*i) := by
  have h : completion 1797=actual21 := by decide +kernel
  rw [h]
  exact ⟨actual21_control.1,actual21_control.2.1,actual21_control.2.2⟩

/-- Omitting the list test or either one of the two zero bits cannot
close the entire advertised band. -/
theorem missing_cut_regression :
    bits (rowCut false false) 3 lastBand=false ∧
    bits (mixedCut true false) 3 lastBand=false ∧
    bits (mixedCut false true) 3 lastBand=false := by decide +kernel

/-- A different genuine square terminal under the same parent is
not covered by these sparse predicates or the fixed-core tag. -/
theorem other_terminal_control :
    mixedCut false false 1716=false ∧
    (completion 1716).zipIdx.all (fun p => decide (p.1≤90*p.2))=true ∧
    ∀ i∈completion 1716, ∃ z : Nat, z*z=961+840*i := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with hp|hs
  · exact parent_control.2.2.2 i hp
  · have e : i=1716 := by simpa using hs
    subst i
    exact ⟨1201,by decide +kernel⟩

private theorem left_impossible {row : Rows} (l : leftBit row=false)
    (h : rawSafe row (completion 1796)) : False := by
  have i := h 179 (by decide +kernel) 1235 (by decide +kernel)
    1598 (by decide +kernel) 1796 (by decide +kernel)
    (by decide) (by decide) (by decide)
  change leftBit row=true at i
  rw [l] at i
  contradiction

private theorem right_impossible {row : Rows} (r : rightBit row=false)
    (h : rawSafe row (completion 1798)) : False := by
  have i := h 1463 (by decide +kernel) 1576 (by decide +kernel)
    1598 (by decide +kernel) 1798 (by decide +kernel)
    (by decide) (by decide) (by decide)
  change rightBit row=true at i
  rw [r] at i
  contradiction

/-- Directly closes the terminal band in the same genuine short
record. The middle uses the higher-support physical lemma, never
any assigned quartet bit. The two outer siblings use only their
explicit raw zero premises. -/
theorem no_short_terminal_band {row : Rows} {A q anchor K d : Nat} {root n : Nat → Nat}
    (l : leftBit row=false) (r : rightBit row=false)
    (bandLo : 1796≤d) (bandHi : d≤1798)
    (safe : rawSafe row (completion d))
    (q0 : 0<q) (qcap : q≤2^4000) (lo : 20≤K)
    (sf : ∀ a : Nat, 2≤a → ¬a*a∣Nat.gcd A q)
    (inc : ∀ i, i+1<K → n i<n (i+1))
    (values : ∀ i<K, root i*root i=A+q*n i)
    (span : n (K-1)≤n 0+recordIndex K)
    (completionRoots : ∀ i∈completion d, ∃ z : Nat,z*z=A+q*anchor+q*i) :
    False := by
  have h : d=1796 ∨ d=1797 ∨ d=1798 := by omega
  rcases h with rfl|rfl|rfl
  · exact left_impossible l safe
  · have sub : ∀ i∈coreOffsets, i∈completion 1797 := by
      intro i hi
      exact List.contains_iff_mem.mp
        (List.all_eq_true.mp exact_band_outcome.2.1 i hi)
    exact no_primitive_record_with_core_certified q0 qcap lo sf inc values span
      (fun i hi => completionRoots i (sub i hi))
  · exact right_impossible r safe

end StrongRudin.Search.Core840Terminal

#print axioms StrongRudin.Search.Core840Terminal.two_canonical_keys
#print axioms StrongRudin.Search.Core840Terminal.exact_band_outcome
#print axioms StrongRudin.Search.Core840Terminal.band_loop
#print axioms StrongRudin.Search.Core840Terminal.missing_cut_regression
#print axioms StrongRudin.Search.Core840Terminal.other_terminal_control
#print axioms StrongRudin.Search.Core840Terminal.no_short_terminal_band

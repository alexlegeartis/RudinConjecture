import Core840Terminal

namespace StrongRudin.Search.Core840Parent
open StrongRudin.Recorded1578
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

/-- The whole certified core, in chronological order. Distinct from
Core840Terminal.parent, whose final position is 1598. -/
def prefix101 : List Nat := coreOffsets

/-- The representation used by Search.walk has the latest hit first. -/
def searchPrefix101 : List Nat := prefix101.reverse

def extension101 (next : Nat) : List Nat := prefix101 ++ [next]

theorem prefix_geometry :
    prefix101.length=20 ∧ prefix101.Pairwise (· < ·) ∧
    prefix101.zipIdx.all (fun t => decide (t.1≤101*t.2))=true ∧
    prefix101.zipIdx.all (fun t => decide (t.1≤90*t.2))=false ∧
    searchPrefix101.Pairwise (· > ·) ∧
    Core840Terminal.coreTag searchPrefix101=true := by decide +kernel

/-- Exactly one reference label is missing before the old slope-90
terminal step. Its checked physical short-record cut is therefore
not a prune at that old 20-hit parent. -/
theorem old_parent_missing :
    coreOffsets.filter (fun a => !Core840Terminal.parent.contains a)=[1797] ∧
    Core840Terminal.coreTag Core840Terminal.parent=false ∧
    1797∈coreOffsets ∧ 1797∉Core840Terminal.parent := by decide +kernel

theorem old_completion_tag_iff (next : Nat) :
    Core840Terminal.coreTag (Core840Terminal.completion next)=true ↔ next=1797 := by
  constructor
  · intro h
    have h₀ : 1797∈Core840Terminal.completion next :=
      List.contains_iff_mem.mp (List.all_eq_true.mp h 1797 old_parent_missing.2.2.1)
    change 1797∈Core840Terminal.parent ++ [next] at h₀
    rcases List.mem_append.mp h₀ with hp|hs
    · exact False.elim (old_parent_missing.2.2.2 hp)
    · exact (List.mem_singleton.mp hs).symm
  · intro h
    subst next
    exact Core840Terminal.exact_band_outcome.2.1

/-- Physical, list-aware soundness of the core tag on a stored prefix,
with no row or mask hypothesis. Already-selected hits suffice; no later
hit needs to be proposed or tested. -/
theorem no_short_prefix_of_coreTag {stored : List Nat}
    (tag : Core840Terminal.coreTag stored=true)
    {A q anchor K : Nat} {root n : Nat → Nat}
    (q0 : 0<q) (qcap : q≤2^4000) (lo : 20≤K)
    (sf : ∀ a : Nat, 2≤a → ¬a*a∣Nat.gcd A q)
    (inc : ∀ i, i+1<K → n i<n (i+1))
    (values : ∀ i<K, root i*root i=A+q*n i)
    (span : n (K-1)≤n 0+recordIndex K)
    (storedRoots : ∀ i∈stored, ∃ z : Nat,z*z=A+q*anchor+q*i) : False := by
  apply no_primitive_record_with_core_certified q0 qcap lo sf inc values span
  intro i hi
  exact storedRoots i (List.contains_iff_mem.mp (List.all_eq_true.mp tag i hi))

/-- Cut the entire named stride-101 node in the actual primitive short
record. Suffix is arbitrary, even empty. All names in the stored
reversed prefix are physical square-hit positions in the same stock.
This is not a row-table rule and does not require a candidate bit. -/
theorem no_short_extension {suffix : List Nat} {A q anchor K : Nat} {root n : Nat → Nat}
    (q0 : 0<q) (qcap : q≤2^4000) (lo : 20≤K)
    (sf : ∀ a : Nat, 2≤a → ¬a*a∣Nat.gcd A q)
    (inc : ∀ i, i+1<K → n i<n (i+1))
    (values : ∀ i<K, root i*root i=A+q*n i)
    (span : n (K-1)≤n 0+recordIndex K)
    (extensionRoots : ∀ i∈suffix ++ searchPrefix101,
      ∃ z : Nat,z*z=A+q*anchor+q*i) : False :=
  no_short_prefix_of_coreTag prefix_geometry.2.2.2.2.2
    q0 qcap lo sf inc values span
    (fun i hi => extensionRoots i (List.mem_append.mpr (Or.inr hi)))

/-- An actual square-hit child shows that the named prefix is not a
formal empty node unrelated to any actual progressions. -/
theorem genuine_extension101 :
    (extension101 1856).length=21 ∧ (extension101 1856).Pairwise (· < ·) ∧
    (extension101 1856).zipIdx.all (fun t => decide (t.1≤101*t.2))=true ∧
    ∀ i∈extension101 1856, ∃ z : Nat,z*z=961+840*i := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with hp|hs
  · have h := List.all_eq_true.mp Core840Terminal.exact_band_outcome.2.1 i hp
    exact Core840Terminal.middle_real.2.2 i (List.contains_iff_mem.mp h)
  · have e : i=1856 := by simpa using hs
    subst i
    exact ⟨1249,by decide +kernel⟩

/-- Pure-hit controls named in the earlier slope-90 state. Only d=1797
has the core tag; the label set at d=1716 does not, by the iff above. -/
theorem old_controls_are_squares {d : Nat} (h : d=1716∨d=1797) :
    ∀ i∈Core840Terminal.completion d, ∃ z : Nat,z*z=961+840*i := by
  rcases h with rfl|rfl
  · exact Core840Terminal.other_terminal_control.2.2
  · exact Core840Terminal.middle_real.2.2

/-- Both old controls fail as records in their *known* q=840 stock.
This needs that step and the actual anchor residue, not just the 1716
label list. Shifting the anchor preserves that residue. -/
theorem known840_stock_no_short {A anchor K : Nat} {root n : Nat → Nat}
    (anchorMod : (A+840*anchor)%840=121) (lo : 20≤K)
    (inc : ∀ i, i+1<K → n i<n (i+1))
    (values : ∀ i<K, root i*root i=A+840*n i)
    (span : n (K-1)≤n 0+recordIndex K) : False := by
  have h : A%840=121 := by simpa only [Nat.add_mul_mod_self_left] using anchorMod
  exact q840_no_record lo h inc values span

end StrongRudin.Search.Core840Parent

#print axioms StrongRudin.Search.Core840Parent.prefix_geometry
#print axioms StrongRudin.Search.Core840Parent.old_parent_missing
#print axioms StrongRudin.Search.Core840Parent.old_completion_tag_iff
#print axioms StrongRudin.Search.Core840Parent.no_short_extension
#print axioms StrongRudin.Search.Core840Parent.genuine_extension101
#print axioms StrongRudin.Search.Core840Parent.known840_stock_no_short

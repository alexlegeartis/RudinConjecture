import Core840Reflection

namespace StrongRudin.Search.Core840AffineTag
open StrongRudin.Recorded1578
open StrongRudin.Recorded1578.Affine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 13000
set_option exponentiation.threshold 10000

def place (rev : Bool) (shift i : Nat) : Nat :=
  shift + (if rev then width-i else i)

def placedTag (rev : Bool) (stored : List Nat) : Bool :=
  stored.any (fun shift => coreOffsets.all (fun i => stored.contains (place rev shift i)))

def affineCoreTag (stored : List Nat) : Bool :=
  placedTag false stored || placedTag true stored

/-- The Boolean tag is exact. The tested shifts can be restricted to
stored hits because each orientation contains its left endpoint. -/
theorem placedTag_iff {rev : Bool} {stored : List Nat} :
    placedTag rev stored=true ↔ ∃ s, ∀ i∈coreOffsets, place rev s i∈stored := by
  unfold placedTag
  constructor
  · intro h
    obtain ⟨s,_,ok⟩ := List.any_eq_true.mp h
    exact ⟨s,fun i hi => List.contains_iff_mem.mp (List.all_eq_true.mp ok i hi)⟩
  · rintro ⟨s,ok⟩
    have h : s∈stored := by
      cases rev
      · simpa [place] using ok 0 (by decide)
      · simpa [place,width] using ok 1797 (by decide)
    exact List.any_eq_true.mpr ⟨s,h,List.all_eq_true.mpr
      (fun i hi => List.contains_iff_mem.mpr (ok i hi))⟩

theorem placedTag_reverse_storage (rev : Bool) (stored : List Nat) :
    placedTag rev stored.reverse = placedTag rev stored := by
  apply Bool.eq_iff_iff.mpr
  simp only [placedTag_iff,List.mem_reverse]

/-- A translated primitive forward copy pins the actual global step and
the translated positive anchor. The step cap is not inflated by translation. -/
theorem translated_primitive_parameters {A q s : Nat}
    (q0 : 0<q) (qcap : q≤2^4000)
    (sf : ∀ a : Nat, 2≤a → ¬a*a∣Nat.gcd A q)
    (hits : ∀ i∈coreOffsets, ∃ z : Nat, z*z=A+q*(s+i)) :
    q=840 ∧ A+840*s=961 ∧ s≤1 := by
  let B := A+q*s
  have coreHits : ∀ i∈coreOffsets, ∃ z : Nat,z*z=B+q*i := by
    intro i hi
    simpa only [B,Nat.mul_add,Nat.add_assoc] using hits i hi
  have ratio := fixed_core_ratio all_core_singletons q0 qcap coreHits
  obtain ⟨u,hu⟩ := coreHits 0 (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at hu
  have sfB : ∀ a : Nat, 2≤a → ¬a*a∣Nat.gcd B q := by
    unfold B
    rw [Nat.gcd_add_mul_left_left q A s]
    exact sf
  obtain ⟨hB,hq⟩ := step_of_normalized_ratio q0 hu sfB ratio
  change A+q*s=961 at hB
  rw [hq] at hB
  exact ⟨hq,hB,by omega⟩

/-- Applies before the Short premise: a reflected core tag cannot be
present on any positive q-capped actual square list. -/
theorem reflected_tag_impossible {stored : List Nat} {A q : Nat}
    (tag : placedTag true stored=true) (q0 : 0<q) (qcap : q≤2^4000)
    (storedRoots : ∀ i∈stored, ∃ z : Nat,z*z=A+q*i) : False := by
  obtain ⟨s,sub⟩ := placedTag_iff.mp tag
  apply reflected_core_impossible (B:=A+q*s) q0 qcap
  intro i hi
  simpa [place,Nat.mul_add,Nat.add_assoc] using storedRoots _ (sub i hi)

/-- Full row-free rule on a stored list (presented in either order).
Forward translation preserves the ambient record and its span.
Reflection is ruled out directly, not by moving the record backwards. -/
theorem no_short_prefix_of_affineTag {stored : List Nat}
    (tag : affineCoreTag stored=true) {A q K : Nat} {root n : Nat → Nat}
    (q0 : 0<q) (qcap : q≤2^4000) (lo : 20≤K)
    (sf : ∀ a : Nat, 2≤a → ¬a*a∣Nat.gcd A q)
    (inc : ∀ i, i+1<K → n i<n (i+1))
    (values : ∀ i<K, root i*root i=A+q*n i)
    (span : n (K-1)≤n 0+recordIndex K)
    (storedRoots : ∀ i∈stored, ∃ z : Nat,z*z=A+q*i) : False := by
  change (placedTag false stored || placedTag true stored)=true at tag
  simp only [Bool.or_eq_true] at tag
  rcases tag with fwd|rev
  · obtain ⟨s,sub⟩ := placedTag_iff.mp fwd
    apply no_primitive_record_with_core_certified (anchor:=s)
      q0 qcap lo sf inc values span
    intro i hi
    simpa [place,Nat.mul_add,Nat.add_assoc] using
      storedRoots _ (sub i hi)
  · exact reflected_tag_impossible rev q0 qcap storedRoots

/-- This really enlarges the literal anchored tag: a true 21-hit
stride-90 list in 121+840*n contains C+1, not C itself. -/
def translatedControl : List Nat := 0 :: (coreOffsets.map (fun i => 1+i))

theorem translated_control :
    translatedControl.length=21 ∧ translatedControl.Pairwise (· < ·) ∧
    translatedControl.zipIdx.all (fun t => decide (t.1≤90*t.2))=true ∧
    placedTag false translatedControl=true ∧
    coreOffsets.all (fun i => translatedControl.contains i)=false ∧
    ∀ i∈translatedControl, ∃ z : Nat,z*z=121+840*i := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  have x : translatedControl.all (fun j =>
      (121+840*j).sqrt*(121+840*j).sqrt==121+840*j)=true := by decide +kernel
  exact ⟨(121+840*i).sqrt,beq_iff_eq.mp (List.all_eq_true.mp x i hi)⟩

/-- The production stride-101 cap leaves no room for a non-unit positive
integer dilation of this width. -/
theorem no_extra_dilation_in_span {scale : Nat} (pos : 0<scale)
    (h : scale*width≤2020) : scale=1 := by unfold width at h; omega

/-- A rational scale num/den mapping the core's offsets to integers
has den dividing both 37*num and 57*num. Bezout forces an integer
scale, and the production span then forces it to be exactly one. -/
theorem no_rational_dilation_in_span {num den : Nat} (np : 0<num) (dp : 0<den)
    (d37 : den∣37*num) (d57 : den∣57*num)
    (bound : width*num≤2020*den) : num=den := by
  have p : den∣37*(37*num) := Nat.dvd_trans d37 (Nat.dvd_mul_left _ _)
  have q : den∣24*(57*num) := Nat.dvd_trans d57 (Nat.dvd_mul_left _ _)
  have e : 37*(37*num)-24*(57*num)=num := by omega
  have dd : den∣num := e ▸ Nat.dvd_sub p q
  obtain ⟨g,ng⟩ := dd
  have gp : 0<g := Nat.zero_lt_of_ne_zero (by
    intro z
    rw [z,Nat.mul_zero] at ng
    omega)
  have hb : g*width≤2020 := by
    rw [ng,show width*(den*g)=den*(g*width) by ac_rfl,Nat.mul_comm 2020 den] at bound
    exact Nat.le_of_mul_le_mul_left bound dp
  have g1 := no_extra_dilation_in_span gp hb
  rw [ng,g1,Nat.mul_one]

private def reflectedTail : List Nat := (coreOffsets.reverse.tail).map (fun i => width-i)

private theorem reflectedTail_info :
    reflectedTail.length=19 ∧ reflectedTail.Pairwise (· < ·) ∧
    reflectedTail.all (fun t => decide (221≤t))=true := by decide +kernel

/-- Having three distinct early positions is already incompatible with
the reflected geometry in a list of at most 21 positions. -/
theorem cannot_fit_reflection {stored : List Nat} {a b c : Nat} (cap : stored.length≤21)
    (ha : a∈stored) (hb : b∈stored) (hc : c∈stored)
    (ab : a<b) (bc : b<c) (early : c≤202) : placedTag true stored=false := by
  cases h : placedTag true stored with
  | false => rfl
  | true =>
      obtain ⟨s,sub⟩ := placedTag_iff.mp h
      let t := reflectedTail.map (s+·)
      have pair : t.Pairwise (· < ·) := List.Pairwise.map _ (by omega) reflectedTail_info.2.1
      have tsub : ∀ x∈t, x∈stored := by
        intro x hx
        obtain ⟨v,hv,ex⟩ := List.mem_map.mp hx
        obtain ⟨i,hi,ei⟩ := List.mem_map.mp hv
        have old : i∈coreOffsets := List.mem_reverse.mp (List.mem_of_mem_tail hi)
        rw [← ex,← ei]
        exact sub i old
      let many := [a,b,c] ++ t
      have multi : many.Nodup := by
        apply List.nodup_append.mpr
        refine ⟨?_,List.nodup_iff_pairwise_ne.mpr (pair.imp Nat.ne_of_lt),?_⟩
        · simp
          omega
        · intro x hx y hy
          have hxa : x≤202 := by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
            rcases hx with e|e|e <;> omega
          obtain ⟨v,hv,eq⟩ := List.mem_map.mp hy
          have hvb := of_decide_eq_true (List.all_eq_true.mp reflectedTail_info.2.2 v hv)
          omega
      have all : many ⊆ stored := by
        intro i hi
        obtain hx|hy := List.mem_append.mp hi
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl|rfl <;> assumption
        · exact tsub i hy
      have tooMany := multi.length_le_of_subset all
      have len : many.length=22 := by
        change ([a,b,c]++reflectedTail.map (s+·)).length=22
        simp [reflectedTail_info.1]
      omega

theorem no_reflected_tag_in_stride101 {xs : List Nat} (size : xs.length=21)
    (inc : xs.Pairwise (· < ·))
    (bd : xs.zipIdx.all (fun p => decide (p.1≤101*p.2))=true) :
    placedTag true xs=false := by
  rcases xs with _|⟨a,pre⟩
  · simp at size
  rcases pre with _|⟨b,tail⟩
  · simp at size
  rcases tail with _|⟨c,rest⟩
  · simp at size
  have ab := (List.pairwise_cons.mp inc).1 b (by simp)
  have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp inc).2).1 c (by simp)
  have ind : (c,2)∈(a::b::c::rest).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr rfl
  have early : c≤202 := of_decide_eq_true (List.all_eq_true.mp bd (c,2) ind)
  exact cannot_fit_reflection (by omega) (by simp) (by simp) (by simp) ab bc early

/-- In the strict 21-hit geometry the only useful part is the forward
translation tag. The broader reflected arithmetic is independent. -/
theorem affine_tag_in_stride101 {xs : List Nat} (size : xs.length=21)
    (inc : xs.Pairwise (· < ·))
    (bd : xs.zipIdx.all (fun p => decide (p.1≤101*p.2))=true) :
    affineCoreTag xs=placedTag false xs := by
  simp [affineCoreTag,no_reflected_tag_in_stride101 size inc bd]

end StrongRudin.Search.Core840AffineTag

#print axioms StrongRudin.Search.Core840AffineTag.placedTag_iff
#print axioms StrongRudin.Search.Core840AffineTag.translated_primitive_parameters
#print axioms StrongRudin.Search.Core840AffineTag.reflected_tag_impossible
#print axioms StrongRudin.Search.Core840AffineTag.no_short_prefix_of_affineTag
#print axioms StrongRudin.Search.Core840AffineTag.translated_control
#print axioms StrongRudin.Search.Core840AffineTag.no_reflected_tag_in_stride101
#print axioms StrongRudin.Search.Core840AffineTag.no_rational_dilation_in_span
#print axioms StrongRudin.Search.Core840AffineTag.affine_tag_in_stride101

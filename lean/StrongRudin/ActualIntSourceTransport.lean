import StrongRudin.ThirdShortIntIngress

/-! Exact index, sign and physical-step transport through the existing
integer ingress and its sorted natural model. -/
namespace StrongRudin.ThirdShortModel.IntSource

variable {K : Nat} (D : IntSource K)

theorem both_block_products_physical {q : Int} (step : q=4*(D.Q:Int)) :
    (D.blocks.prod:Int)=q/4 ∧ (D.toData.w.prod:Int)=q/4 := by
  have e : q/4=(D.Q:Int) := by
    rw [step]
    exact Int.mul_ediv_cancel_left _ (by decide)
  rw [e,D.total,D.toData.total]
  exact ⟨rfl,rfl⟩

theorem reduced_primitive : Nat.Coprime D.toData.a D.Q :=
  Nat.Coprime.coprime_dvd_right (show D.Q∣4*D.Q from ⟨4,Nat.mul_comm 4 D.Q⟩)
    (show Nat.Coprime D.toData.a (4*D.Q) from D.toData.primitive)

theorem actual_index (i : Fin K) : D.toData.n i.val=D.n i := by
  change extendFin 0 D.n i.val=D.n i
  exact extendFin_in _ _ i.isLt

theorem actual_root (i : Fin K) : (D.toData.x i.val:Int)=D.x i := by
  change ((extendFin 0 (fun j => (D.x j).toNat) i.val : Nat):Int)=D.x i
  rw [extendFin_in _ _ i.isLt,Int.toNat_of_nonneg (D.xpos i)]

/-- The second coordinate of the sign table is the original root
index. The first is the *value* of the block, not its list index. -/
theorem actual_sign (w : Nat) (i : Fin K) : D.toData.s w i.val=D.sign w i := by
  change extendFin false (D.sign w) i.val=D.sign w i
  exact extendFin_in _ _ i.isLt

theorem sorted_blocks_exact :
    D.toData.w.Perm D.blocks ∧ (D.toData.w).Pairwise Nat.Coprime ∧
    (D.toData.w).Pairwise (fun a b : Nat => b<a) :=
  ⟨sortBlocks_perm D.blocks,D.toData.pairwise,D.toData.decreasing⟩

/-- Sorting the actual block values neither changes which roots
carry a sign nor changes the half-gap for matching signs. -/
theorem sorted_half_gap_on_original_roots {w : Nat} {i j : Fin K}
    (member : w∈D.toData.w) (order : i.val<j.val) (same : D.sign w i=D.sign w j) :
    w∣((D.x j).toNat-(D.x i).toNat)/2 := by
  have old := D.toData.same_half w member i.val j.val order j.isLt
    (by rw [D.actual_sign w i,D.actual_sign w j]; exact same)
  have hx (k : Fin K) : D.toData.x k.val=(D.x k).toNat := by
    change extendFin 0 (fun u => (D.x u).toNat) k.val=(D.x k).toNat
    exact extendFin_in _ _ k.isLt
  rwa [hx i,hx j] at old

end StrongRudin.ThirdShortModel.IntSource

#print axioms StrongRudin.ThirdShortModel.IntSource.both_block_products_physical
#print axioms StrongRudin.ThirdShortModel.IntSource.reduced_primitive
#print axioms StrongRudin.ThirdShortModel.IntSource.actual_root
#print axioms StrongRudin.ThirdShortModel.IntSource.actual_sign
#print axioms StrongRudin.ThirdShortModel.IntSource.sorted_blocks_exact
#print axioms StrongRudin.ThirdShortModel.IntSource.sorted_half_gap_on_original_roots

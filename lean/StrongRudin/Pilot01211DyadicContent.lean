import StrongRudin.Pilot01211DuplicateContent

namespace StrongRudin.Quartet.Pilot01211.DuplicateContent

private def same (x y : Int) : Prop := x%32 = y%32

private theorem smul {a b c d : Int} (x : same a b) (y : same c d) : same (a*c) (b*d) := by
  unfold same at *
  rw [Int.mul_emod a c,Int.mul_emod b d,x,y]

private theorem sadd {a b c d : Int} (x : same a b) (y : same c d) : same (a+c) (b+d) := by
  unfold same at *
  rw [Int.add_emod a c,Int.add_emod b d,x,y]

private theorem ssub {a b c d : Int} (x : same a b) (y : same c d) : same (a-c) (b-d) := by
  unfold same at *
  rw [Int.sub_emod a c,Int.sub_emod b d,x,y]

private theorem stop {x y a b : Int} (h₁ : same x a) (h₂ : same y b) :
    same (top x y) (top a b) := by
  unfold top
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  have c : same (180*y*y) (180*b*b) := smul (smul rfl h₂) h₂
  exact smul (ssub (smul h₁ h₁) c) (ssub (smul h₁ h₁) c)

private theorem sbot {x y a b : Int} (h₁ : same x a) (h₂ : same y b) :
    same (bot x y) (bot a b) := by
  unfold bot
  exact smul (smul (smul (smul rfl h₁) h₂) (sadd h₁ (smul rfl h₂)))
    (sadd h₁ (smul rfl h₂))

private theorem finite : ∀ a b : Fin 32,
    (a.val%2=1 ∨ b.val%2=1) →
    top (a.val:Int) (b.val:Int)%32≠0 ∨ bot (a.val:Int) (b.val:Int)%32≠0 := by
  decide +kernel

theorem not_common_dvd_32 {x y u v : Int} (prim : u*x+v*y=1) :
    ¬ ((32:Int) ∣ top x y ∧ (32:Int) ∣ bot x y) := by
  intro both
  have odd : x%2=1 ∨ y%2=1 := by
    by_cases hx : x%2=1
    · exact Or.inl hx
    · by_cases hy : y%2=1
      · exact Or.inr hy
      · have zzx : x%2=0 := by
          have a := Int.emod_nonneg x (by decide : (2:Int)≠0)
          have b := Int.emod_lt_of_pos x (by decide : (0:Int)<2)
          omega
        have zzy : y%2=0 := by
          have a := Int.emod_nonneg y (by decide : (2:Int)≠0)
          have b := Int.emod_lt_of_pos y (by decide : (0:Int)<2)
          omega
        have he : (2:Int)∣u*x+v*y := Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero zzx))
          (Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero zzy))
        rw [prim] at he
        omega
  let A : Fin 32 := ⟨(x%32).toNat,by
    have lo := Int.emod_nonneg x (by decide : (32:Int)≠0)
    have hi := Int.emod_lt_of_pos x (by decide : (0:Int)<32)
    omega⟩
  let B : Fin 32 := ⟨(y%32).toNat,by
    have lo := Int.emod_nonneg y (by decide : (32:Int)≠0)
    have hi := Int.emod_lt_of_pos y (by decide : (0:Int)<32)
    omega⟩
  have ea : (A.val:Int)=x%32 := Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
  have eb : (B.val:Int)=y%32 := Int.toNat_of_nonneg (Int.emod_nonneg y (by decide))
  have ha : same x (A.val:Int) := by unfold same; rw [ea,Int.emod_emod]
  have hb : same y (B.val:Int) := by unfold same; rw [eb,Int.emod_emod]
  have parity : A.val%2=1 ∨ B.val%2=1 := by
    rcases odd with h|h
    · left
      have hm : (A.val:Int)%2=1 := by rw [ea]; omega
      omega
    · right
      have hm : (B.val:Int)%2=1 := by rw [eb]; omega
      omega
  have t := stop ha hb
  have b := sbot ha hb
  unfold same at t b
  rw [Int.emod_eq_zero_of_dvd both.1] at t
  rw [Int.emod_eq_zero_of_dvd both.2] at b
  exact (finite A B parity).elim (fun h => h t.symm) (fun h => h b.symm)

theorem common_dvd_3920400 {x z u v D : Int} (prim : u*x+v*z=1)
    (a : D∣top x z) (b : D∣bot x z) : D∣(3920400:Int) := by
  have major := common_dvd_15681600 prim a b
  have h64 : D∣(64:Int)*245025 := by exact major
  have hd := (Int.dvd_gcd_mul_iff_dvd_mul (k:=D) (n:=64) (m:=245025)).mpr h64
  let g := Int.gcd D 64
  have div64 : g∣64 := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right D 64)
  have n32 : ¬ 32∣g := by
    intro h
    have d : (32:Int)∣D := Int.dvd_trans (Int.natCast_dvd_natCast.mpr h) (Int.gcd_dvd_left D 64)
    exact not_common_dvd_32 prim ⟨Int.dvd_trans d a,Int.dvd_trans d b⟩
  have small : ∀ k : Fin 65, k.val∣64 → ¬32∣k.val → k.val∣16 := by decide +kernel
  have g16 : g∣16 := small ⟨g,by have h := Nat.le_of_dvd (by decide : 0<64) div64; omega⟩ div64 n32
  have step : (g:Int)*245025 ∣ (16:Int)*245025 :=
    Int.mul_dvd_mul_right 245025 (Int.natCast_dvd_natCast.mpr g16)
  exact Int.dvd_trans hd step

theorem content_bound_attained : Int.gcd (top 3078000 1) (bot 3078000 1) = 3920400 := by
  decide +kernel

#print axioms common_dvd_3920400
#print axioms content_bound_attained

#print axioms not_common_dvd_32
end StrongRudin.Quartet.Pilot01211.DuplicateContent

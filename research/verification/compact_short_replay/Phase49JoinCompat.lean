import Phase49Rows000
import Phase49Rows001
import Phase49Rows002
import Phase49Rows003
import Phase49Rows004
import Phase49Rows005
import Phase49Rows006
import Phase49Rows007
import Phase49Rows008
import Phase49Rows009
import Phase49Rows010
import Phase49Rows011
import Phase49Rows012
import Phase49Rows013
import Phase49Rows014
import Phase49Rows015
import Phase49Rows016
import Phase49Rows017
import Phase49Rows018
import Phase49Rows019
import Phase49Rows020
import Phase49Rows021
import Phase49Rows022
import Phase49Rows023
import Phase49Rows024
import Phase49Rows025
import Phase49Rows026
import Phase49Rows027
import Phase49Rows028
import Phase49Rows029
import Phase49Rows030
import Phase49Rows031
import Phase49Rows032
import Phase49Rows033
import Phase49Rows034
import Phase49Rows035
import Phase49Rows036
import Phase49Rows037
import Phase49Rows038
import Phase49Rows039
import Phase49Rows040
import Phase49Rows041
import Phase49Rows042
import Phase49Rows043
import Phase49Rows044
import Phase49Rows045
import Phase49Rows046
import Phase49Rows047
import Phase49Rows048
import Phase49Rows049
import Phase49Rows050
import Phase49Rows051
import Phase49Rows052
import Phase49Rows053
import Phase49Rows054
import Phase49Rows055
import Phase49Rows056
import Phase49Rows057
import Phase49Rows058
import Phase49Rows059
import Phase49Rows060
import Phase49Rows061
import Phase49Rows062
import Phase49Rows063
import Phase49Rows064
import Phase49Rows065
import Phase49Rows066
import Phase49Rows067
import Phase49Rows068
import Phase49Rows069
import Phase49Rows070
import Phase49Rows071
import Phase49Rows072
import Phase49Rows073
import Phase49Rows074
import Phase49Rows075
import Phase49Rows076
import Phase49Rows077
import Phase49Rows078
import Phase49Rows079
import Phase49Rows080
import Phase49Rows081
import Phase49Rows082
import Phase49Rows083
import Phase49Rows084
import Phase49Rows085
import Phase49Rows086
import Phase49Rows087
import Phase49Rows088
import Phase49Rows089
import Phase49Rows090
import Phase49Rows091
import Phase49Rows092
import Phase49Rows093
import Phase49Rows094
import Phase49Rows095
import Phase49Rows096
import Phase49Rows097
import Phase49Rows098
import Phase49Rows099
import Phase49Rows100
import Phase49Rows101
import Phase49Rows102
import Phase49Rows103
import Phase49Rows104
import Phase49Rows105
import Phase49Rows106
import Phase49Rows107
import Phase49Rows108
import Phase49Rows109
import Phase49Rows110
import Phase49Rows111
import Phase49Rows112
import Phase49Rows113
import Phase49Rows114
import Phase49Rows115
namespace StrongRudin.MultiPhase
open StrongRudin.Recorded1578 StrongRudin.SquareMaskHalf
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 27000
set_option maxHeartbeats 23000000
set_option exponentiation.threshold 24000
def phase49_chunks : List (List (Nat × Nat)) := [Phase49Rows000.rows, Phase49Rows001.rows, Phase49Rows002.rows, Phase49Rows003.rows, Phase49Rows004.rows, Phase49Rows005.rows, Phase49Rows006.rows, Phase49Rows007.rows, Phase49Rows008.rows, Phase49Rows009.rows, Phase49Rows010.rows, Phase49Rows011.rows, Phase49Rows012.rows, Phase49Rows013.rows, Phase49Rows014.rows, Phase49Rows015.rows, Phase49Rows016.rows, Phase49Rows017.rows, Phase49Rows018.rows, Phase49Rows019.rows, Phase49Rows020.rows, Phase49Rows021.rows, Phase49Rows022.rows, Phase49Rows023.rows, Phase49Rows024.rows, Phase49Rows025.rows, Phase49Rows026.rows, Phase49Rows027.rows, Phase49Rows028.rows, Phase49Rows029.rows, Phase49Rows030.rows, Phase49Rows031.rows, Phase49Rows032.rows, Phase49Rows033.rows, Phase49Rows034.rows, Phase49Rows035.rows, Phase49Rows036.rows, Phase49Rows037.rows, Phase49Rows038.rows, Phase49Rows039.rows, Phase49Rows040.rows, Phase49Rows041.rows, Phase49Rows042.rows, Phase49Rows043.rows, Phase49Rows044.rows, Phase49Rows045.rows, Phase49Rows046.rows, Phase49Rows047.rows, Phase49Rows048.rows, Phase49Rows049.rows, Phase49Rows050.rows, Phase49Rows051.rows, Phase49Rows052.rows, Phase49Rows053.rows, Phase49Rows054.rows, Phase49Rows055.rows, Phase49Rows056.rows, Phase49Rows057.rows, Phase49Rows058.rows, Phase49Rows059.rows, Phase49Rows060.rows, Phase49Rows061.rows, Phase49Rows062.rows, Phase49Rows063.rows, Phase49Rows064.rows, Phase49Rows065.rows, Phase49Rows066.rows, Phase49Rows067.rows, Phase49Rows068.rows, Phase49Rows069.rows, Phase49Rows070.rows, Phase49Rows071.rows, Phase49Rows072.rows, Phase49Rows073.rows, Phase49Rows074.rows, Phase49Rows075.rows, Phase49Rows076.rows, Phase49Rows077.rows, Phase49Rows078.rows, Phase49Rows079.rows, Phase49Rows080.rows, Phase49Rows081.rows, Phase49Rows082.rows, Phase49Rows083.rows, Phase49Rows084.rows, Phase49Rows085.rows, Phase49Rows086.rows, Phase49Rows087.rows, Phase49Rows088.rows, Phase49Rows089.rows, Phase49Rows090.rows, Phase49Rows091.rows, Phase49Rows092.rows, Phase49Rows093.rows, Phase49Rows094.rows, Phase49Rows095.rows, Phase49Rows096.rows, Phase49Rows097.rows, Phase49Rows098.rows, Phase49Rows099.rows, Phase49Rows100.rows, Phase49Rows101.rows, Phase49Rows102.rows, Phase49Rows103.rows, Phase49Rows104.rows, Phase49Rows105.rows, Phase49Rows106.rows, Phase49Rows107.rows, Phase49Rows108.rows, Phase49Rows109.rows, Phase49Rows110.rows, Phase49Rows111.rows, Phase49Rows112.rows, Phase49Rows113.rows, Phase49Rows114.rows, Phase49Rows115.rows]
def phase49_certifiedRows : List (Nat × Nat) := phase49_chunks.flatten
def phase49_primes : List Nat := phase49_certifiedRows.map Prod.fst
theorem phase49_all_phases : phase49_certifiedRows.all (fun x => phaseCertificate x.1 x.2 289 phase49Core)=true := by
  rw [phase49_certifiedRows, List.all_flatten]
  simp only [phase49_chunks,List.all_cons,List.all_nil,Bool.true_and,Phase49Rows000.pass, Phase49Rows001.pass, Phase49Rows002.pass, Phase49Rows003.pass, Phase49Rows004.pass, Phase49Rows005.pass, Phase49Rows006.pass, Phase49Rows007.pass, Phase49Rows008.pass, Phase49Rows009.pass, Phase49Rows010.pass, Phase49Rows011.pass, Phase49Rows012.pass, Phase49Rows013.pass, Phase49Rows014.pass, Phase49Rows015.pass, Phase49Rows016.pass, Phase49Rows017.pass, Phase49Rows018.pass, Phase49Rows019.pass, Phase49Rows020.pass, Phase49Rows021.pass, Phase49Rows022.pass, Phase49Rows023.pass, Phase49Rows024.pass, Phase49Rows025.pass, Phase49Rows026.pass, Phase49Rows027.pass, Phase49Rows028.pass, Phase49Rows029.pass, Phase49Rows030.pass, Phase49Rows031.pass, Phase49Rows032.pass, Phase49Rows033.pass, Phase49Rows034.pass, Phase49Rows035.pass, Phase49Rows036.pass, Phase49Rows037.pass, Phase49Rows038.pass, Phase49Rows039.pass, Phase49Rows040.pass, Phase49Rows041.pass, Phase49Rows042.pass, Phase49Rows043.pass, Phase49Rows044.pass, Phase49Rows045.pass, Phase49Rows046.pass, Phase49Rows047.pass, Phase49Rows048.pass, Phase49Rows049.pass, Phase49Rows050.pass, Phase49Rows051.pass, Phase49Rows052.pass, Phase49Rows053.pass, Phase49Rows054.pass, Phase49Rows055.pass, Phase49Rows056.pass, Phase49Rows057.pass, Phase49Rows058.pass, Phase49Rows059.pass, Phase49Rows060.pass, Phase49Rows061.pass, Phase49Rows062.pass, Phase49Rows063.pass, Phase49Rows064.pass, Phase49Rows065.pass, Phase49Rows066.pass, Phase49Rows067.pass, Phase49Rows068.pass, Phase49Rows069.pass, Phase49Rows070.pass, Phase49Rows071.pass, Phase49Rows072.pass, Phase49Rows073.pass, Phase49Rows074.pass, Phase49Rows075.pass, Phase49Rows076.pass, Phase49Rows077.pass, Phase49Rows078.pass, Phase49Rows079.pass, Phase49Rows080.pass, Phase49Rows081.pass, Phase49Rows082.pass, Phase49Rows083.pass, Phase49Rows084.pass, Phase49Rows085.pass, Phase49Rows086.pass, Phase49Rows087.pass, Phase49Rows088.pass, Phase49Rows089.pass, Phase49Rows090.pass, Phase49Rows091.pass, Phase49Rows092.pass, Phase49Rows093.pass, Phase49Rows094.pass, Phase49Rows095.pass, Phase49Rows096.pass, Phase49Rows097.pass, Phase49Rows098.pass, Phase49Rows099.pass, Phase49Rows100.pass, Phase49Rows101.pass, Phase49Rows102.pass, Phase49Rows103.pass, Phase49Rows104.pass, Phase49Rows105.pass, Phase49Rows106.pass, Phase49Rows107.pass, Phase49Rows108.pass, Phase49Rows109.pass, Phase49Rows110.pass, Phase49Rows111.pass, Phase49Rows112.pass, Phase49Rows113.pass, Phase49Rows114.pass, Phase49Rows115.pass]
theorem phase49_product_big : 2^12019≤phase49_primes.prod := by decide +kernel
theorem phase49_checked_factors : checkedChain 1 phase49_primes=true := by decide +kernel
theorem phase49_roster_size : phase49_primes.length=1040 := by decide +kernel
theorem phase49_ratio {A q : Nat} (q0 : 0<q) (qcap : q≤2^4000)
    (roots : ∀ i∈phase49Core, ∃ z : Nat, z*z=A+q*i) : 120*A=289*q := by
  obtain ⟨u,hu⟩ := roots 0 (by decide +kernel)
  obtain ⟨v,hv⟩ := roots 35 (by decide +kernel)
  apply phase_of_product phase49_checked_factors phase49_product_big (b:=35)
    (by decide) (by decide) (by decide) q0 qcap (u:=u) (v:=v)
    (by simpa using hu) (by simpa [Nat.mul_comm] using hv)
  intro p hp
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hp
  exact local_phase_cut (List.all_eq_true.mp phase49_all_phases row hr) roots
end StrongRudin.MultiPhase
#print axioms StrongRudin.MultiPhase.phase49_all_phases
#print axioms StrongRudin.MultiPhase.phase49_product_big
#print axioms StrongRudin.MultiPhase.phase49_checked_factors
#print axioms StrongRudin.MultiPhase.phase49_ratio

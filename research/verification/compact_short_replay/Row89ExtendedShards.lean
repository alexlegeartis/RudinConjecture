import Row89ShortTag
import Stride101Shards

namespace StrongRudin.Search.Compact

/-- Five verified shards would rule out one actual Short witness, provided
the exact quartet row and physical-window ingress supplied that witness. -/
theorem no_non24_extended_five_shards_with_witness
    {row : Rows} {r A q t K : Nat} {n : Nat→Nat} {xs : List Nat}
    (path : WitnessPath row 101 (r+1) [0] (2^(101*(r+1)+1)-2) xs)
    (q0 : 0<q) (cap : q≤2^4000) (count : 18≤K) (prim : Nat.Coprime A q) (non24 : q≠24)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    (sq : ∀ i∈[0]++xs, ∃ z : Nat,z*z=A+q*(t+i))
    (inside : ∀ i∈[0]++xs, n 0≤t+i ∧ t+i≤n (K-1))
    (passes : ∀ shard∈stride101Shards, rootShard non24ExtendedShortCuts row 101 r shard=true) :
    False := by
  have F := no_non24_extended_short_replay path q0 cap count prim non24 order roots span sq inside
  have T := tagged_stride101_of_five passes
  exact Bool.noConfusion (T.symm.trans F)

#print axioms no_non24_extended_five_shards_with_witness
end StrongRudin.Search.Compact

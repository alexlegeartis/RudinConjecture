import ForwardFan

namespace StrongRudin.Search.ForwardDegree
set_option exponentiation.threshold 4096

/-- The exact one-directional comparison required of production rows.
The sparse table keeps every unmarked bit through the arithmetic radius. -/
def RawComparisons (r : Rows) : Prop :=
  ∀ b c : Nat, b<c → c≤808 → (r b c &&& sparse (1024*b+c))=0

theorem supports_of_raw {r : Rows} (raw : RawComparisons r) :
    ∀ a b c d, a<b → b<c → c<d → d≤808 →
      ok r a b c d = true → ok table a b c d = true := by
  intro a b c d ab bc cd cap good
  have rel : b-a<c-a := by omega
  have cb : c-a≤808 := by omega
  have bit : (r (b-a) (c-a)).testBit (d-a) = true := good
  have eq := congrArg (fun w : Nat => w.testBit (d-a)) (raw (b-a) (c-a) rel cb)
  rw [Nat.testBit_and,bit] at eq
  simp at eq
  have limit : d-a<2021 := by omega
  unfold ok table
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true limit,eq]
  rfl

theorem no_nine_of_raw {r : Rows} (raw : RawComparisons r)
    (m : Nat → Nat) (pre : m 0=0 ∧ m 1=101 ∧ m 2=102 ∧ m 3=303)
    (inc : ∀ i j, i<j → j≤8 → m i<m j)
    (bd : ∀ i, i≤8 → m i≤101*i)
    (h : ∀ i j k l, i<j → j<k → k<l → l≤8 → ok r (m i) (m j) (m k) (m l) = true) :
    False :=
  no_nine (supports_of_raw raw) m pre inc bd h

end StrongRudin.Search.ForwardDegree

#print axioms StrongRudin.Search.ForwardDegree.supports_of_raw
#print axioms StrongRudin.Search.ForwardDegree.no_nine_of_raw

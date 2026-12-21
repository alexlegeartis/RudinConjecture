import ForwardFanRaw
import ForwardFanSupport

namespace StrongRudin.Search.ForwardDegree

def checkRequired (r : Rows) : Bool :=
  required.all fun n => (r (n/1024) (n%1024) &&& sparse n) == 0

/-- Comparing the listed addresses is sufficient. There is no need to
check the rectangular domain of possible rows. -/
theorem raw_of_checkRequired {r : Rows} (chk : checkRequired r = true) :
    RawComparisons r := by
  intro b c bc cb
  let n := 1024*b+c
  change (r b c &&& sparse n)=0
  by_cases h : sparse n=0
  · simp [h]
  · have hit := sparse_support n h
    have eq := eq_of_beq (List.all_eq_true.mp chk n hit)
    have dn : n/1024=b := by dsimp [n]; omega
    have rn : n%1024=c := by dsimp [n]; omega
    rw [dn,rn] at eq
    exact eq

end StrongRudin.Search.ForwardDegree

#print axioms StrongRudin.Search.ForwardDegree.raw_of_checkRequired

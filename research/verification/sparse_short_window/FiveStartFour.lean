import StrongRudin.Checker

namespace StrongRudin.Search.FiveStartFour

def shapes (a b c d : Nat) : List Shape :=
  [key a b c, key a b d, key a c d, key b c d, key (b-a) (c-a) (d-a)]

def fermat : Shape := (1,2,3)
def four : List Shape := [(1,2,5),(1,4,7),(1,5,6),(2,3,5)]

/-- Four new normalized shapes suffice, in addition to the classical
four-square progression. These are obligations on five-hit windows. -/
theorem covers :
    ∀ a b c d : Fin 8, 0<a.val → a.val<b.val → b.val<c.val → c.val<d.val →
      (shapes a.val b.val c.val d.val).any (fun x => (fermat::four).contains x) = true :=
  by decide +kernel

-- Four witnesses showing why dropping any one of the selected keys fails.
theorem remove_first :
    (shapes 1 2 4 5).any (fun x => [fermat,(1,4,7),(1,5,6),(2,3,5)].contains x) = false := by decide +kernel
theorem remove_second :
    (shapes 1 2 4 7).any (fun x => [fermat,(1,2,5),(1,5,6),(2,3,5)].contains x) = false := by decide +kernel
theorem remove_third :
    (shapes 1 3 5 6).any (fun x => [fermat,(1,2,5),(1,4,7),(2,3,5)].contains x) = false := by decide +kernel
theorem remove_fourth :
    (shapes 2 3 5 7).any (fun x => [fermat,(1,2,5),(1,4,7),(1,5,6)].contains x) = false := by decide +kernel

end StrongRudin.Search.FiveStartFour
#print axioms StrongRudin.Search.FiveStartFour.covers
#print axioms StrongRudin.Search.FiveStartFour.remove_first
#print axioms StrongRudin.Search.FiveStartFour.remove_second
#print axioms StrongRudin.Search.FiveStartFour.remove_third
#print axioms StrongRudin.Search.FiveStartFour.remove_fourth

namespace StrongRudin.Search.FiveStartFour

def keyAt (i : Fin 20) : Shape := (
  #[(1,2,4),(1,2,5),(1,2,6),(1,2,7),(1,3,4),(1,3,5),(1,3,6),
    (1,3,7),(1,4,5),(1,4,6),(1,4,7),(1,5,6),(1,5,7),(1,6,7),
    (2,3,5),(2,3,6),(2,3,7),(2,4,7),(2,5,7),(3,4,7)] : Array Shape).getD i.val (0,0,0)

def critical : List (List Shape) :=
  [shapes 1 3 5 6, shapes 1 2 5 7, shapes 1 3 4 7, shapes 2 3 4 7,
   shapes 1 4 5 7, shapes 2 3 5 7, shapes 1 2 4 7, shapes 1 2 6 7]

set_option maxRecDepth 3000
set_option maxHeartbeats 4000000

theorem critical_universe :
    critical.all (fun l => l.all (fun x =>
      (List.finRange 20).any (fun i => keyAt i == x))) = true := by decide +kernel

/-- No three selected normalized shapes hit all eight explicit
Fermat-free test windows. Repetitions are allowed in the triple. -/
theorem no_three :
    ∀ i j k : Fin 20,
      critical.all (fun win => win.any (fun x =>
        [keyAt i,keyAt j,keyAt k].contains x)) = false :=
  by decide +kernel

end StrongRudin.Search.FiveStartFour

#print axioms StrongRudin.Search.FiveStartFour.critical_universe
#print axioms StrongRudin.Search.FiveStartFour.no_three

namespace StrongRudin.Search.FiveStartFour
theorem critical_fermat_free :
    critical.all (fun win => !(win.contains fermat)) = true := by decide +kernel
end StrongRudin.Search.FiveStartFour

#print axioms StrongRudin.Search.FiveStartFour.critical_fermat_free

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMWellOrder
open PC2D1.FND04 TwoSort RM RMRecords RMTrees

/-- On a strict linear order, a least member has no smaller member. -/
def leastProperty (F R H : Nat) : Formula :=
  .imp (.conj (.all 0 (.imp (.mem (v 0) H) (.mem (v 0) F)))
      (.ex 0 (.mem (v 0) H)))
    (.ex 0 (.conj (.mem (v 0) H)
      (.all 1 (.imp (.mem (v 1) H) (pairMem R (v 1) (v 0)).neg))))

/-- Set names 0 and 1 are arbitrary free field and strict order parameters. -/
def Expected.equivalence : Prop :=
  Derives RCA0 (.imp (linearOrder 0 1)
    (.iff (wellOrder 0 1) (.allSet 3 (leastProperty 0 1 3))))

end PC2D1.FND05.RMWellOrder

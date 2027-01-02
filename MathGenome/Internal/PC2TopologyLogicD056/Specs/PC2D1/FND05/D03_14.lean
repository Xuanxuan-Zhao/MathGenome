import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMModelData

namespace PC2D1.FND05.D03_14.Expected
open PC2D1.FND04 TwoSort RM RMModelData

/-- FND05-D03-14. The four existential sets give the domain, operation
graphs, relations and satisfaction predicate, respectively. -/
def atomicModel : Prop := ∀ L T I : Nat,
  let D := max L (max T I) + 3
  Derives RCA0 (.imp (both (theoryP L T) (coveringP L T I) 0)
    (.exSet D (.exSet (D+1) (.exSet (D+2) (.exSet (D+3)
      (atomicP L T D (D+1) (D+2) (D+3) 0))))))

end PC2D1.FND05.D03_14.Expected

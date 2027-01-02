import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMAnalyticTree
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMKleeneBrouwer
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMWellOrder

namespace PC2D1.FND05.D03.Expected
open PC2D1.FND04 TwoSort RM RMTrees RMAnalyticTree RMKleeneBrouwer RMWellOrder

/-- The family code precedes the universal number quantifier in representation. -/
def treesForAnalytic : Prop :=
  ∀ (x : Nat) (a : Formula), Analytic a → Proves ACA0 (close (representation x a))

/-- Set names 0 and 1 stand for the tree and its comparison relation.
Both the descending-sequence and least-element tests use internal sets. -/
def descendingSequenceTest : Prop :=
  Proves ACA0 (close (.exSet 1 (kb 0 1))) ∧
  Proves ACA0 (close (.imp (tree 0) (.imp (kb 0 1)
    (.conj (linearOrder 0 1)
      (.conj (.iff (.exSet 2 (path 0 2)) (.exSet 2 (descending 0 1 2)))
        (.conj (.iff (wellOrder 0 1) (Formula.exSet 2 (path 0 2)).neg)
          (.iff (wellOrder 0 1) (.allSet 3 (leastProperty 0 1 3)))))))))

end PC2D1.FND05.D03.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSubspace

namespace PC2D1.FND05.D03_09
open PC2D1.FND04 TwoSort RM RMVector RMSubspace RMTrees

/-- Closing the implication quantifies over the presentation and both
independent vectors. The output need not separate the given pair. -/
def principle (overQ finite : Bool) : Sentence :=
  close (.imp (if overQ then .conj rationalField givenSpace else givenSpace)
    (.exSet 6 (if finite then .conj nonzeroProper hasFiniteBasis else nonzeroProper)))

def Expected : Prop :=
  equivalentOver RCA0 {weakKonig} {principle false false} ∧
  equivalentOver RCA0 arithmeticComprehension {principle false true} ∧
  Proves (RCA0 ∪ {principle true false}) weakKonig ∧
  provesScheme (RCA0 ∪ {principle true true}) arithmeticComprehension

end PC2D1.FND05.D03_09

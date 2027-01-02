import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RM

namespace PC2D1.FND05.RMProjection
open PC2D1.FND04 TwoSort RM

def injection (g : Nat) : Formula :=
  .conj (functionOn g 0 (.equal (.var 0) (.var 0)))
    (.all 0 (.all 1 (.all 2 (.imp (graphAt g (.var 0) (.var 2))
      (.imp (graphAt g (.var 1) (.var 2)) (.equal (.var 0) (.var 1)))))))

def imageExists (g : Nat) : Formula :=
  .exSet (g+1) (.all 1 (.iff (.mem (.var 1) (g+1))
    (.ex 0 (graphAt g (.var 0) (.var 1)))))

def ranges : Theory := {close (.imp (injection 0) (imageExists 0))}
def sigmaCA : Theory := comprehensionScheme Sigma1
def arithmeticInduction : Theory :=
  {s | ∃ x a, Formula.IsArithmetic a ∧ s = inductionInstance x a}

namespace Expected
def fromRanges : Prop := provesScheme (RCA0 ∪ ranges) sigmaCA
def projection : Prop := provesScheme (RCA0 ∪ sigmaCA) arithmeticComprehension
def induction : Prop := provesScheme (RCA0 ∪ arithmeticComprehension) arithmeticInduction
end Expected
end PC2D1.FND05.RMProjection

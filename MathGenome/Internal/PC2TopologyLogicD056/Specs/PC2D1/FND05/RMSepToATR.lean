import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMWellOrder

namespace PC2D1.FND05.RMSepToATR
open PC2D1.FND04 TwoSort RM RMTrees

/-- The disjointness test and the two inclusions share all parameters. -/
def sepInstance (x u : Nat) (p q : Formula) : Sentence :=
  close (.imp (.all x (.imp p q.neg))
    (.exSet u (.all x (.conj (.imp p (Formula.mem (.var x) u))
      (.imp q (Formula.mem (.var x) u).neg)))))

def analyticSeparation : Theory :=
  {s | ∃ x u p q, Analytic p ∧ Analytic q ∧ u ∉ p.fs ∧ u ∉ q.fs ∧
    s = sepInstance x u p q}

def Expected.comprehension : Prop :=
  provesScheme (RCA0 ∪ analyticSeparation) arithmeticComprehension

def Expected.recursion : Prop :=
  provesScheme (RCA0 ∪ analyticSeparation) arithmeticTransfiniteRecursion

end PC2D1.FND05.RMSepToATR

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_11

namespace PC2D1.FND05.RMATRtoSep
open PC2D1.FND04 TwoSort RM RMTrees

/-- The separator includes the first predicate and misses the second.
The outer closure treats their remaining parameters jointly. -/
def separationInstance (x u : Nat) (p q : Formula) : Sentence :=
  close (.imp (.all x (.imp p q.neg))
    (.exSet u (.all x (.conj (.imp p (.mem (.var x) u))
      (.imp q (Formula.mem (.var x) u).neg)))))

def analyticSeparation : Theory :=
  {s | ∃ x u p q, Analytic p ∧ Analytic q ∧ u ∉ p.fs ∧ u ∉ q.fs ∧
    s = separationInstance x u p q}

namespace Expected
def separationInstanceType := Nat → Nat → Formula → Formula → Sentence
def analyticSeparationType := Theory
def comprehensionFromATR : Prop := provesScheme ATR0 ACA0
def separationFromATR : Prop := provesScheme ATR0 analyticSeparation
end Expected
end PC2D1.FND05.RMATRtoSep

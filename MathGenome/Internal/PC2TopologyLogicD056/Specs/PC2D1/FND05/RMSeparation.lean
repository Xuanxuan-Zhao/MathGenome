import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMSeparation
open PC2D1.FND04 TwoSort RM RMRecords RMTrees

def disjointTests (x : Nat) (p q : Formula) : Formula :=
  .all x (.imp p q.neg)

def separates (x u : Nat) (p q : Formula) : Formula :=
  .all x (.conj (.imp p (.mem (v x) u)) (.imp q (Formula.mem (v x) u).neg))

def separationInstance (x u : Nat) (p q : Formula) : Sentence :=
  close (.imp (disjointTests x p q) (.exSet u (separates x u p q)))

def separation : Theory :=
  {s | ∃ x u p q, Sigma1 p ∧ Sigma1 q ∧ u ∉ p.fs ∧ u ∉ q.fs ∧
    s = separationInstance x u p q}

def Expected.forward : Prop := provesScheme WKL0 separation
end PC2D1.FND05.RMSeparation

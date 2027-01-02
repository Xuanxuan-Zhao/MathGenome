import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PairData

/-! Transparent implementation aliases preserve the shared definitions for all consumers. -/
namespace PC2D1.FND04.PairData.Impl

abbrev T : Nat → Nat := PairData.T
abbrev pairT : Nat → Nat → Nat := PairData.pairT
abbrev diagonalT : Nat → Nat := PairData.diagonalT
abbrev sndT : Nat → Nat := PairData.sndT
abbrev fstT : Nat → Nat := PairData.fstT
abbrev tupleT : List Nat → Nat := PairData.tupleT

end PC2D1.FND04.PairData.Impl

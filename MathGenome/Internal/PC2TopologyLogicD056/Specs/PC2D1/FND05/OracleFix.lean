import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_01

namespace PC2D1.FND05.OracleFix.Expected
open Oracle OracleBlocks FND04.PairData

/-- The index is constructed from the program text and parameter alone.
Equality of partial values includes simultaneous divergence. -/
def fixedPoint : Prop :=
  ∃ p : ℕ → ℕ → ℕ, Primrec₂ p ∧ Computable₂ p ∧
    ∀ e a X x, phi (p e a) X x = phi e X (pairT a (pairT (p e a) x))

/-- One reader works for every total function supplied by its graph. -/
def graphReader : Prop :=
  (∀ f i j, pairT i j ∈ graph f ↔ f i = j) ∧
  ∃ r, ∀ f i, phi r (graph f) i = Part.some (f i)

end PC2D1.FND05.OracleFix.Expected

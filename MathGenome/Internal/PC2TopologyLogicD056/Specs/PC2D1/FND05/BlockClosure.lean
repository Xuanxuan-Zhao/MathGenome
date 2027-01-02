import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Hierarchy
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartialTrees

namespace PC2D1.FND05.BlockClosure.Expected
open Hierarchy FND04.PairData Oracle

/-- L reads the packed input and p reads the input paired with a list
index. Only entries strictly below L are used. The Boolean selects
the common first quantifier (true for Sigma, false for Pi). -/
def closure : Prop :=
  ∀ (X : Set ℕ) (b : Bool) (n k m : ℕ) (A : Set (Fin m → ℕ))
    (L p : ℕ → ℕ), alternating b n X A →
    functionReducible L X → functionReducible p X →
    alternating b n X {x : Fin k → ℕ |
      ∀ i < L (tupleT (List.ofFn x)),
        PartialTree.unpackTuple m (p (pairT (tupleT (List.ofFn x)) i)) ∈ A} ∧
    alternating b n X {x : Fin k → ℕ |
      ∃ i < L (tupleT (List.ofFn x)),
        PartialTree.unpackTuple m (p (pairT (tupleT (List.ofFn x)) i)) ∈ A}

end PC2D1.FND05.BlockClosure.Expected

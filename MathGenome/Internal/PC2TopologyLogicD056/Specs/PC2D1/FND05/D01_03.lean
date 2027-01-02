import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02

namespace PC2D1.FND05.D01_03.Expected
open BinaryTrees SequenceTrees Oracle

def relativeLowBasis : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧ ∀ (X : Set ℕ) (T : BitTree) (i : ℕ),
    IsInfinite T → computes i X (Oracle.characteristic (code '' T.val)) →
    ∃ P : Cantor, BinaryTrees.IsPath T P ∧
      computes (f i) (jump X) (Oracle.characteristic (jump (join (asSet P) X))) ∧
      turingEquiv (jump (join (asSet P) X)) (jump X)

end PC2D1.FND05.D01_03.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinaryTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_06

namespace PC2D1.FND05.PathObstruction
open Enumeration BinaryTrees SequenceTrees

def constraints (a b : ℕ) (s : BitWord) : Prop :=
  ∀ i (hi : i < s.length),
    (i ∈ WStage a s.length → s[i] = true) ∧
    (i ∈ WStage b s.length → s[i] = false)

namespace Expected

def obstruction : Prop :=
  ∃ (a b : ℕ) (T : BitTree), W a = A₀ ∧ W b = A₁ ∧
    (∀ s, s ∈ T.val ↔ constraints a b s) ∧
    DecidableSet (code '' T.val) ∧ IsInfinite T ∧ IsPath T (bits A₀) ∧
    ∀ x : Cantor, IsPath T x →
      Separator A₀ A₁ (asSet x) ∧ ¬ DecidableSet (asSet x) ∧ ¬ Computable x

end Expected
end PC2D1.FND05.PathObstruction

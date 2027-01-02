import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PathObstruction
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames

namespace PC2D1.FND05.D02_06
open Enumeration BinaryTrees MetricNames RationalCodes

def maximumSpec : Prop :=
  (∃ T : BitTree, DecidableSet (BinaryTrees.code '' T.val) ∧ IsInfinite T ∧
    ∀ x, IsPath T x → ¬ Computable x) ∧
  ∃ f : Set.Icc (0 : ℝ) 1 → ℝ, ComputableMap unitCenter center ∅ f ∧ Continuous f ∧
    (∃ x, ∀ y, f y ≤ f x) ∧
    ∀ x, (∀ y, f y ≤ f x) → ¬ ComputablePoint unitCenter x

end PC2D1.FND05.D02_06

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Covers
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace PC2D1.TOP01.G2_8.Expected
universe u v

def subordinate_weights : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {ι : Type v} [Fintype ι]
    (U : ι → Set X), Covers.OpenCover U →
    ∃ w : ι → X → ℝ, (∀ i, Continuous (w i)) ∧
      (∀ i x, w i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ i, w i x = 1) ∧
      ∀ i x, 0 < w i x ↔ x ∈ U i

end PC2D1.TOP01.G2_8.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.CantorGaps
import Mathlib.Topology.Path
import Mathlib.Topology.MetricSpace.Bounded

open Set
namespace PC2D1.TOP01.GapPasting.Specs
open CantorGaps
universe u

def paste : Prop :=
  ∀ {X : Type u} [MetricSpace X] (g : cantorSet → X), Continuous g →
  ∀ (e : ∀ i, lo i ∈ cantorSet ∧ hi i ∈ cantorSet)
    (p : ∀ i, Path (g ⟨lo i, (e i).1⟩) (g ⟨hi i, (e i).2⟩)),
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i, hi i - lo i < δ →
      Metric.diam (range (p i)) < ε) →
    ∃ F : unitInterval → X, Continuous F ∧
      (∀ t : cantorSet, F ⟨t.val, cantorSet_subset_unitInterval t.property⟩ = g t) ∧
      (∀ i (t : unitInterval), t.val ∈ Icc (lo i) (hi i) →
        F t = (p i).extend ((t.val - lo i) / (hi i - lo i)))

end PC2D1.TOP01.GapPasting.Specs

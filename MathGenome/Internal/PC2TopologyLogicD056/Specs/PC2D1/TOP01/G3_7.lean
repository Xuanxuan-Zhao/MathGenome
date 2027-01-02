import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.SampleAverage
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace PC2D1.TOP01.G3_7.Expected
universe u v

/-- The balls centered at the complement points, subordinate partition and
samples are fixed before choosing the target and the function. -/
def dugundjiExtension : Prop :=
  ∀ {X : Type u} [MetricSpace X] (A : Set X), A.Nonempty → IsClosed A →
    ∃ (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A),
      (∀ i, closure {x | φ i x ≠ 0} ⊆ Metric.ball i (Metric.infDist i.val A / 3)) ∧
      ∀ {L : Type v} [AddCommGroup L] [Module ℝ L] [TopologicalSpace L]
        [T2Space L] [ContinuousAdd L] [ContinuousSMul ℝ L] [LocallyConvexSpace ℝ L]
        (f : C(↥A, L)),
        Continuous (SampleAverage.average φ sample f) ∧
        (∀ a : A, SampleAverage.average φ sample f a.val = f a) ∧
        Set.range (SampleAverage.average φ sample f) ⊆ convexHull ℝ (Set.range f)

end PC2D1.TOP01.G3_7.Expected

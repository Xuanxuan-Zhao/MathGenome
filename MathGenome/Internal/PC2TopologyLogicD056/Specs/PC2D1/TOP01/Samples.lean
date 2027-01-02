import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_10
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace PC2D1.TOP01.Samples.Expected
universe u

/-- The complement itself indexes the balls, including when it is empty. -/
def exists_samples : Prop :=
  ∀ {X : Type u} [MetricSpace X] (A : Set X), A.Nonempty → IsClosed A →
    ∃ (φ : PartitionOfUnity (↥(Aᶜ)) (↥(Aᶜ)) Set.univ) (sample : ↥(Aᶜ) → A),
      (∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (LocallyFinite fun i => closure {x | φ i x ≠ 0}) ∧
      (∀ i, closure {x | φ i x ≠ 0} ⊆ Metric.ball i (Metric.infDist i.val A / 3)) ∧
      (∀ x, ∑ i ∈ φ.finsupport x, φ i x = 1) ∧
      (∀ i, dist i.val (sample i).val < 2 * Metric.infDist i.val A) ∧
      ∀ x (a : A) i, φ i x ≠ 0 →
        dist (sample i).val a.val < (9 / 2 : ℝ) * dist x.val a.val

end PC2D1.TOP01.Samples.Expected

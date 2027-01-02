import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Covers
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

namespace PC2D1.TOP01.G1_10.Expected
universe u v

def metricPartition : Prop :=
  ∀ {X : Type u} {ι : Type v} [MetricSpace X] (U : ι → Set X), Covers.OpenCover U →
    ∃ φ : PartitionOfUnity ι X Set.univ,
      (∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (LocallyFinite fun i => closure {x | φ i x ≠ 0}) ∧
      (∀ i, closure {x | φ i x ≠ 0} ⊆ U i) ∧
      ∀ x, ∑ i ∈ φ.finsupport x, φ i x = 1

end PC2D1.TOP01.G1_10.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_8
import Mathlib.Topology.UniformSpace.HeineCantor

universe u v

/-- A continuous map on a compact metric space has a single δ for all pairs. -/
theorem PC2D1.TOP01.compactUniformContinuity
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    (f : X → Y) (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : X, dist x y < δ → dist (f x) (f y) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  exact ⟨δ, hδ, fun x y hxy => h hxy⟩

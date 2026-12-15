import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Specs.Geo05

/-- Positive continuous ambient densities approximating an absolutely continuous probability
in (L^1), with narrow convergence of the corresponding probabilities on the embedded space. -/
def exists_positive_continuous_density_approximation : Prop :=
  ∀ {X Z : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompactSpace Z] (i : X → Z), Isometry i →
    ∀ (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m], μ ≪ m →
    ∃ (f : ℕ → C(Z, ℝ)) (ν : ℕ → ProbabilityMeasure X),
      (∀ n z, 0 < f n z) ∧
      (∀ n, (∫ x, f n (i x) ∂m) = 1) ∧
      (∀ n, (ν n : Measure X) = m.withDensity (fun x ↦ ENNReal.ofReal (f n (i x)))) ∧
      Tendsto (fun n ↦ ∫ x, ‖f n (i x) - entropyDensity μ m x‖ ∂m) atTop (𝓝 0) ∧
      Tendsto ν atTop (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure X))

end Specs.Geo05

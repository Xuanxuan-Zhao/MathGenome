import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Tightness
import Mathlib.Topology.ContinuousMap.CompactlySupported

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace Specs.JointAnalysis.AN03.D03_05

/-- Index zero corresponds to the first measure in the example. -/
def lossOfMass : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    let ν : Measure ℝ := ENNReal.ofReal (1 - α) • Measure.dirac (0 : ℝ)
    let μ : ℕ → Measure ℝ := fun n =>
      ν + ENNReal.ofReal α • Measure.dirac ((n : ℝ) + 1)
    (∀ n, IsProbabilityMeasure (μ n)) ∧
    ν Set.univ = ENNReal.ofReal (1 - α) ∧
    (∀ f : C_c(ℝ, ℝ), Tendsto (fun n => ∫ x, f x ∂μ n) atTop
      (𝓝 (∫ x, f x ∂ν))) ∧
    ¬ ∃ (s : ℕ → ℕ) (_ : StrictMono s) (ρ : ProbabilityMeasure ℝ),
      ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ x, f x ∂μ (s k)) atTop
        (𝓝 (∫ x, f x ∂(ρ : Measure ℝ)))

end Specs.JointAnalysis.AN03.D03_05

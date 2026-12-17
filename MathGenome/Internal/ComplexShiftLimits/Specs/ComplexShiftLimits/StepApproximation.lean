import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkedLimit

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ComplexShiftLimits.StepApproximationSpec

open NoiseSpec NoiseDataSpec MarkedLimitSpec

/-- Admissible step rows realize prescribed strip and squared-angle data.
The rotation is obtained along the same sequence as the measure limits. -/
def stepApproximationStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (B : JumpMeasure), IsNoiseIntensity μ →
    ∃ (K : ℕ → PartSize → Circle) (γ : Circle),
      (∀ j, IsIntervalStepMark (K j)) ∧
      (∃ C : ℝ≥0, ∀ j, stepEnergy (K j) ≤ (C : ℝ≥0∞)) ∧
      PrescribedMarkLimits (fun j => stepMarkMeasure (K j)) μ B γ

/-- Every represented one-site law belongs to the weak closure of the step laws. -/
def representedNoiseMemCircleNoiseStatement : Prop :=
  ∀ ρ : ProbabilityMeasure Circle, IsRepresentedNoise ρ → ρ ∈ circleNoise

end ComplexShiftLimits.StepApproximationSpec

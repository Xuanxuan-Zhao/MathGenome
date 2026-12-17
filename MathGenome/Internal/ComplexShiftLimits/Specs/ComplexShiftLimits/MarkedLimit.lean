import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkExtraction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Compensation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkedSeparation

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ComplexShiftLimits.MarkedLimitSpec

open MarkExtractionSpec NoiseDataSpec
open NoiseSpec (PartSize IsIntervalStepMark stepNoiseLaw)
open ShiftLimits.BinIntensitySpec (WeakLimit)

noncomputable section

/-- The three prescribed limits before choosing any sequence of small cutoffs. -/
def PrescribedMarkLimits (rows : ℕ → Measure MarkedPart) (μ : Measure MarkedPart)
    (B : JumpMeasure) (γ : Circle) : Prop :=
  IsNoiseIntensity μ ∧
  (∀ ε > 0, WeakLimit (fun j => ambientStrip (rows j) ε) (ambientStrip μ ε)) ∧
  WeakLimit (fun j => squaredAngleMeasure (rows j))
    (squaredAngleMeasure μ + (B : Measure Angle).map atZero) ∧
  Tendsto (fun j => noiseRotation (rows j)) atTop (𝓝 γ)

def primeMarkedLimitStatement : Prop :=
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) →
    (∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C) →
    ∀ (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle),
      PrescribedMarkLimits (fun j => primeMarkMeasure (N j) (g j)) μ B γ →
      ∀ (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
        (Q : MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
        IsNoiseDisintegration μ κ → IsCompensatedPartitionSum μ 1 κ Q → IsJumpLaw B J →
        Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (fun n => g j n))
          atTop (𝓝 (rotatedNoiseLaw γ J κ Q))

def stepMarkedLimitStatement : Prop :=
  ∀ (K : ℕ → PartSize → Circle),
    (∀ j, IsIntervalStepMark (K j)) →
    (∃ C : ℝ≥0, ∀ j, stepEnergy (K j) ≤ (C : ℝ≥0∞)) →
    ∀ (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle),
      PrescribedMarkLimits (fun j => stepMarkMeasure (K j)) μ B γ →
      ∀ (κ : Kernel PartSize Angle) [IsMarkovKernel κ]
        (Q : MarkedPartition → ℝ) (J : ProbabilityMeasure Circle),
        IsNoiseDisintegration μ κ → IsCompensatedPartitionSum μ 1 κ Q → IsJumpLaw B J →
        Tendsto (fun j => stepNoiseLaw (K j)) atTop (𝓝 (rotatedNoiseLaw γ J κ Q))

abbrev PrescribedMarkLimitsType := type_of% PrescribedMarkLimits

end

end ComplexShiftLimits.MarkedLimitSpec

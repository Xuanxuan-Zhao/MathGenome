import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Compensation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkExtraction

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ComplexShiftLimits.ZoomSpec

open NoiseSpec (PartSize fourierMoment)
open NoiseDataSpec MarkExtractionSpec
open ShiftLimits.BinIntensitySpec (WeakLimit)

noncomputable section

/-- The cap extends the rescaling to the whole domain. On the restricted
measure it is exactly division by the scale. -/
def rescaleSize (a x : PartSize) : PartSize :=
  ⟨min 1 ((x : ℝ) / (a : ℝ)), lt_min zero_lt_one (div_pos x.2.1 a.2.1), min_le_left _ _⟩

def zoomIntensity (a : PartSize) (μ : Measure MarkedPart) : Measure MarkedPart :=
  (μ.restrict {z | (z.1 : ℝ) ≤ (a : ℝ)}).map (fun z => (rescaleSize a z.1, z.2))

abbrev zoomIntensityType := type_of% @zoomIntensity

def zoomAdmissibleStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (a : PartSize), IsNoiseIntensity μ →
    IsNoiseIntensity (zoomIntensity a μ)

def zoomMarkLimitsStatement : Prop :=
  ∀ (μj : ℕ → Measure MarkedPart) (μ : Measure MarkedPart) (B : JumpMeasure)
    (aj : ℕ → PartSize) (a : PartSize),
    IsNoiseIntensity μ → Tendsto aj atTop (𝓝 a) →
    (∀ ε > 0, (∀ j, IsFiniteMeasure (ambientStrip (μj j) ε)) ∧
      WeakLimit (fun j => ambientStrip (μj j) ε) (ambientStrip μ ε)) →
    (∀ j, IsFiniteMeasure (squaredAngleMeasure (μj j))) →
    WeakLimit (fun j => squaredAngleMeasure (μj j))
      (squaredAngleMeasure μ + (B : Measure Angle).map atZero) →
    (∀ ε > 0, WeakLimit (fun j => ambientStrip (zoomIntensity (aj j) (μj j)) ε)
      (ambientStrip (zoomIntensity a μ) ε)) ∧
    WeakLimit (fun j => squaredAngleMeasure (zoomIntensity (aj j) (μj j)))
      (squaredAngleMeasure (zoomIntensity a μ) + (B : Measure Angle).map atZero)

/-- The law at scale a uses independent jump and marked partition samples,
with no deterministic rotation. -/
def IsZoomNoise (μ : Measure MarkedPart) (a : PartSize) (J ρ : ProbabilityMeasure Circle) : Prop :=
  ∃ (κ : Kernel PartSize Angle) (_ : IsMarkovKernel κ) (Q : MarkedPartition → ℝ),
    IsNoiseDisintegration (zoomIntensity a μ) κ ∧
    IsCompensatedPartitionSum (zoomIntensity a μ) 1 κ Q ∧
    ρ = rotatedNoiseLaw 1 J κ Q

abbrev IsZoomNoiseType := type_of% @IsZoomNoise

def zoomNoiseExistsUniqueStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (a : PartSize) (J : ProbabilityMeasure Circle),
    IsNoiseIntensity μ → ∃! ρ : ProbabilityMeasure Circle, IsZoomNoise μ a J ρ

/-- The filter of positive scales in the model tending to zero. -/
def smallScales : Filter PartSize := comap Subtype.val (𝓝[>] (0 : ℝ))

def zoomSmallLimitStatement : Prop :=
  ∀ (μ : Measure MarkedPart) (B : JumpMeasure) (J : ProbabilityMeasure Circle)
    (ρ : PartSize → ProbabilityMeasure Circle),
    IsNoiseIntensity μ → IsJumpLaw B J → (∀ a, IsZoomNoise μ a J (ρ a)) →
    Tendsto ρ smallScales (𝓝 J) ∧
      ∀ b : ℤ, fourierMoment J b ≠ 0 ∧ ∀ᶠ a in smallScales, fourierMoment (ρ a) b ≠ 0

end
end ComplexShiftLimits.ZoomSpec

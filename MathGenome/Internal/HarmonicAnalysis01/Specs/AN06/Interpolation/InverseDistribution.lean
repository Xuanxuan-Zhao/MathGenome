import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement

/-! The strict distribution and its generalized inverse, with extended values. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AN06.Interpolation.InverseDistributionSpec

open RearrangementSpec

/-- Continuity of the strict distribution from the right, also at infinite values. -/
def DistributionRightContinuous : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E}, AEMeasurable (fun x => ‖f x‖) μ →
    ∀ a : ℝ, Tendsto (distributionValue μ f) (𝓝[>] a) (𝓝 (distributionValue μ f a))

/-- The strict comparison for the generalized inverse. -/
def LtRearrangementIff : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E}, AEMeasurable (fun x => ‖f x‖) μ →
    ∀ {s a : ℝ}, 0 < s → 0 ≤ a →
      (ENNReal.ofReal a < rearrangementValue μ f s ↔
        ENNReal.ofReal s < distributionValue μ f a)

/-- The rearrangement is antitone and is already the right-continuous version on `(0, ∞)`. -/
def RearrangementRightContinuous : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E}, AEMeasurable (fun x => ‖f x‖) μ →
    ∀ {s : ℝ}, 0 < s →
      Tendsto (rearrangementValue μ f) (𝓝[>] s) (𝓝 (rearrangementValue μ f s))

/-- The two nonnegative functions have equal strict superlevel measures. -/
def RearrangementEquimeasurable : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E}, AEMeasurable (fun x => ‖f x‖) μ →
    ∀ {a : ℝ}, 0 ≤ a →
      (volume.restrict (Ioi (0 : ℝ))) {s | ENNReal.ofReal a < rearrangementValue μ f s} =
        distributionValue μ f a

/-- The layer-cake identity for a truncated integral of the rearrangement. -/
def LintegralRearrangement : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E}, AEMeasurable (fun x => ‖f x‖) μ →
    ∀ {t : ℝ}, 0 < t →
      (∫⁻ s in Ioo (0 : ℝ) t, rearrangementValue μ f s ∂volume) =
        ∫⁻ a in Ioi (0 : ℝ), min (ENNReal.ofReal t) (distributionValue μ f a) ∂volume

/-- The essential-supremum Lorentz expression is the finite-exponent weak size. -/
def LorentzSizeTopEqWeakSize : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E}, AEMeasurable (fun x => ‖f x‖) μ →
    ∀ {p : ℝ}, 1 ≤ p → lorentzSizeValue μ p ∞ f = weakSizeValue μ p f

end AN06.Interpolation.InverseDistributionSpec

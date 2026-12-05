import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement

/-! The size equality and continuous inclusions in Proposition 8.6. -/

open MeasureTheory
open scoped ENNReal

namespace AN06.Interpolation.LorentzEmbeddingsSpec

open RearrangementSpec

/-- At matching exponents the Lorentz expression is the ordinary extended Lebesgue norm. -/
def LorentzSizeSelf : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {p : ℝ},
    AEStronglyMeasurable f μ → 1 ≤ p →
    lorentzSizeValue μ p (ENNReal.ofReal p) f = eLpNorm f (ENNReal.ofReal p) μ

/-- On a.e. strongly measurable representatives the two finiteness conditions agree. -/
def MemLpIffLorentzSizeSelf : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {p : ℝ}, 1 ≤ p →
    (MemLp f (ENNReal.ofReal p) μ ↔
      AEStronglyMeasurable f μ ∧ lorentzSizeValue μ p (ENNReal.ofReal p) f < ∞)

/-- A continuous inclusion for all ordered secondary exponents, including infinity.
The bound uses a uniform constant valid throughout the stated exponent range. -/
def LorentzSizeLeOfSecondaryLe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) {p : ℝ} {r₀ r₁ : ℝ≥0∞},
    1 ≤ p → 1 ≤ r₀ → r₀ ≤ r₁ →
    lorentzSizeValue μ p r₁ f ≤ 4 * lorentzSizeValue μ p r₀ f

/-- The inclusion preserves finiteness of the defining Lorentz expression. -/
def LorentzSizeFiniteOfSecondaryLe : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {p : ℝ} {r₀ r₁ : ℝ≥0∞},
    1 ≤ p → 1 ≤ r₀ → r₀ ≤ r₁ →
    lorentzSizeValue μ p r₀ f < ∞ → lorentzSizeValue μ p r₁ f < ∞

/-- The weak endpoint of the embedding, expressed by the distribution supremum. -/
def WeakSizeLeLorentzSize : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} {p : ℝ} {r : ℝ≥0∞},
    AEMeasurable (fun x => ‖f x‖) μ → 1 ≤ p → 1 ≤ r →
    weakSizeValue μ p f ≤ 4 * lorentzSizeValue μ p r f

end AN06.Interpolation.LorentzEmbeddingsSpec

import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic

/-! The rearrangement expression in (8.2) and its comparison with the Lebesgue
K-functional. The scale is parametrized by (v>0), with (t=v^{1/p₀-1/p₁}). -/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AN06.Interpolation.LebesgueKComparisonSpec

open RearrangementSpec
set_option linter.checkUnivs false

/-- The reciprocal exponent, with (1/∞=0). -/
noncomputable def kExponent (p₀ p₁ : ℝ≥0∞) : ℝ :=
  p₀.toReal⁻¹ - p₁.toReal⁻¹

/-- The (L^{p₀}(ds)) expression on (0<s<v). -/
noncomputable def rearrangementHeadValue {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (p₀ : ℝ≥0∞) (f : X → E) (v : ℝ) : ℝ≥0∞ :=
  (∫⁻ s in Ioo 0 v, rearrangementValue μ f s ^ p₀.toReal ∂volume) ^ p₀.toReal⁻¹

/-- The (L^{p₁}(ds)) tail for a finite exponent, and (f^*(v)) at infinity. -/
noncomputable def rearrangementTailValue {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (p₁ : ℝ≥0∞) (f : X → E) (v : ℝ) : ℝ≥0∞ :=
  if p₁ = ∞ then rearrangementValue μ f v
  else (∫⁻ s in Ioi v, rearrangementValue μ f s ^ p₁.toReal ∂volume) ^ p₁.toReal⁻¹

/-- The unweighted expression (B(v,f)) in (8.2). -/
noncomputable def rearrangementKValue {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (p₀ p₁ : ℝ≥0∞) (f : X → E) (v : ℝ) : ℝ≥0∞ :=
  rearrangementHeadValue μ p₀ f v +
    ENNReal.ofReal v ^ kExponent p₀ p₁ * rearrangementTailValue μ p₁ f v

def RearrangementHeadType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ≥0∞ → (X → E) → ℝ → ℝ≥0∞

abbrev RearrangementTailType := RearrangementHeadType

def RearrangementKType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ≥0∞ → ℝ≥0∞ → (X → E) → ℝ → ℝ≥0∞

/-- The upper estimate also applies before membership in the sum is known. -/
def LebesgueKLeRearrangementK : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [SigmaFinite μ] {p₀ p₁ : ℝ≥0∞} {f : X → E} {v : ℝ},
    1 ≤ p₀ → p₀ < p₁ → 0 < v → AEStronglyMeasurable f μ →
    lebesgueKValue μ p₀ p₁ f (v ^ kExponent p₀ p₁) ≤ 2 * rearrangementKValue μ p₀ p₁ f v

/-- The lower estimate uses one finite positive constant per pair of exponents. -/
def RearrangementKLeLebesgueK : Prop :=
  ∀ {p₀ p₁ : ℝ≥0∞}, 1 ≤ p₀ → p₀ < p₁ → ∃ C : ℝ≥0, 0 < C ∧
    ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
      {μ : Measure X} [SigmaFinite μ] {f : X → E} {v : ℝ},
      0 < v → memLebesgueSumValue μ p₀ p₁ f →
      rearrangementKValue μ p₀ p₁ f v ≤ (C : ℝ≥0∞) *
        lebesgueKValue μ p₀ p₁ f (v ^ kExponent p₀ p₁)

/-- Finiteness of (8.2) characterizes the algebraic sum for measurable inputs. -/
def RearrangementKFinite : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [SigmaFinite μ] {p₀ p₁ : ℝ≥0∞} {f : X → E} {v : ℝ},
    1 ≤ p₀ → p₀ < p₁ → 0 < v → AEStronglyMeasurable f μ →
    (rearrangementKValue μ p₀ p₁ f v < ∞ ↔ memLebesgueSumValue μ p₀ p₁ f)

/-- The parametrization covers every positive (t) by taking (v=t^{1/β}). -/
def KScale : Prop :=
  ∀ {p₀ p₁ : ℝ≥0∞} {t : ℝ}, 1 ≤ p₀ → p₀ < p₁ → 0 < t →
    0 < kExponent p₀ p₁ ∧ 0 < t ^ (kExponent p₀ p₁)⁻¹ ∧
    (t ^ (kExponent p₀ p₁)⁻¹) ^ kExponent p₀ p₁ = t

/-- Scalar rescaling at the magnitude threshold preserves the phase of the input. -/
noncomputable def clipMagnitudeValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ) (x : E) : E :=
  if k < ‖x‖ then (k / ‖x‖) • x else x

abbrev ClipMagnitudeType := ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E], ℝ → E → E

/-- The excess and clipped inputs furnish an admissible decomposition of finite cost. -/
def ClippedLebesgueDecomposition : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [SigmaFinite μ] {p₀ p₁ : ℝ≥0∞} {f : X → E} {v : ℝ},
    1 ≤ p₀ → p₀ < p₁ → 0 < v → AEStronglyMeasurable f μ →
    rearrangementKValue μ p₀ p₁ f v < ∞ →
    let k := (rearrangementValue μ f v).toReal
    let h := fun x => clipMagnitudeValue k (f x)
    let g := fun x => f x - h x
    lebesgueDecompositionValue μ p₀ p₁ f g h ∧
      eLpNorm g p₀ μ + ENNReal.ofReal (v ^ kExponent p₀ p₁) * eLpNorm h p₁ μ ≤
        2 * rearrangementKValue μ p₀ p₁ f v

end AN06.Interpolation.LebesgueKComparisonSpec

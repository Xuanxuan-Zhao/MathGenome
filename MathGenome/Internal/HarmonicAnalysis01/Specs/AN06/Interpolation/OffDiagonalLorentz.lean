import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Interpolation.Marcinkiewicz

/-! Lorentz-space part of AN06-C04-06. Primary exponents are represented by
their reciprocals in `[0, 1]`, with zero representing infinity. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Interpolation.OffDiagonalLorentzSpec

open RearrangementSpec
open ExpandedFA.Interpolation.MarcinkiewiczSpec (SublinearOn)

universe u v w

/-- The Lorentz size at reciprocal exponent `a`, with ordinary essential
supremum at the infinite endpoint. -/
noncomputable def size {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (a : ℝ) (r : ℝ≥0∞) (f : X → E) : ℝ≥0∞ :=
  if a = 0 then lorentzEndpointSizeValue μ f else lorentzSizeValue μ a⁻¹ r f

/-- The a.e. measurable elements of the stated Lorentz space. -/
def MemLorentz {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (a : ℝ) (r : ℝ≥0∞) (f : X → E) : Prop :=
  AEStronglyMeasurable f μ ∧ size μ a r f < ∞

/-- The common input domain, consisting of a.e. sums of the Lorentz endpoints. -/
def sumDomain {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (a₀ a₁ : ℝ) (f : X → E) : Prop :=
  ∃ g h : X → E, MemLorentz μ a₀ 1 g ∧ MemLorentz μ a₁ 1 h ∧
    f =ᵐ[μ] g + h

/-- The endpoint weak estimate with ordinary `L∞` at infinite exponents. -/
def WeakBound {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) (a b : ℝ) (M : ℝ≥0)
    (T : (X → 𝕜) → Y → 𝕜) : Prop :=
  ∀ f, MemLorentz μ a 1 f → size ν b ∞ (T f) ≤ (M : ℝ≥0∞) * size μ a 1 f

/-- Intermediate Lorentz inputs belong to the algebraic sum of the two endpoints. -/
def LorentzSumMembership : Prop :=
  ∀ {X : Type u} {𝕜 : Type w} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) [SigmaFinite μ] {a₀ a a₁ : ℝ} {r : ℝ≥0∞},
    0 ≤ a₁ → a₁ < a → a < a₀ → a₀ ≤ 1 → 1 ≤ r →
    ∀ f : X → 𝕜, MemLorentz μ a r f → sumDomain μ a₀ a₁ f

/-- Both orders of the output exponents are allowed. The bound is uniform
in the spaces, the operator and the input. -/
def OffDiagonalInterpolation : Prop :=
  ∀ (a₀ a₁ b₀ b₁ θ : ℝ) (r : ℝ≥0∞) (M₀ M₁ : ℝ≥0),
    0 ≤ a₁ → a₁ < a₀ → a₀ ≤ 1 →
    0 ≤ b₀ → b₀ ≤ 1 → 0 ≤ b₁ → b₁ ≤ 1 → b₀ ≠ b₁ →
    0 < θ → θ < 1 → 1 ≤ r →
    let a := (1 - θ) * a₀ + θ * a₁
    let b := (1 - θ) * b₀ + θ * b₁
    ∃ C : ℝ≥0,
      ∀ {X : Type u} {Y : Type v} {𝕜 : Type w}
        [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
        (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
        (T : (X → 𝕜) → Y → 𝕜),
        SublinearOn μ ν (sumDomain μ a₀ a₁) T →
        WeakBound μ ν a₀ b₀ M₀ T → WeakBound μ ν a₁ b₁ M₁ T →
        ∀ f, MemLorentz μ a r f →
          sumDomain μ a₀ a₁ f ∧ MemLorentz ν b r (T f) ∧
            size ν b r (T f) ≤ (C : ℝ≥0∞) * size μ a r f

end AN06.Interpolation.OffDiagonalLorentzSpec

import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.OffDiagonalLorentz

/-! Both conclusions of the off-diagonal Marcinkiewicz theorem (AN06-C04-06). -/

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Interpolation.OffDiagonalMarcinkiewiczSpec

open ExpandedFA.Interpolation.MarcinkiewiczSpec (SublinearOn)

universe u v w

/-- Off-diagonal interpolation on the Lorentz endpoint sum, for all secondary
exponents in `[1, ∞]` and either order of the distinct output exponents. -/
def LorentzInterpolation : Prop := OffDiagonalLorentzSpec.OffDiagonalInterpolation.{u, v, w}

/-- Convert a reciprocal exponent to a Lebesgue exponent, with zero representing
infinity. -/
noncomputable def exponent (a : ℝ) : ℝ≥0∞ :=
  if a = 0 then ∞ else ENNReal.ofReal a⁻¹

/-- The weak endpoint bound on ordinary Lebesgue inputs. At output exponent
infinity the bound uses the ordinary essential-supremum norm. -/
def LebesgueWeakBound {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [RCLike 𝕜] (μ : Measure X) (ν : Measure Y) (a b : ℝ) (M : ℝ≥0)
    (T : (X → 𝕜) → Y → 𝕜) : Prop :=
  ∀ f, MemLp f (exponent a) μ →
    (if b = 0 then eLpNorm (T f) ∞ ν else RearrangementSpec.weakSizeValue ν b⁻¹ (T f)) ≤
      (M : ℝ≥0∞) * eLpNorm f (exponent a) μ

/-- Strong interpolation for an operator sublinear on the Lorentz endpoint sum
with weak estimates on the ordinary Lebesgue endpoints. The comparison `b ≤ a`
expresses `p ≤ q` for reciprocal exponents. -/
def LebesgueInterpolation : Prop :=
  ∀ (a₀ a₁ b₀ b₁ θ : ℝ) (M₀ M₁ : ℝ≥0),
    0 ≤ a₁ → a₁ < a₀ → a₀ ≤ 1 →
    0 ≤ b₀ → b₀ ≤ 1 → 0 ≤ b₁ → b₁ ≤ 1 → b₀ ≠ b₁ →
    0 < θ → θ < 1 →
    let a := (1 - θ) * a₀ + θ * a₁
    let b := (1 - θ) * b₀ + θ * b₁
    b ≤ a →
    ∃ C : ℝ≥0,
      ∀ {X : Type u} {Y : Type v} {𝕜 : Type w}
        [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
        (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
        (T : (X → 𝕜) → Y → 𝕜),
        SublinearOn μ ν (OffDiagonalLorentzSpec.sumDomain μ a₀ a₁) T →
        LebesgueWeakBound μ ν a₀ b₀ M₀ T → LebesgueWeakBound μ ν a₁ b₁ M₁ T →
        ∀ f, MemLp f (exponent a) μ →
          OffDiagonalLorentzSpec.sumDomain μ a₀ a₁ f ∧
            RearrangementSpec.memLebesgueSumValue μ (exponent a₀) (exponent a₁) f ∧
            MemLp (T f) (exponent b) ν ∧
            eLpNorm (T f) (exponent b) ν ≤ (C : ℝ≥0∞) * eLpNorm f (exponent a) μ

end AN06.Interpolation.OffDiagonalMarcinkiewiczSpec

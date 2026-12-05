import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Interpolation.RieszThorin

open MeasureTheory
open scoped ENNReal

universe u v

namespace Specs.AN06.Interpolation.RieszThorin

open ExpandedFA.Interpolation.RieszThorinSpec (SumSpace Interpolates EndpointBound)

/-- Riesz–Thorin for a single complex-linear operator on the algebraic sum.
The interpolated input belongs to that sum, and the image under the same operator
is in the interpolated target space with the geometric norm bound. -/
def Statement : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (p₀ p₁ q₀ q₁ p q : ℝ≥0∞)
    [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    (θ M₀ M₁ : ℝ), 0 < θ → θ < 1 → 0 ≤ M₀ → 0 ≤ M₁ →
    Interpolates p₀ p₁ p θ → Interpolates q₀ q₁ q θ →
    ∀ T : SumSpace μ p₀ p₁ →ₗ[ℂ] (Y →ₘ[ν] ℂ),
      EndpointBound T p₀ q₀ M₀ → EndpointBound T p₁ q₁ M₁ →
      ∀ f : Lp ℂ p μ, ∃ hf : (f : X →ₘ[μ] ℂ) ∈ SumSpace μ p₀ p₁,
        MemLp (T ⟨f, hf⟩) q ν ∧
          (eLpNorm (T ⟨f, hf⟩) q ν).toReal ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖

end Specs.AN06.Interpolation.RieszThorin

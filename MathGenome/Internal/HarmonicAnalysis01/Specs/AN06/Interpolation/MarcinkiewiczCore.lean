import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Interpolation.Marcinkiewicz

/-! The strong estimates of AN06-C04-02. -/

open MeasureTheory Set
open scoped ENNReal NNReal

universe u v w

namespace AN06.Interpolation.MarcinkiewiczCoreSpec

open ExpandedFA.Interpolation.MarcinkiewiczSpec

/-- The strong interior estimate for one sublinear operator on the sum of
the endpoint spaces. Endpoint bounds are weak at finite exponents and
strong at infinity. -/
def SumInterpolation : Prop :=
  ∀ (p₀ p₁ p : ℝ≥0∞) (C₀ C₁ : ℝ≥0), 1 ≤ p₀ → p₀ < p → p < p₁ →
  ∃ K : ℝ≥0,
    ∀ {X : Type u} {Y : Type v} {𝕜 : Type w}
      [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
      (μ : Measure X) (ν : Measure Y) (T : (X → 𝕜) → Y → 𝕜),
      SublinearOn μ ν (sumDomain μ p₀ p₁) T →
      endpointBound μ ν p₀ C₀ T →
      endpointBound μ ν p₁ C₁ T →
      ∀ f, MemLp f p μ →
        sumDomain μ p₀ p₁ f ∧ MemLp (T f) p ν ∧
          eLpNorm (T f) p ν ≤ (K : ℝ≥0∞) * eLpNorm f p μ

/-- Both parts of each positive magnitude truncation belong to the initial
domain as almost-everywhere classes. -/
def TruncationStable {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (D : Submodule 𝕜 (Lp 𝕜 p μ)) : Prop :=
  ∀ (f : D) (a : ℝ), 0 < a →
    ∃ g h : D,
      (g.1 : X → 𝕜) =ᵐ[μ] {x | a < ‖f.1 x‖}.indicator (f.1 : X → 𝕜) ∧
      (h.1 : X → 𝕜) =ᵐ[μ] {x | a < ‖f.1 x‖}ᶜ.indicator (f.1 : X → 𝕜)

/-- The interior bound on an arbitrary truncation-stable linear initial
domain. The endpoint hypotheses concern the endpoint members of that domain.
Density is used for the subsequent completion step. -/
def InitialDomainInterpolation : Prop :=
  ∀ (p₀ p₁ p : ℝ≥0∞) [Fact (1 ≤ p)] (C₀ C₁ : ℝ≥0),
    1 ≤ p₀ → p₀ < p → p < p₁ →
    ∃ K : ℝ≥0,
      ∀ {X : Type u} {Y : Type v} {𝕜 : Type w}
        [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
        (μ : Measure X) (ν : Measure Y)
        (D : Submodule 𝕜 (Lp 𝕜 p μ)) (T : D →ₗ[𝕜] (Y →ₘ[ν] 𝕜)),
        TruncationStable D →
        (∀ f, MemLp (f.1 : X → 𝕜) p₀ μ → endpointEstimate μ ν p₀ C₀ f.1 (T f)) →
        (∀ f, MemLp (f.1 : X → 𝕜) p₁ μ → endpointEstimate μ ν p₁ C₁ f.1 (T f)) →
        ∀ f, MemLp (T f : Y → 𝕜) p ν ∧
          eLpNorm (T f : Y → 𝕜) p ν ≤ (K : ℝ≥0∞) * eLpNorm (f.1 : X → 𝕜) p μ

end AN06.Interpolation.MarcinkiewiczCoreSpec

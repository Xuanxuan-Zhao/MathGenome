import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.MarcinkiewiczCore
import Mathlib.Analysis.Normed.Operator.Basic

/-! Statements of AN06-C04-02. -/

open MeasureTheory
open scoped ENNReal NNReal

universe u v w

namespace AN06.Interpolation.MarcinkiewiczSpec

open ExpandedFA.Interpolation.MarcinkiewiczSpec (endpointEstimate)
open MarcinkiewiczCoreSpec (TruncationStable)

/-- Diagonal weak endpoint bounds give a strong bound at each strict interior exponent. -/
def SumBound : Prop := MarcinkiewiczCoreSpec.SumInterpolation.{u,v,w}

/-- A linear operator on a dense, truncation-stable initial subspace extends
to a bounded linear operator, uniquely among continuous linear operators
agreeing with it on the initial subspace. -/
def DenseDomainExtension : Prop :=
  ∀ (p₀ p₁ p : ℝ≥0∞) (C₀ C₁ : ℝ≥0) (hp₀ : 1 ≤ p₀) (h₀ : p₀ < p), p < p₁ →
    letI : Fact (1 ≤ p) := ⟨hp₀.trans h₀.le⟩
    ∃ K : ℝ≥0,
      ∀ {X : Type u} {Y : Type v} {𝕜 : Type w}
        [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
        (μ : Measure X) (ν : Measure Y)
        (D : Submodule 𝕜 (Lp 𝕜 p μ)) (T : D →ₗ[𝕜] (Y →ₘ[ν] 𝕜)),
        Dense (D : Set (Lp 𝕜 p μ)) →
        TruncationStable D →
        (∀ f, MemLp (f.1 : X → 𝕜) p₀ μ → endpointEstimate μ ν p₀ C₀ f.1 (T f)) →
        (∀ f, MemLp (f.1 : X → 𝕜) p₁ μ → endpointEstimate μ ν p₁ C₁ f.1 (T f)) →
        ∃ S : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν,
          ‖S‖ ≤ (K : ℝ) ∧
          (∀ f : D, (S f.1 : Y → 𝕜) =ᵐ[ν] T f) ∧
          ∀ S' : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p ν,
            (∀ f : D, (S' f.1 : Y → 𝕜) =ᵐ[ν] T f) → S' = S

end AN06.Interpolation.MarcinkiewiczSpec

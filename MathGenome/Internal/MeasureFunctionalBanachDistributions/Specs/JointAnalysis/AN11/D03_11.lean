import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorSobolev
open MeasureTheory P102.U4 TopologicalSpace
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

def integerProduct : Prop :=
  ∀ (d m : ℕ), 1 ≤ m → ∀ (p : ℝ), 1 < p →
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {𝕜 : Type} [RCLike 𝕜] [Fact (1 ≤ ENNReal.ofReal p)]
      (u v : P102.U4.Sobolev 𝕜 (⊤ : Opens (Space d)) m (ENNReal.ofReal p)),
      MemLp (sobolevUnderlying u : Space d → 𝕜) ⊤ volume →
      MemLp (sobolevUnderlying v : Space d → 𝕜) ⊤ volume →
      ∃ w : P102.U4.Sobolev 𝕜 (⊤ : Opens (Space d)) m (ENNReal.ofReal p),
        (sobolevUnderlying w : Space d → 𝕜) =ᵐ[volume]
          (sobolevUnderlying u : Space d → 𝕜) * (sobolevUnderlying v : Space d → 𝕜) ∧
        ‖w‖ₑ ≤ C * (eLpNorm (sobolevUnderlying u : Space d → 𝕜) ⊤ volume * ‖v‖ₑ +
          eLpNorm (sobolevUnderlying v : Space d → 𝕜) ⊤ volume * ‖u‖ₑ)

def integerComposition : Prop :=
  ∀ (d k l m : ℕ), 1 ≤ m → ∀ p : ℝ, 1 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ [Fact (1 ≤ ENNReal.ofReal p)]
      (R : ℝ), 0 ≤ R → ∀ (F : Space k → Space l),
      ContDiff ℝ m F → F 0 = 0 →
      ∀ (u : VectorSobolevValue k (⊤ : Opens (Space d)) m (ENNReal.ofReal p)),
        vectorEssSupValue ⊤ (vectorUnderlyingValue u) ≤ ENNReal.ofReal R →
        ∃ v : VectorSobolevValue l (⊤ : Opens (Space d)) m (ENNReal.ofReal p),
          F ∘ vectorUnderlyingValue u =ᵐ[volume] vectorUnderlyingValue v ∧
          vectorSobolevNormValue v ≤ C *
            (∑ i ∈ Finset.range m, R ^ i * (derivativeBallSupValue F (i+1) R).toReal) *
            vectorSobolevNormValue u

end JointAnalysis.AN11.Expected

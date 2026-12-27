import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_10

open MeasureTheory P102.U4 TopologicalSpace
open scoped ENNReal NNReal ContDiff
namespace JointAnalysis.AN11.Expected

def smoothIntegerProduct : Prop :=
  ∀ (d m : ℕ), 1 ≤ m → ∀ (p : ℝ), 1 < p →
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {𝕜 : Type} [RCLike 𝕜] [Fact (1 ≤ ENNReal.ofReal p)]
      (u v : P102.U4.Sobolev 𝕜 (⊤ : Opens (Space d)) m (ENNReal.ofReal p))
      (f g : Space d → 𝕜), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (sobolevUnderlying u : Space d → 𝕜) =ᵐ[volume] f →
      (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] g →
      MemLp f ⊤ volume → MemLp g ⊤ volume →
      ∃ w : P102.U4.Sobolev 𝕜 (⊤ : Opens (Space d)) m (ENNReal.ofReal p),
        (sobolevUnderlying w : Space d → 𝕜) =ᵐ[volume] f * g ∧
        ‖w‖ₑ ≤ C * (eLpNorm f ⊤ volume * ‖v‖ₑ + eLpNorm g ⊤ volume * ‖u‖ₑ)

end JointAnalysis.AN11.Expected

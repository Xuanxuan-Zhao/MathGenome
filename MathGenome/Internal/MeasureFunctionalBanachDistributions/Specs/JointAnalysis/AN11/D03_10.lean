import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.DerivativePointwise

open MeasureTheory P102.U4 TopologicalSpace
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

def intermediateInterpolation : Prop :=
  ∀ (d m j : ℕ), 1 ≤ j → j < m → ∀ (p : ℝ), 1 < p →
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {𝕜 : Type} [RCLike 𝕜] [Fact (1 ≤ ENNReal.ofReal p)]
      (u : Sobolev 𝕜 (⊤ : Opens (Space d)) m (ENNReal.ofReal p)),
      MemLp (sobolevUnderlying u : Space d → 𝕜) ⊤ volume →
      ∀ β : SobolevIndex d m, β.val.card = j →
        eLpNorm (sobolevDerivative u β : Space d → 𝕜) (ENNReal.ofReal (m * p / j)) volume ≤
          (C : ℝ≥0∞) * eLpNorm (sobolevUnderlying u : Space d → 𝕜) ⊤ volume ^ (1 - (j : ℝ) / m) *
          eLpNorm (fun x => ∑ α : SobolevIndex d m with α.val.card = m,
            ‖sobolevDerivative u α x‖) (ENNReal.ofReal p) volume ^ ((j : ℝ) / m)

end JointAnalysis.AN11.Expected

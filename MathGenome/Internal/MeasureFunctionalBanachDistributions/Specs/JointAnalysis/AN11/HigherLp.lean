import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SobolevFirstWhole

open MeasureTheory TopologicalSpace P102.U4
open scoped ENNReal NNReal
namespace JointAnalysis.AN11.Expected

/-- AN11-C04-08, the two finite Lebesgue ranges on the whole space.
The target is the same a.e. class, with its full derivative sum norm. -/
def HigherLp : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (d m k : ℕ), k < m →
  ∀ (p q : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))],
    p ≤ q →
    (((m - k : ℕ) : ℝ) * p < d ∧
      (q : ℝ) ≤ d * (p : ℝ) / (d - ((m - k : ℕ) : ℝ) * p) ∨
     ((m - k : ℕ) : ℝ) * p = d ∧ 1 < p) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 (⊤ : Opens (Space d)) m p,
      ∃ v : Sobolev 𝕜 (⊤ : Opens (Space d)) k q,
        (sobolevUnderlying v : Space d → 𝕜) =ᵐ[volume] sobolevUnderlying u ∧
        ‖v‖ ≤ C * ‖u‖

end JointAnalysis.AN11.Expected

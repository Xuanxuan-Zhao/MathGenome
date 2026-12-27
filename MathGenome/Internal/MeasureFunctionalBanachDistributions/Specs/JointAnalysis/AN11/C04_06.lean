import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoxPoincare
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 SlabPoincareData
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

def SlabPoincare : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (e : Space d) (a b : ℝ), ‖e‖ = 1 → InSlab Ω e a b →
    ∀ u : SobolevZero 𝕜 Ω 1 p,
      ‖sobolevUnderlying u.val‖ ≤ (b - a) * ‖sobolevDirectionalDerivative u.val e‖

def MeanPoincare : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space (n+1))),
    HasFiniteChartCover (Ω : Set (Space (n+1))) →
    IsPreconnected (Ω : Set (Space (n+1))) →
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Sobolev 𝕜 Ω 1 p,
      (eLpNorm (fun x => sobolevUnderlying u x - ⨍ y in Ω, sobolevUnderlying u y)
        p (volume.restrict (Ω : Set (Space (n+1))))).toReal ≤ C * ‖sobolevGradient u‖

/-- The final conjunct gives the dimension-only diameter factor for all bounded
convex open sets, including rectangular boxes in arbitrary orientations. -/
def PoincareInequalities : Prop := SlabPoincare ∧ MeanPoincare ∧ BoxPoincare

end JointAnalysis.AN11.Expected

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_01

open TopologicalSpace MeasureTheory P102.U4 P102.Fractional
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

def criticalMoments : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
    ∀ (m : ℕ), 1 ≤ m → m < n+1 →
    ∀ (p : ℝ), p = ((n+1 : ℕ) : ℝ) / m → ∀ [Fact (1 ≤ ENNReal.ofReal p)],
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, p ≤ q →
      ∀ u : Sobolev 𝕜 Ω m (ENNReal.ofReal p),
        eLpNorm (sobolevUnderlying u) (ENNReal.ofReal q) (volume.restrict Ω) ≤
          ENNReal.ofReal (C * q ^ (1 - 1 / p) * ‖u‖)

end JointAnalysis.AN11.Expected

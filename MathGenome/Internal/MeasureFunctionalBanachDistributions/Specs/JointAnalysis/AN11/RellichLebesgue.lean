import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_08

open MeasureTheory TopologicalSpace P102.U4 P102.Fractional
open scoped NNReal ENNReal
namespace JointAnalysis.AN11.Expected

def RellichLebesgue : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (Ω : Opens (Space (n+1))),
    IsBoundedLipschitzOpen (n := n) Ω →
  ∀ (m k : ℕ), k < m →
  ∀ (p q : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))],
    1 / (p : ℝ) - ((m-k : ℕ) : ℝ) / ↑(n+1 : ℕ) < 1 / (q : ℝ) →
    ∃ J : Sobolev 𝕜 Ω m p →L[𝕜] Sobolev 𝕜 Ω k q, Function.Injective J ∧
      (∀ u, (sobolevUnderlying (J u) : Space (n+1) → 𝕜) =ᵐ[volume.restrict Ω]
        sobolevUnderlying u) ∧
      ∀ A, Bornology.IsBounded A → IsCompact (closure (J '' A))

end JointAnalysis.AN11.Expected

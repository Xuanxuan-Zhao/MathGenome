import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains

open TopologicalSpace P102.U4
open scoped ENNReal

namespace JointAnalysis.AN11.Expected

/-- AN11-C05-07, the characterization by the zeroth coordinate alone. -/
def ZeroExtensionCriterion : Prop :=
  ∀ {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (Ω : Opens (Space (n+1))),
    (P102.Fractional.IsBoundedLipschitzOpen (n := n) (Ω : Set (Space (n+1))) ∨ Ω = P102.Trace.halfSpace n) →
    ∀ (m : ℕ), 1 ≤ m → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∀ u : Sobolev 𝕜 Ω m p, u ∈ sobolevZeroSubmodule 𝕜 Ω m p ↔
      ∃ w : Sobolev 𝕜 (⊤ : Opens (Space (n+1))) m p,
        sobolevUnderlying w = lpZeroExtension Ω p (sobolevUnderlying u)

end JointAnalysis.AN11.Expected

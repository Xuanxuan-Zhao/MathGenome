import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorEstimates
import Mathlib.Analysis.Normed.Lp.lpSpace

open scoped TensorProduct lp
noncomputable section
namespace JointAnalysis.AN07.L1TensorsSpec
open D03_01Spec

/-- The identities hold even without local convexity or continuity of p. -/
def formulas : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (p : Seminorm 𝕜 E) {n : ℕ} (x : Fin n → E) (k : Fin n ↪ ℕ),
    let q := normSeminorm 𝕜 ℓ¹(ℕ, 𝕜)
    let u := ∑ j, x j ⊗ₜ[𝕜] (lp.single 1 (k j) (1 : 𝕜) : ℓ¹(ℕ, 𝕜))
    projectiveValue p q u = ∑ j, p (x j) ∧
    injectiveValue p q u = sSup {r : ℝ | ∃ φ ∈ dualDisk p, (∑ j, ‖φ (x j)‖) = r}

end JointAnalysis.AN07.L1TensorsSpec

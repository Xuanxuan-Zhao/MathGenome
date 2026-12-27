import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SmoothComparison

namespace JointAnalysis.AN07.Expected
open TopologicalSpace P102.U4

/-- Restriction identifies the smooth dual linearly with exactly the distributions
of compact relative support. The inverse admits every support cutoff. -/
def compactDual : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)),
    ∃ K : Submodule 𝕜 (DistributionSpace 𝕜 Ω),
      (∀ u, u ∈ K ↔ IsCompact (relativeSupport u)) ∧
      ∃ R : (SmoothFunctions 𝕜 Ω →L[𝕜] 𝕜) ≃ₗ[𝕜] K,
        (∀ L φ, (R L).val φ = L (testToSmooth 𝕜 φ)) ∧
        ∀ u : K, (∃ χ, IsSupportCutoff u.val χ) ∧
          ∀ χ, IsSupportCutoff u.val χ →
            ∀ f, R.symm u f = u.val (smoothCutoffProduct χ f)

end JointAnalysis.AN07.Expected

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_02

namespace JointAnalysis.AN11.Expected
open TopologicalSpace P102.U4

/-- AN11-C01-02, with the complex bilinear pairing and relative support. -/
def localOrderAndCompactDuals : Prop :=
  ∀ (d : ℕ) (U : Opens (Space d)),
    (∀ u : TestSpace ℂ U →ₗ[ℂ] ℂ,
      Continuous u ↔
        ∀ (K : Compacts (Space d)) (hK : (K : Set (Space d)) ⊆ U),
          ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : FixedSupport d ℂ K,
            ‖u (stageInclusion ℂ hK φ)‖ ≤ C * coordinateSupSeminorm ℂ K m φ) ∧
    ∃ D : Submodule ℂ (DistributionSpace ℂ U),
      (∀ u, u ∈ D ↔ IsCompact (relativeSupport u)) ∧
      ∃ R : (SmoothFunctions ℂ U →L[ℂ] ℂ) ≃ₗ[ℂ] D,
        (∀ L φ, (R L).val φ = L (testToSmooth ℂ φ)) ∧
        (∀ L, R.symm (R L) = L) ∧
        ∀ u : D, R (R.symm u) = u ∧
          (∃ χ, IsSupportCutoff u.val χ) ∧
          ∀ χ, IsSupportCutoff u.val χ →
            ∀ f, R.symm u f = u.val (smoothCutoffProduct χ f)

end JointAnalysis.AN11.Expected

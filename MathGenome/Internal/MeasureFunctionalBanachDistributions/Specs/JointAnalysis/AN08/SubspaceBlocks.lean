import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PROJECTIONS

namespace JointAnalysis.AN08.Bases.Spec

/-- Subspace construction in AN08-C03-GLIDING. In zero-based indexing
the j-th block uses the half-open interval [m j, m (j+1)). -/
def subspaceBlocksType : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] {e : ℕ → E},
    ExpandedFA.P1.C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e →
    ∀ Y : Submodule 𝕜 E, IsClosed (Y : Set E) → ¬ FiniteDimensional 𝕜 Y →
    ∀ η : ℕ → ℝ, (∀ j, 0 < η j) →
    ∃ (m : ℕ → ℕ) (z u : ℕ → E), m 0 = 0 ∧ StrictMono m ∧
      ∀ j, z j ∈ Y ∧ ‖z j‖ = 1 ∧ ‖u j‖ = 1 ∧ ‖u j - z j‖ < η j ∧
        ∃ a : ℕ → 𝕜, u j = ∑ i ∈ Finset.Ico (m j) (m (j+1)), a i • e i

end JointAnalysis.AN08.Bases.Spec

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_01

namespace JointAnalysis.AN07.DiagonalLCS.Spec
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1 ExpandedFA.P1.C01Norm

/-- Use the quotient norm realizations of the link construction. -/
def Diagonal : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    (h : LCS 𝕜 E),
    letI := h.1.1
    ∃ H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p,
      letI ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
        fun p => normedGroup (H p).choose (H p).choose_spec.choose
      letI ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
        fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
      let d := LinearMap.pi (fun p : {p : Seminorm 𝕜 E // Continuous p} =>
        (Completion.toComplₗᵢ : V p.val →ₗᵢ[𝕜] Completion (V p.val)).toLinearMap.comp (proj p.val))
      Topology.IsEmbedding d ∧ (TranslationComplete E → IsClosed (Set.range d))

end JointAnalysis.AN07.DiagonalLCS.Spec

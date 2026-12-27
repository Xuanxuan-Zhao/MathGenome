import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DualDisk

namespace JointAnalysis.AN07.DualCompletion.Spec
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1.C01Norm

/-- AN07-D03-04, the scalar tests for the injective identity. -/
def Correspondence : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E],
  ∃ H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p,
    letI _ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
      fun p => normedGroup (H p).choose (H p).choose_spec.choose
    letI _ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
      fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
    ∀ [TopologicalSpace E] [IsTopologicalAddGroup E] (p : Seminorm 𝕜 E), Continuous p →
    let j := (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
    (∀ f ∈ dualDisk p, ∃! T : Completion (V p) →L[𝕜] 𝕜,
      ‖T‖ ≤ 1 ∧ ∀ x, T (j x) = f x) ∧
    (∀ T : Completion (V p) →L[𝕜] 𝕜, ‖T‖ ≤ 1 →
      ∃ f ∈ dualDisk p, ∀ x, T (j x) = f x)

end JointAnalysis.AN07.DualCompletion.Spec

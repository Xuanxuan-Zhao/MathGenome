import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DualCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_01
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct
namespace JointAnalysis.AN07.D03_04Spec
open NullQuotient UniformSpace ExpandedFA.P1.C01Norm D03_01Spec

/-- Both tensor formulas on the same pair of completed normed quotients. -/
def Reduction : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F), Continuous p → Continuous q →
    ∃ (H : NullQuotient.Spec.Realization p) (K : NullQuotient.Spec.Realization q),
      letI := normedGroup H.choose H.choose_spec.choose
      letI := normedGroup K.choose K.choose_spec.choose
      letI : NormedSpace 𝕜 (V p) :=
        { norm_smul_le := fun a z => (map_smul_eq_mul H.choose a z).le }
      letI : NormedSpace 𝕜 (V q) :=
        { norm_smul_le := fun a z => (map_smul_eq_mul K.choose a z).le }
      let jp := (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
      let jq := (Completion.toComplₗᵢ : V q →ₗᵢ[𝕜] Completion (V q)).toLinearMap.comp (proj q)
      ∀ u : E ⊗[𝕜] F,
        let v := TensorProduct.map jp jq u
        let P := normSeminorm 𝕜 (Completion (V p))
        let Q := normSeminorm 𝕜 (Completion (V q))
        projectiveValue p q u = projectiveValue P Q v ∧
        injectiveValue p q u = injectiveValue P Q v

end JointAnalysis.AN07.D03_04Spec

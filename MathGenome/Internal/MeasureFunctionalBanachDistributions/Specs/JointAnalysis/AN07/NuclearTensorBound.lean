import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_01

open scoped TensorProduct
namespace JointAnalysis.AN07.NuclearTensorBoundSpec
open NullQuotient UniformSpace ExpandedFA.P1.C01Norm D03_01Spec

def Bound : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p),
    letI ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
      fun p => normedGroup (H p).choose (H p).choose_spec.choose
    letI ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
      fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
    let j := fun p : Seminorm 𝕜 E =>
      (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
    ∀ (p q : Seminorm 𝕜 E) (s : Seminorm 𝕜 F), Continuous p → Continuous q →
      Continuous s → p ≤ q → ∀ T : Completion (V q) →L[𝕜] Completion (V p),
      (∀ x, T (j q x) = j p x) →
      ∀ (φ : ℕ → Completion (V q) →L[𝕜] 𝕜) (a : ℕ → Completion (V p)),
      Specs.JointAnalysis.AN07.IsNuclearRepresentation T φ a →
      ∀ u : E ⊗[𝕜] F, projectiveValue p s u ≤
        Specs.JointAnalysis.AN07.nuclearCost φ a * injectiveValue q s u

end JointAnalysis.AN07.NuclearTensorBoundSpec

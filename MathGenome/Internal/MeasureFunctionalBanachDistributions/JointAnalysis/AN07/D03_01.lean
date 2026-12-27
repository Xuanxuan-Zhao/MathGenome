import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_01

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.D03_01

theorem linearization : D03_01Spec.Linearization := by
  intro 𝕜 E F G _ _ _ _ _ _ _ B
  exact ⟨TensorProduct.lift B, fun _ _ => rfl,
    fun _ h => TensorProduct.lift.unique h⟩

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F]

/-- Infimum of costs of all finite decompositions, including the empty sum. -/
abbrev projective (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F) : ℝ :=
  D03_01Spec.projectiveValue p q u

variable [TopologicalSpace E] [TopologicalSpace F]

abbrev productEval (φ : E →L[𝕜] 𝕜) (ψ : F →L[𝕜] 𝕜) : E ⊗[𝕜] F →ₗ[𝕜] 𝕜 :=
  D03_01Spec.productEvalValue φ ψ

@[simp] theorem productEval_tmul (φ : E →L[𝕜] 𝕜) (ψ : F →L[𝕜] 𝕜) (x : E) (y : F) :
    productEval φ ψ (x ⊗ₜ[𝕜] y) = φ x * ψ y := rfl

/-- Supremum of absolute evaluations by the two continuous dual disks. -/
abbrev injective (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F) : ℝ :=
  D03_01Spec.injectiveValue p q u

abbrev projectiveOpen (U : Set (E ⊗[𝕜] F)) : Prop :=
  D03_01Spec.projectiveOpenValue U

abbrev injectiveOpen (U : Set (E ⊗[𝕜] F)) : Prop :=
  D03_01Spec.injectiveOpenValue U

end JointAnalysis.AN07.D03_01

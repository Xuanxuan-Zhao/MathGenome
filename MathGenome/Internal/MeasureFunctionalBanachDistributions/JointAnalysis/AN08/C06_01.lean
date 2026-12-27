import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_02

noncomputable section
open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.C06_01
open AN07 AN07.TensorTopologySpec AN07.D03_01Spec

section
variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

abbrev piNorm (t : X ⊗[𝕜] Y) : ℝ :=
  projectiveValue (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y) t

abbrev epsNorm (t : X ⊗[𝕜] Y) : ℝ :=
  injectiveValue (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y) t

theorem mem_normDisk (f : X →L[𝕜] 𝕜) :
    f ∈ dualDisk (normSeminorm 𝕜 X) ↔ ‖f‖ ≤ 1 := by
  change (∀ x, ‖f x‖ ≤ ‖x‖) ↔ _
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [one_mul]

theorem evaluation : C06_01Spec.evaluation := by
  intro K E F _ _ _ _ _ t n x y h
  have he (f : E →L[K] K) (g : F →L[K] K) :
      productEvalValue f g t = ∑ i, f (x i) * g (y i) := by
    rw [← h, map_sum]
    rfl
  refine ⟨he, ?_⟩
  change injectiveValue (normSeminorm K E) (normSeminorm K F) t = _
  unfold injectiveValue
  simp only [mem_normDisk, he]
end

section
variable (b : Bool) (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

abbrev Completed [UniformSpace (Space b 𝕜 X Y)] := Completion (Space b 𝕜 X Y)

abbrev Projective := Completed true 𝕜 X Y
abbrev Injective := Completed false 𝕜 X Y

def inclusion : Space b 𝕜 X Y →ₗᵢ[𝕜] Completed b 𝕜 X Y :=
  Completion.toComplₗᵢ

theorem dense_inclusion : DenseRange (inclusion b 𝕜 X Y) :=
  Completion.denseRange_coe

theorem norm_inclusion (t : X ⊗[𝕜] Y) :
    ‖inclusion b 𝕜 X Y t‖ = if b then piNorm t else epsNorm t := by
  refine ((inclusion b 𝕜 X Y).norm_map t).trans ?_
  cases b <;> rfl
end

theorem canonical : C06_01Spec.canonical := by
  intro b 𝕜 X Y _ _ _ _ _
  exact ⟨D03_02.tensorCore b 𝕜 X Y, D03_02.tensorTopology_eq b 𝕜 X Y,
    dense_inclusion b 𝕜 X Y, norm_inclusion b 𝕜 X Y⟩

end JointAnalysis.AN08.C06_01

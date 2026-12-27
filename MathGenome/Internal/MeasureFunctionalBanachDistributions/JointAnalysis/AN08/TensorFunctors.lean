import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TensorFunctors
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorMaps
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_02

noncomputable section
open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.TensorFunctors
open AN07 AN07.TensorTopologySpec C06_01

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem extendBounded {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →ₗ[𝕜] F) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ x, ‖L x‖ ≤ C * ‖x‖) :
    ∃ T : Completion E →L[𝕜] Completion F, ‖T‖ ≤ C ∧
      ∀ x : E, T (x : Completion E) = (L x : Completion F) := by
  let i : E →ₗᵢ[𝕜] Completion E := Completion.toComplₗᵢ
  let j : F →ₗᵢ[𝕜] Completion F := Completion.toComplₗᵢ
  let S := j.toContinuousLinearMap.comp (L.mkContinuous C h)
  obtain ⟨T, he, hn, _⟩ := C01_02.extension 𝕜 E _ _ i Completion.denseRange_coe S
  refine ⟨T, hn.le.trans (S.opNorm_le_bound hc ?_), fun x => DFunLike.congr_fun he x⟩
  intro x
  exact (j.norm_map (L x)).le.trans (h x)

variable {X Y U V : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]

def algebraicMap (b : Bool) (A : X →L[𝕜] U) (B : Y →L[𝕜] V) :
    Space b 𝕜 X Y →ₗ[𝕜] Space b 𝕜 U V :=
  TensorProduct.map A.toLinearMap B.toLinearMap

theorem algebraic_bound (b : Bool) (A : X →L[𝕜] U) (B : Y →L[𝕜] V)
    (x : Space b 𝕜 X Y) : ‖algebraicMap b A B x‖ ≤ ‖A‖ * ‖B‖ * ‖x‖ := by
  by_cases ha : A = 0
  · subst A
    have hz : algebraicMap b (0 : X →L[𝕜] U) B = 0 :=
      TensorProduct.map_zero_left B.toLinearMap
    simp [hz]
  by_cases hb : B = 0
  · subst B
    have hz : algebraicMap b A (0 : Y →L[𝕜] V) = 0 :=
      TensorProduct.map_zero_right A.toLinearMap
    simp [hz]
  exact (TensorMaps.map_le b A B (normSeminorm 𝕜 U) (normSeminorm 𝕜 V) x).trans
    (TensorTopology.tensor_bound b _ _ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      A.le_opNorm B.le_opNorm x)

variable (b : Bool) (A : X →L[𝕜] U) (B : Y →L[𝕜] V)

def map : Completed b 𝕜 X Y →L[𝕜] Completed b 𝕜 U V :=
  (extendBounded (algebraicMap b A B) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    (algebraic_bound b A B)).choose

theorem norm_map_le : ‖map b A B‖ ≤ ‖A‖ * ‖B‖ :=
  (extendBounded (algebraicMap b A B) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    (algebraic_bound b A B)).choose_spec.1

theorem map_inclusion (x : X ⊗[𝕜] Y) :
    map b A B (inclusion b 𝕜 X Y x) =
      inclusion b 𝕜 U V (TensorProduct.map A.toLinearMap B.toLinearMap x) :=
  (extendBounded (algebraicMap b A B) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    (algebraic_bound b A B)).choose_spec.2 x

section
variable (𝕜 X Y)

private theorem existsComparison :
    ∃ P : Projective 𝕜 X Y →L[𝕜] Injective 𝕜 X Y, ‖P‖ ≤ 1 ∧
      ∀ x : X ⊗[𝕜] Y, P (inclusion true 𝕜 X Y x) = inclusion false 𝕜 X Y x := by
  let L : Space true 𝕜 X Y →ₗ[𝕜] Space false 𝕜 X Y :=
    LinearMap.id (R := 𝕜) (M := X ⊗[𝕜] Y)
  apply extendBounded L zero_le_one
  intro x
  rw [one_mul]
  exact TensorEstimates.injective_le_projective (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y) x

def comparison : Projective 𝕜 X Y →L[𝕜] Injective 𝕜 X Y :=
  (existsComparison 𝕜 X Y).choose

theorem norm_comparison_le : ‖comparison 𝕜 X Y‖ ≤ 1 :=
  (existsComparison 𝕜 X Y).choose_spec.1

theorem comparison_inclusion (x : X ⊗[𝕜] Y) :
    comparison 𝕜 X Y (inclusion true 𝕜 X Y x) = inclusion false 𝕜 X Y x :=
  (existsComparison 𝕜 X Y).choose_spec.2 x
end

theorem naturality :
    (comparison 𝕜 U V).comp (map true A B) = (map false A B).comp (comparison 𝕜 X Y) := by
  apply DFunLike.coe_injective
  apply (dense_inclusion true 𝕜 X Y).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  funext x
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [map_inclusion true A B x, comparison_inclusion 𝕜 X Y x, map_inclusion false A B x,
    comparison_inclusion 𝕜 U V (TensorProduct.map A.toLinearMap B.toLinearMap x)]

theorem extensions : TensorFunctorsSpec.extensions := by
  intro K E F G H _ _ _ _ _ _ _ _ _
  exact ⟨fun i => D03_02.tensorCore i K E F, fun i => D03_02.tensorCore i K G H,
    fun i => D03_02.tensorTopology_eq i K E F, fun i => D03_02.tensorTopology_eq i K G H,
    comparison K E F, comparison K G H, norm_comparison_le K E F, norm_comparison_le K G H,
    comparison_inclusion K E F, comparison_inclusion K G H,
    fun S T => ⟨fun i => map i S T, fun i => norm_map_le i S T,
      fun i => map_inclusion i S T, naturality S T⟩⟩

end JointAnalysis.AN08.TensorFunctors

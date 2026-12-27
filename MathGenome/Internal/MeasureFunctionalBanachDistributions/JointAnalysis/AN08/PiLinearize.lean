import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PiLinearize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_02

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN08.PiLinearize
open AN07 AN07.TensorTopologySpec C06_01

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z]

theorem lift_bound (b : X →L[𝕜] Y →L[𝕜] Z) (t : X ⊗[𝕜] Y) :
    ‖TensorProduct.lift b.toLinearMap₁₂ t‖ ≤ ‖b‖ * piNorm t := by
  let p := normSeminorm 𝕜 X
  let q := normSeminorm 𝕜 Y
  have hn := (TensorEstimates.costBounds p q t).1
  have bound (r : ℝ) (hr : r ∈ TensorEstimatesSpec.costs p q t) :
      ‖TensorProduct.lift b.toLinearMap₁₂ t‖ ≤ ‖b‖ * r := by
    obtain ⟨n, x, y, ht, rfl⟩ := hr
    rw [← ht, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_assoc]
    exact b.le_opNorm₂ (x i) (y i)
  rcases (norm_nonneg b).eq_or_lt with h | h
  · obtain ⟨r,hr⟩ := hn
    simpa only [← h, zero_mul] using bound r hr
  · exact (div_le_iff₀' h).mp (le_csInf hn fun r hr => (div_le_iff₀' h).mpr (bound r hr))

def embed : X ⊗[𝕜] Y →ₗ[𝕜] Projective 𝕜 X Y :=
  (inclusion true 𝕜 X Y).toLinearMap

theorem embed_bound (x : X) (y : Y) :
    ‖embed (x ⊗ₜ[𝕜] y)‖ ≤ ‖x‖ * ‖y‖ :=
  ((inclusion true 𝕜 X Y).norm_map (x ⊗ₜ[𝕜] y)).le.trans
    (TensorEstimates.projective_le_cost (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)
      (TensorEstimates.single_cost _ _ x y))

theorem ext_tmul {S T : Projective 𝕜 X Y →L[𝕜] Z}
    (h : ∀ x y, S (embed (x ⊗ₜ[𝕜] y)) = T (embed (x ⊗ₜ[𝕜] y))) : S = T := by
  have he : S.toLinearMap.comp embed = T.toLinearMap.comp embed := TensorProduct.ext' h
  have eq := (dense_inclusion true 𝕜 X Y).equalizer S.continuous T.continuous
    (funext fun t => DFunLike.congr_fun he t)
  exact DFunLike.coe_injective eq

theorem restrict_bound (S : Projective 𝕜 X Y →L[𝕜] Z) (x : X) (y : Y) :
    ‖S (embed (x ⊗ₜ[𝕜] y))‖ ≤ ‖S‖ * ‖x‖ * ‖y‖ := by
  rw [mul_assoc]
  exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (embed_bound x y) (norm_nonneg _))

def restrict (S : Projective 𝕜 X Y →L[𝕜] Z) : X →L[𝕜] Y →L[𝕜] Z :=
  ((TensorProduct.mk 𝕜 X Y).compr₂ (S.toLinearMap.comp embed)).mkContinuous₂ ‖S‖
    (restrict_bound S)

variable [CompleteSpace Z]

theorem exists_extension (b : X →L[𝕜] Y →L[𝕜] Z) :
    ∃ S : Projective 𝕜 X Y →L[𝕜] Z,
      (∀ x y, S (embed (x ⊗ₜ[𝕜] y)) = b x y) ∧ ‖S‖ = ‖b‖ := by
  let L : Space true 𝕜 X Y →ₗ[𝕜] Z := TensorProduct.lift b.toLinearMap₁₂
  have hl : ∀ t, ‖L t‖ ≤ ‖b‖ * ‖t‖ := fun t => lift_bound b t
  obtain ⟨S, he, hn, _⟩ := C01_02.extension 𝕜 _ _ Z (inclusion true 𝕜 X Y)
    (dense_inclusion true 𝕜 X Y) (L.mkContinuous ‖b‖ hl)
  have hs : ∀ x y, S (embed (x ⊗ₜ[𝕜] y)) = b x y :=
    fun x y => DFunLike.congr_fun he (x ⊗ₜ[𝕜] y)
  refine ⟨S, hs, le_antisymm (hn.le.trans (L.mkContinuous_norm_le (norm_nonneg b) hl))
    (b.opNorm_le_bound₂ (norm_nonneg S) ?_)⟩
  intro x y
  rw [← hs]
  exact restrict_bound S x y

def extend (b : X →L[𝕜] Y →L[𝕜] Z) := (exists_extension b).choose

@[simp] theorem extend_tmul (b : X →L[𝕜] Y →L[𝕜] Z) (x : X) (y : Y) :
    extend b (embed (x ⊗ₜ[𝕜] y)) = b x y :=
  (exists_extension b).choose_spec.1 x y

def equiv (𝕜 X Y Z : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [CompleteSpace Z] :
    (X →L[𝕜] Y →L[𝕜] Z) ≃ₗᵢ[𝕜] (Projective 𝕜 X Y →L[𝕜] Z) where
  toFun := extend
  invFun := restrict
  left_inv b := by
    apply ContinuousLinearMap.ext
    intro x
    exact ContinuousLinearMap.ext (extend_tmul b x)
  right_inv S := ext_tmul (extend_tmul (restrict S))
  map_add' b c := by
    apply ext_tmul
    intro x y
    simp only [extend_tmul, add_apply]
  map_smul' a b := by
    apply ext_tmul
    intro x y
    simp only [extend_tmul, smul_apply, RingHom.id_apply]
  norm_map' b := (exists_extension b).choose_spec.2

@[simp] theorem equiv_tmul (b : X →L[𝕜] Y →L[𝕜] Z) (x : X) (y : Y) :
    equiv 𝕜 X Y Z b (inclusion true 𝕜 X Y (x ⊗ₜ[𝕜] y)) = b x y :=
  extend_tmul b x y

theorem linearization : PiLinearizeSpec.linearization := by
  intro K E F G _ _ _ _ _ _ _ _
  exact ⟨D03_02.tensorCore true K E F, D03_02.tensorTopology_eq true K E F,
    equiv K E F G, fun b x y => equiv_tmul b x y⟩

end JointAnalysis.AN08.PiLinearize

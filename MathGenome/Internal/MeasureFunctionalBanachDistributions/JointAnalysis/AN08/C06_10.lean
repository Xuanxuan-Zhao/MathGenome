import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_09

open scoped TensorProduct
namespace JointAnalysis.AN08.C06_10
open C06_01 C06_03 FiniteRankTensor TensorTrace

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

private theorem pairing_sum {f : ℕ → X →L[𝕜] 𝕜} {x : ℕ → X}
    {u : Projective 𝕜 (X →L[𝕜] 𝕜) X}
    (hs : HasSum (fun i => inclusion true 𝕜 (X →L[𝕜] 𝕜) X (f i ⊗ₜ[𝕜] x i)) u)
    (y : X) (g : X →L[𝕜] 𝕜) :
    HasSum (fun i => f i y * g (x i)) (g ((projectiveJ 𝕜 X X u).val y)) := by
  have h := g.hasSum ((ContinuousLinearMap.apply 𝕜 X y).hasSum
    ((approximable 𝕜 X X).subtypeL.hasSum ((projectiveJ 𝕜 X X).hasSum hs)))
  apply h.congr_fun
  intro i
  change f i y * g (x i) =
    g ((projectiveJ 𝕜 X X (inclusion true 𝕜 (X →L[𝕜] 𝕜) X (f i ⊗ₜ[𝕜] x i))).val y)
  rw [projectiveJ_inclusion, J_tmul, map_smul, smul_eq_mul]

theorem descent : C06_10Spec.descent := by
  intro K E _ _ _ _ hap
  apply (C06_09.ap_iff_trace K E).mpr
  intro u hu
  let D := E →L[K] K
  obtain ⟨f, x, hs, hc, _, _⟩ := C06_04.exists_null_series K D E u
  let ev : E → D →L[K] K := fun y => ContinuousLinearMap.apply K K y
  have bound (y : E) : ‖ev y‖ ≤ ‖y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro g
    exact (g.le_opNorm y).trans_eq (mul_comm _ _)
  let t := fun i : ℕ => inclusion true K (D →L[K] K) D (ev (x i) ⊗ₜ[K] f i)
  have ht : Summable t := by
    apply Summable.of_norm_bounded hc
    intro i
    exact (PiLinearize.embed_bound (ev (x i)) (f i)).trans
      ((mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  let v := ∑' i, t i
  have hv : projectiveJ K D D v = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro g
    apply ContinuousLinearMap.ext
    intro y
    change ev y ((projectiveJ K D D v).val g) = 0
    have h := pairing_sum hs y g
    rw [hu] at h
    apply (pairing_sum (f := fun i => ev (x i)) (x := f) ht.hasSum g (ev y)).unique
    apply (show HasSum (fun i => f i y * g (x i)) 0 by simpa using h).congr_fun
    intro i
    exact mul_comm (g (x i)) (f i y)
  have hz := (C06_09.ap_iff_trace K D).mp hap v hv
  rw [← hz]
  apply ((trace K E).hasSum hs).unique
  apply ((trace K D).hasSum ht.hasSum).congr_fun
  intro i
  exact (trace_tmul K E (f i) (x i)).trans (trace_tmul K D (ev (x i)) (f i)).symm

end JointAnalysis.AN08.C06_10

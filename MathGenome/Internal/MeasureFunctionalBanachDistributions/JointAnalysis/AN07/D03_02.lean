import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorSeparation

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.D03_02
open TensorTopologySpec TensorTopology D03_01Spec

universe u v w

theorem estimates : D03_02Spec.estimates.{u,v,w} :=
  ⟨TensorEstimates.projectiveSeminorm, TensorEstimates.injectiveSeminorm,
   TensorEstimates.injective_le_projective, TensorEstimates.cross⟩

theorem positive_of_test (b : Bool) {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [AddCommGroup F] [Module 𝕜 E] [Module 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) {φ : E →L[𝕜] 𝕜} {ψ : F →L[𝕜] 𝕜}
    (hφ : φ ∈ dualDisk p) (hψ : ψ ∈ dualDisk q)
    {x : E ⊗[𝕜] F} (hx : productEvalValue φ ψ x ≠ 0) :
    0 < value b 𝕜 E F p q x := by
  have h : 0 < injectiveValue p q x :=
    (norm_pos_iff.mpr hx).trans_le (TensorEstimates.eval_le_injective p q hφ hψ x)
  cases b
  · exact h
  · exact h.trans_le (TensorEstimates.injective_le_projective p q x)

theorem hausdorff : D03_02Spec.hausdorff := by
  intro b 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF
  have h := withFamily b 𝕜 E F
  let := h.isTopologicalAddGroup
  suffices T1Space (Space b 𝕜 E F) by
    let := this
    infer_instance
  apply h.T1_of_separating
  intro x hx
  obtain ⟨φ,ψ,hn⟩ := TensorSeparation.separates 𝕜 E F hE hF x hx
  let p := (normSeminorm 𝕜 𝕜).comp φ.toLinearMap
  let q := (normSeminorm 𝕜 𝕜).comp ψ.toLinearMap
  refine ⟨(⟨p,φ.continuous.norm⟩,⟨q,ψ.continuous.norm⟩), ?_⟩
  rw [family_apply]
  exact (positive_of_test b p q (φ := φ) (ψ := ψ) (fun _ => le_rfl)
    (fun _ => le_rfl) hn).ne'

section
variable (b : Bool) (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

instance tensorNorm : Norm (Space b 𝕜 E F) :=
  ⟨value b 𝕜 E F (normSeminorm 𝕜 E) (normSeminorm 𝕜 F)⟩

theorem tensorCore : NormedSpace.Core 𝕜 (Space b 𝕜 E F) := by
  obtain ⟨S,hS,_⟩ := TensorTopology.normTopology b 𝕜 E F
  have he (x : Space b 𝕜 E F) : ‖x‖ = S x := (hS x).symm
  refine { norm_nonneg := fun x => by rw [he]; exact apply_nonneg _ _
           norm_smul := fun a x => by rw [he, he x, map_smul_eq_mul]
           norm_triangle := fun x y => by rw [he, he x, he y]; exact map_add_le_add S x y
           norm_eq_zero_iff := ?_ }
  intro x
  constructor
  · intro hz
    by_contra hx
    obtain ⟨φ,ψ,hφ,hψ,hn⟩ := TensorSeparation.normedSeparates 𝕜 E F x hx
    apply (positive_of_test b (normSeminorm 𝕜 E) (normSeminorm 𝕜 F)
      (φ := φ) (ψ := ψ) ?_ ?_ hn).ne' hz
    · intro z
      exact (φ.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
    · intro z
      exact (ψ.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hψ)
  · rintro rfl
    rw [he, map_zero]

theorem tensorTopology_eq :
    topology b 𝕜 E F =
      (PseudoEMetricSpace.ofSeminormedSpaceCore (tensorCore b 𝕜 E F).toCore).toUniformSpace.toTopologicalSpace := by
  obtain ⟨S,hS,h⟩ := TensorTopology.normTopology b 𝕜 E F
  suffices ∀ (N : Norm (Space b 𝕜 E F)) (c : @NormedSpace.Core 𝕜 (Space b 𝕜 E F) _ _ _ N),
      N = ⟨S⟩ → topology b 𝕜 E F =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace by
    apply this _ (tensorCore b 𝕜 E F)
    exact congrArg Norm.mk (funext hS).symm
  rintro _ c rfl
  rw [h.topologicalSpace_eq_iInf, ciInf_unique]

instance tensorNormedGroup : NormedAddCommGroup (Space b 𝕜 E F) :=
  NormedAddCommGroup.ofCoreReplaceTopology (tensorCore b 𝕜 E F) (tensorTopology_eq b 𝕜 E F)

instance tensorNormedSpace : NormedSpace 𝕜 (Space b 𝕜 E F) where
  norm_smul_le a x := ((tensorCore b 𝕜 E F).norm_smul a x).le

theorem norm_apply (x : Space b 𝕜 E F) :
    ‖x‖ = value b 𝕜 E F (normSeminorm 𝕜 E) (normSeminorm 𝕜 F) x := rfl
end

theorem norms : D03_02Spec.norms := by
  intro b 𝕜 E F _ _ _ _ _
  exact ⟨tensorCore b 𝕜 E F, tensorTopology_eq b 𝕜 E F⟩

end JointAnalysis.AN07.D03_02

import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Normed.Operator.NNNorm

noncomputable section
namespace FourVolumes.EQ01.C07_04
open Metric NormedSpace
universe u v
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

private lemma lower [Nontrivial E] (S : E ≃L[ℝ] F) (x : E) :
    ‖S.symm.toContinuousLinearMap‖⁻¹ * ‖x‖ ≤ ‖S x‖ := by
  apply (inv_mul_le_iff₀ S.norm_symm_pos).2
  simpa using S.symm.toContinuousLinearMap.le_opNorm (S x)

theorem sphereMinimum [Nontrivial E] (S : E ≃L[ℝ] F) :
    sInf ((fun x => ‖S x‖) '' sphere 0 1) = ‖S.symm.toContinuousLinearMap‖⁻¹ := by
  let D := (fun x => ‖S x‖) '' sphere 0 1
  have lb : ‖S.symm.toContinuousLinearMap‖⁻¹ ∈ lowerBounds D := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_sphere_zero_iff_norm.mp hx, mul_one] using lower S x
  have h := le_csInf ((sphere_nonempty.mpr zero_le_one).image (fun x => ‖S x‖)) lb
  have hp : 0 < sInf D := (inv_pos.mpr S.norm_symm_pos).trans_le h
  refine le_antisymm ((le_inv_comm₀ hp S.norm_symm_pos).2 ?_) h
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hp).le
  intro y
  obtain ⟨x,rfl⟩ := S.surjective y
  change ‖S.symm (S x)‖ ≤ _
  rw [S.symm_apply_apply]
  by_cases hx : x = 0
  · simp [hx]
  have hm : ‖S (‖x‖⁻¹ • x)‖ ∈ D :=
    ⟨_, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx), rfl⟩
  have hi := csInf_le ⟨_,lb⟩ hm
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    le_inv_mul_iff₀ (norm_pos_iff.mpr hx)] at hi
  rw [le_inv_mul_iff₀ hp, mul_comm]
  exact hi

private lemma infSup [Nontrivial E] [Nontrivial F] (S : E ≃L[ℝ] StrongDual ℝ F) :
    sInf ((fun x => sSup ((fun y => |S x y|) '' sphere 0 1)) '' sphere 0 1) =
      ‖S.symm.toContinuousLinearMap‖⁻¹ := by
  simp_rw [← Real.norm_eq_abs, ContinuousLinearMap.sSup_sphere_eq_norm]
  exact sphereMinimum S

private lemma precompNorm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S : G →L[ℝ] E) (R : StrongDual ℝ E →L[ℝ] F)
    (h : ∀ f, ‖R f‖ = ‖f.comp S‖) : ‖R‖ = ‖S‖ := by
  apply le_antisymm
  · apply R.opNorm_le_bound (norm_nonneg _)
    intro f
    rw [h, mul_comm]
    exact f.opNorm_comp_le S
  · apply S.opNorm_le_bound R.opNorm_nonneg
    intro x
    apply norm_le_dual_bound ℝ _ (mul_nonneg R.opNorm_nonneg (norm_nonneg x))
    intro f
    rw [mul_right_comm]
    exact ((f.comp S).le_opNorm x).trans (mul_le_mul_of_nonneg_right
      ((h f).symm.le.trans (R.le_opNorm f)) (norm_nonneg _))

private lemma transposeEquiv (hr : Function.Surjective (inclusionInDoubleDual ℝ F))
    (A : E ≃L[ℝ] StrongDual ℝ F) :
    ∃ B : F ≃L[ℝ] StrongDual ℝ E, (∀ y x, B y x = A x y) ∧
      ‖B.symm.toContinuousLinearMap‖ = ‖A.symm.toContinuousLinearMap‖ := by
  let J := LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi (E := F) ℝ) hr
  let C : StrongDual ℝ F →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ := (inclusionInDoubleDual ℝ E).comp A.symm.toContinuousLinearMap
  let D := J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp C.flip
  let L := A.toContinuousLinearMap.flip
  have hl : Function.LeftInverse D L := by
    intro y
    apply J.injective
    change J (J.symm (C.flip (L y))) = J y
    rw [J.apply_symm_apply]
    ext f
    change A (A.symm f) y = f y
    rw [A.apply_symm_apply]
  have hr' : Function.RightInverse D L := by
    intro f
    ext x
    change J (J.symm (C.flip f)) (A x) = f x
    rw [J.apply_symm_apply]
    change f (A.symm (A x)) = f x
    rw [A.symm_apply_apply]
  refine ⟨ContinuousLinearEquiv.equivOfInverse L D hl hr', fun _ _ => rfl, ?_⟩
  change ‖D‖ = _
  exact precompNorm A.symm.toContinuousLinearMap D (fun f => J.symm.norm_map (C.flip f))

private lemma obstruction (T : Submodule ℝ F) (hc : IsClosed (T : Set F)) (ht : T ≠ ⊤) :
    ∃ f : StrongDual ℝ F, f ≠ 0 ∧ ∀ y ∈ T, f y = 0 := by
  obtain ⟨z, _, hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
  have hn : T.mkQL z ≠ 0 := mt (Submodule.Quotient.mk_eq_zero T).mp hz
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hn)
  refine ⟨g.comp T.mkQL, ?_, fun y hy => ?_⟩
  · intro he
    exact norm_ne_zero_iff.mpr hn (hg.symm.trans (DFunLike.congr_fun he z))
  · have hy' : T.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hy
    rw [ContinuousLinearMap.comp_apply, hy', map_zero]

theorem optimalBounds : Spec.optimalBounds.{u,v} := by
  intro V W _ _ _ _ _ _ _ _ hr A
  obtain ⟨B, hB, hnorm⟩ := transposeEquiv hr A
  refine ⟨inv_pos.mpr A.norm_symm_pos, infSup A, ?_, ?_, ?_⟩
  · have h := infSup B
    simp_rw [hB, hnorm] at h
    exact h
  · intro u x f hf
    rw [← hf, ← map_sub]
    exact ⟨lower A _, A.toContinuousLinearMap.le_opNorm _⟩
  · intro T hc ht u
    obtain ⟨g,hg,htg⟩ := obstruction T hc ht
    refine ⟨u - A.symm g, ?_⟩
    rw [← map_sub, sub_sub_cancel, A.apply_symm_apply]
    exact ⟨fun h => hg (by rw [← A.apply_symm_apply g, h, map_zero]), hg, htg⟩

end FourVolumes.EQ01.C07_04

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSphereInfinity
import Mathlib.Tactic.Module

namespace JointTopology.SphereInfinity
open Metric Submodule Module
open scoped Manifold ContDiff InnerProductSpace
noncomputable section
variable {m : ℕ}

private theorem reframe (c : OpenPartialHomeomorph (S m) (V m))
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 m) ∞ (S m))
    (ht : c.target = Set.univ) (A : V m ≃ₗᵢ[ℝ] V m) :
    ∃ d : OpenPartialHomeomorph (S m) (V m),
      d.source = c.source ∧ d.target = Set.univ ∧
      d ∈ IsManifold.maximalAtlas (𝓡 m) ∞ (S m) ∧
      ∀ w, d.symm w = c.symm (A ((2 : ℝ) • w)) := by
  let h : V m ≃ₜ V m :=
    { toFun := fun x => (2 : ℝ)⁻¹ • A.symm x
      invFun := fun x => A ((2 : ℝ) • x)
      left_inv := by intro x; simp [smul_smul]
      right_inv := by intro x; simp [smul_smul]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h₁ : ContDiff ℝ ∞ h := A.symm.contDiff.const_smul (2 : ℝ)⁻¹
  have h₂ : ContDiff ℝ ∞ h.symm := A.contDiff.comp (contDiff_id.const_smul (2 : ℝ))
  refine ⟨c.trans h.toOpenPartialHomeomorph, by simp, by simp [ht], ?_, fun _ => rfl⟩
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact h₁.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc).mono fun _ hx => hx.1)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      h₂.contMDiff.contMDiffOn (fun _ hx => hx.2)

private theorem normalize (p : S m) (U : V m ≃ₗᵢ[ℝ] (ℝ ∙ p.val)ᗮ) :
    ∃ c, Parametrizes p ((ℝ ∙ p.val)ᗮ.subtypeₗᵢ.comp U.toLinearIsometry) c := by
  let : Fact (finrank ℝ (V (m+1)) = m+1) := ⟨finrank_euclideanSpace_fin⟩
  let B := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m
    (ne_zero_of_mem_unit_sphere p)).repr
  have hc : stereographic' m p ∈ IsManifold.maximalAtlas (𝓡 m) ∞ (S m) :=
    IsManifold.subset_maximalAtlas ⟨p, rfl⟩
  obtain ⟨d, hs, ht, hd, he⟩ := reframe _ hc (stereographic'_target p) (U.trans B)
  refine ⟨d, hs.trans (stereographic'_source p), ht, hd, ?_⟩
  intro w
  change _ = (‖w‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • (U w : V (m+1)) + (‖w‖ ^ 2 - 1) • p.val)
  rw [he, stereographic'_symm_apply]
  dsimp only [B, LinearIsometryEquiv.trans_apply]
  simp only [LinearIsometryEquiv.symm_apply_apply, Submodule.norm_coe,
    LinearIsometryEquiv.norm_map, norm_smul, Real.norm_ofNat, map_smul, Submodule.coe_smul_of_tower]
  rw [show (2 * ‖w‖) ^ 2 + 4 = 4 * (‖w‖ ^ 2 + 1) by ring, mul_inv]
  module

private theorem inversion (p : S m) (L : V m →ₗᵢ[ℝ] V (m+1))
    {c d : OpenPartialHomeomorph (S m) (V m)}
    (hc : Parametrizes p L c) (hd : Parametrizes (-p) L d)
    (w : V m) (hw : w ≠ 0) :
    d (c.symm w) = (‖w‖ ^ 2)⁻¹ • w := by
  have he : c.symm w = d.symm ((‖w‖ ^ 2)⁻¹ • w) := by
    apply Subtype.ext
    rw [hc.2.2.2, hd.2.2.2, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    change _ = (((‖w‖ ^ 2)⁻¹ * ‖w‖) ^ 2 + 1)⁻¹ •
      ((2 : ℝ) • (‖w‖ ^ 2)⁻¹ • L w + (((‖w‖ ^ 2)⁻¹ * ‖w‖) ^ 2 - 1) • -p.val)
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    rw [show ((‖w‖ ^ 2)⁻¹ * ‖w‖) ^ 2 = (‖w‖ ^ 2)⁻¹ by field_simp,
      show (‖w‖ ^ 2)⁻¹ + 1 = (‖w‖ ^ 2 + 1) / ‖w‖ ^ 2 by field_simp; ring,
      inv_div, div_eq_mul_inv]
    match_scalars <;> field_simp; ring
  rw [he, d.right_inv (by rw [hd.2.1]; trivial)]

private lemma at_zero {p : S m} {L : V m →ₗᵢ[ℝ] V (m+1)}
    {c : OpenPartialHomeomorph (S m) (V m)}
    (hc : Parametrizes p L c) : c.symm 0 = -p := by
  apply Subtype.ext
  rw [hc.2.2.2]
  simp

theorem compactification : compactificationStatement := by
  intro m _ p
  let : Fact (finrank ℝ (V (m+1)) = m+1) := ⟨finrank_euclideanSpace_fin⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m
    (ne_zero_of_mem_unit_sphere p)).repr.symm
  let L := (ℝ ∙ p.val)ᗮ.subtypeₗᵢ.comp U.toLinearIsometry
  have h : (ℝ ∙ p.val)ᗮ = (ℝ ∙ (-p).val)ᗮ := by
    ext x
    simp [mem_orthogonal_singleton_iff_inner_right]
  obtain ⟨c, hc⟩ := normalize p U
  obtain ⟨d, hd⟩ := normalize (-p) (U.trans (LinearIsometryEquiv.ofEq _ _ h))
  have hd' : Parametrizes (-p) L d := hd
  have hr : Set.range c.symm = {p}ᶜ := by
    simpa only [hc.2.1, Set.image_univ, hc.1] using c.symm_image_target_eq_source
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq p c.symm
    (c.symm.isOpenEmbedding hc.2.1).toIsEmbedding hr
  have he : ∀ w : V m, e ↑w = c.symm w :=
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _
  refine ⟨e, c, d, L, fun w => mem_orthogonal_singleton_iff_inner_right.mp (U w).property,
    hc, hd', OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _, he,
    (he 0).trans (at_zero hc), ?_, ?_⟩
  · have hzero : d.symm 0 = p := (at_zero hd').trans (neg_neg p)
    exact (congrArg d hzero.symm).trans (d.right_inv (by rw [hd'.2.1]; trivial))
  · intro w hw
    rw [he]
    exact inversion p L hc hd' w hw

end
end JointTopology.SphereInfinity

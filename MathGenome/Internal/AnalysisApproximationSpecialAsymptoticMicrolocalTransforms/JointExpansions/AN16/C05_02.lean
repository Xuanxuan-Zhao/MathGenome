import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale

noncomputable section
open JointExpansions.AN19 MeasureTheory Metric
namespace JointExpansions.AN16.C05_02

variable {n : ℕ}

private lemma phase (ω : Direction n) (σ s : ℝ) (y : perp ω) :
    dot (s • ω.val + y.val) (σ • ω.val) = s * σ := by
  unfold dot
  rw [real_inner_smul_right, inner_add_left, real_inner_smul_left,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, add_zero, mul_comm]

private lemma splitIntegral (ω : Direction n) (g : E n → ℂ) (hg : Integrable g) :
    (∫ x, g x ∂euclideanVolume n) =
      ∫ s : ℝ, ∫ y : perp ω, g (s • ω.val + y.val) := by
  have h := (FiberVolume.directionSplit ω).1
  unfold offsetVolume subspaceVolume euclideanVolume at h
  unfold euclideanVolume
  have hi := h.integrable_comp_of_integrable hg
  have hm := hg.aestronglyMeasurable
  rw [← h.map_eq] at hm ⊢
  rw [integral_map h.measurable.aemeasurable hm]
  exact integral_prod _ hi

theorem slice : Expected.slice := by
  intro n _ f ω σ
  let g := fun x : E n => Complex.exp (-Complex.I * (dot x (σ • ω.val) : ℂ)) * f x
  have hg : Integrable g := by
    have hc : Continuous g := by
      unfold g dot
      exact Continuous.mul (by fun_prop) f.continuous
    refine (show Integrable f from f.integrable).norm.mono' hc.aestronglyMeasurable ?_
    filter_upwards [] with x
    simp [g, Complex.norm_exp]
  rw [AN19.fourier, splitIntegral ω g hg]
  unfold offsetVolume R subspaceVolume
  apply integral_congr_ae
  filter_upwards [] with s
  simp only [g, phase, integral_const_mul]

private lemma radial (hn : 2 ≤ n) (ξ : E n) :
    ∃ (ω : Direction n) (σ : ℝ), ξ = σ • ω.val := by
  by_cases hx : ξ = 0
  · let : Nontrivial (E n) := Module.finrank_pos_iff.mp
      (show 0 < Module.finrank ℝ (E n) by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨x,hx'⟩ := exists_norm_eq (E n) (show (0 : ℝ) ≤ 1 by norm_num)
    exact ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx'⟩, 0, by rw [zero_smul, hx]⟩
  exact ⟨⟨‖ξ‖⁻¹ • ξ, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩,
    ‖ξ‖, (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) ξ).symm⟩

theorem injectivity : Expected.injectivity := by
  intro n hn f g h
  change R f = R g at h
  have he : AN19.fourier f = AN19.fourier g := by
    funext ξ
    obtain ⟨ω, σ, rfl⟩ := radial hn ξ
    rw [← slice hn f ω σ, ← slice hn g ω σ, h]
  apply DFunLike.coe_injective
  exact (FourierScale.schwartz f).2.2.1.symm.trans
    ((congrArg inverseFourier he).trans (FourierScale.schwartz g).2.2.1)

end JointExpansions.AN16.C05_02

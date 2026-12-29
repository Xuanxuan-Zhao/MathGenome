import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RadonData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberVolume
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import Mathlib.Analysis.Normed.Module.Normalize

open MeasureTheory JointExpansions.AN16
open scoped InnerProductSpace
namespace JointExpansions.AN19.D04_01

theorem slice : Expected.slice := by
  intro n _ f θ η
  let F := fun x : E n => Complex.exp (-Complex.I * (dot x η.val : ℂ)) * f x
  have hi : Integrable F := by
    apply Integrable.bdd_mul (c := 1) f.integrable
    · exact (show Continuous (fun x : E n =>
        Complex.exp (-Complex.I * (dot x η.val : ℂ))) by unfold dot; fun_prop).aestronglyMeasurable
    · filter_upwards [] with x
      simp [Complex.norm_exp]
  have h := (FiberVolume.directionSplit θ).2
  unfold subspaceVolume offsetVolume euclideanVolume at h
  have hp := h.integrable_comp_of_integrable hi
  unfold Function.comp at hp
  have hm := hi.aestronglyMeasurable
  have he : inner ℝ θ.val η.val = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp η.property
  unfold X offsetVolume subspaceVolume
  change _ = ∫ x, F x
  rw [← h.map_eq] at hm ⊢
  rw [integral_map h.measurable.aemeasurable hm, integral_prod _ hp]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  simp [F, dot, inner_add_left, real_inner_smul_left, he]

theorem exists_direction {n : ℕ} (hn : 2 ≤ n) (ξ : E n) :
    ∃ θ : Direction n, ξ ∈ perp θ := by
  let V := Submodule.span ℝ {ξ}
  have hV : Module.finrank ℝ V ≤ 1 := by
    simpa [V] using finrank_span_le_ncard (R := ℝ) {ξ} (Set.finite_singleton ξ)
  have hd := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hd
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ Vᗮ by omega)
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv
  refine ⟨⟨u.val, by rw [Metric.mem_sphere, dist_zero_right]; exact hu⟩, ?_⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property)

theorem uniqueness : Expected.uniqueness := by
  intro n hn f g h
  have he : fourier f = fourier g := by
    funext ξ
    obtain ⟨θ, hθ⟩ := exists_direction hn ξ
    exact (slice hn f θ ⟨ξ, hθ⟩).symm.trans (by
      simp_rw [h]
      exact slice hn g θ ⟨ξ, hθ⟩)
  apply DFunLike.coe_injective
  exact (FourierScale.schwartz f).2.2.1.symm.trans
    ((congrArg inverseFourier he).trans (FourierScale.schwartz g).2.2.1)

end JointExpansions.AN19.D04_01

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmoothInterior
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SmoothExtension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Metric Filter Set
open scoped Topology
namespace FourVolumeAnalysis.AN04

theorem smoothInterior : Expected.smoothInterior := by
  intro K F hf hol ρ hρ δ hd z hz
  obtain ⟨r, hr, hr'⟩ := exists_between hz
  have hin : closedBall z r ⊆ interior K :=
    (closedBall_subset_ball hr').trans (interior_maximal ball_infDist_compl_subset isOpen_ball)
  let S := closedBall (0 : ℂ) δ
  have hs : IsCompact S := isCompact_closedBall _ _
  have hn : ball z (r - δ) ∈ 𝓝 z := ball_mem_nhds _ (sub_pos.mpr hr)
  have hsub (x : ℂ) (hx : x ∈ ball z (r - δ)) (w : ℂ) (hw : w ∈ S) :
      x - w ∈ closedBall z r := by
    have hw' : ‖w‖ ≤ δ := by simpa [S, mem_closedBall] using hw
    rw [mem_closedBall]
    refine (dist_triangle _ x _).trans ?_
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact (add_le_add hw' (mem_ball.mp hx).le).trans (by simp)
  have hc := (hol.deriv isOpen_interior).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn (hc.mono hin)
  let g := planeDilate ρ δ
  have hg : Continuous g :=
    (continuous_const (y := (δ^2)⁻¹)).smul (hρ.1.1.continuous.comp
      ((continuous_const (y := δ⁻¹)).smul continuous_id))
  have he : planeSmooth F ρ δ = fun x => ∫ w in S, F (x - w) * g w := by
    funext x
    rw [planeSmooth, convolution_eq_swap]
    symm
    change (∫ w in S, F (x - w) * g w) = ∫ w, F (x - w) * g w
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have hw0 : g w = 0 := by
      by_contra hne
      exact hw (planeDilate_support hρ hd (subset_tsupport g hne))
    rw [hw0, mul_zero]
  rw [he]
  have hcont (x : ℂ) : Continuous (fun w => F (x - w) * g w) :=
    (hf.comp (continuous_const.sub continuous_id)).mul hg
  have hder : ContinuousOn (fun w => deriv F (z - w) * g w) S :=
    (hc.comp (continuous_const.sub continuous_id).continuousOn
      (fun w hw => hin (hsub z (mem_of_mem_nhds hn) w hw))).mul hg.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict S) (F := fun x w => F (x - w) * g w)
    (F' := fun x w => deriv F (x - w) * g w) (bound := fun w => C * ‖g w‖)
    hn (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
    ((hcont z).continuousOn.integrableOn_compact hs)
    (hder.aestronglyMeasurable_of_isCompact hs hs.measurableSet) ?_
    ((continuous_const.mul hg.norm).continuousOn.integrableOn_compact hs) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem hs.measurableSet] with w hw
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ (hsub x hx w hw)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hs.measurableSet] with w hw
    intro x hx
    have h := hol.differentiableAt (isOpen_interior.mem_nhds (hin (hsub x hx w hw)))
    simpa only [Function.comp_def, mul_one] using
      (h.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const w)).mul_const (g w)

end FourVolumeAnalysis.AN04

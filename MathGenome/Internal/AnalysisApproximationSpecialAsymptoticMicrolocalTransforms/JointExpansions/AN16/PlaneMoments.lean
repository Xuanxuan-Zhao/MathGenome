import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneMomentData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.NecessaryMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneSliceIdentity
import Batteries.Tactic.OpenPrivate

open MeasureTheory JointExpansions.AN19 Metric
open scoped InnerProductSpace
namespace JointExpansions.AN16.PlaneMoments

open private weighted from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.NecessaryMoments

private theorem splitMoment {d n : ℕ} (f : SchwartzMap (E n) ℂ)
    (j : ℕ) (V : Plane d n) (u : planeOffset V) :
    Integrable (fun y : planeOffset V => (dot y.val u.val : ℂ) ^ j * Td f V y)
      (subspaceVolume (planeOffset V)) ∧
    (∫ y : planeOffset V, (dot y.val u.val : ℂ) ^ j * Td f V y
      ∂subspaceVolume (planeOffset V)) =
      ∫ x : E n, (dot x u.val : ℂ) ^ j * f x ∂euclideanVolume n := by
  let g := fun x : E n => (dot x u.val : ℂ) ^ j * f x
  have hg : Integrable g volume := weighted f j u.val
  have ha := FiberVolume.addition V.space
  unfold euclideanVolume subspaceVolume at ha
  have hi := ha.integrable_comp_of_integrable hg
  have he (y : planeOffset V) :
      (dot y.val u.val : ℂ) ^ j * Td f V y = ∫ z : V.space, g (z.val + y.val) := by
    unfold Td subspaceVolume
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    have hz := V.space.inner_right_of_mem_orthogonal z.property u.property
    simp only [g, dot, inner_add_left, hz, add_zero, add_comm z.val y.val]
  simp only [he]
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ y : planeOffset V, ∫ z : V.space, g (z.val + y.val)) = ∫ x, g x
  rw [FiberVolume.fubini V.space g hg]
  exact (integral_integral_swap (f := fun (z : V.space) (y : planeOffset V) =>
    g (z.val + y.val)) hi).symm

theorem moment : Expected.moment := by
  intro d n f j V u
  exact (splitMoment f j V u).2

theorem necessary : Expected.necessary := by
  intro d n hd hn f
  refine ⟨⟨hd, hn, ?_, fun j V u => (splitMoment f j V u).1⟩,
    fun j => ⟨_, NecessaryMoments.polynomial f j, moment f j⟩⟩
  obtain ⟨t, U, hc, h⟩ := PlaneSliceIdentity.uniform hd hn f
  refine ⟨t, U, hc, fun W hW => ?_⟩
  obtain ⟨ho, hk, F, hf, hs⟩ := h W hW
  exact ⟨ho, hk, F, hf, hs.1⟩

theorem compact : Expected.compact := by
  intro d n f hf
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max 0 r, le_max_left _ _, fun V y hy => ?_⟩
  have hz (z : V.space) : f (y.val + z.val) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hb := mem_closedBall_zero_iff.mp (hr hx)
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z.val y.val
      (V.space.inner_right_of_mem_orthogonal z.property y.property)
    rw [add_comm z.val y.val] at hp
    have hle : ‖y.val‖ ≤ ‖y.val + z.val‖ := by
      nlinarith [sq_nonneg ‖z.val‖, norm_nonneg (y.val + z.val)]
    exact (not_le_of_gt hy) ((hle.trans hb).trans (le_max_right _ _))
  simp [Td, hz]

end JointExpansions.AN16.PlaneMoments

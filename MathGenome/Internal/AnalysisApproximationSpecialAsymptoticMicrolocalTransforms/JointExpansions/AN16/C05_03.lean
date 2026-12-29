import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberPolar
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory JointExpansions.AN19 Metric Set Filter
namespace JointExpansions.AN16.C05_03

variable {n : ℕ}

private lemma shifted (hn : 2 ≤ n) (f : SchwartzMap (E n) ℂ) (x : E n) :
    Integrable (fun z : E n => ‖z‖⁻¹ • f (x + z)) volume := by
  have hm : AEStronglyMeasurable (fun z : E n => ‖z‖⁻¹ • f (x + z)) volume :=
    (measurable_norm.inv.smul (f.continuous.measurable.comp
      (measurable_const.add measurable_id))).aestronglyMeasurable
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E n) 1), integrableOn_union]
  constructor
  · apply integrableOn_ball_of_norm_le_rpow (α := 1) (C := SchwartzMap.seminorm ℝ 0 0 f)
      (by simp [E]; omega) (by simp [E]; norm_cast) _ hm
    refine Eventually.of_forall fun z => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
      Real.rpow_neg_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ _) (by positivity)
  · have hi : Integrable (fun z => f (x + z)) volume :=
      (measurePreserving_add_left volume x).integrable_comp_of_integrable f.integrable
    apply Integrable.mono hi.integrableOn hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hz' : 1 ≤ ‖z‖ := le_of_not_gt fun h => hz (mem_ball_zero_iff.mpr h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hz')

private lemma translate (f : E n → ℂ) (x : E n) (v : Direction n) :
    R f v (dot x v.val) = ∫ z : perp v, f (x + z.val) ∂subspaceVolume (perp v) := by
  let a := dot x v.val • v.val
  have h : x - a ∈ perp v := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    simp [a, dot, inner_sub_left, real_inner_smul_left,
      norm_eq_of_mem_sphere]
  let b : perp v := ⟨x - a, h⟩
  unfold R subspaceVolume
  rw [← integral_add_left_eq_self (fun z : perp v => f (a + z.val)) b]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change f (a + (x - a + z.val)) = _
  rw [← add_assoc, add_comm a, sub_add_cancel]

theorem adjoint : Expected.adjoint := Backprojection.adjoint

theorem normal : Expected.normal := by
  intro n hn f x
  let K := fun y : E n => ‖x - y‖⁻¹ • f y
  have he (z : E n) : FiberPolar.weight (n-1) n z • f (x + z) = K (x + z) := by
    simp [K, FiberPolar.weight, show n - (n - 1) = 1 by omega]
  have hi : Integrable (fun z => FiberPolar.weight (n-1) n z • f (x + z)) (euclideanVolume n) := by
    simpa only [FiberPolar.weight, show n - (n - 1) = 1 by omega, pow_one, euclideanVolume]
      using shifted hn f x
  obtain ⟨hv, hp⟩ := (FiberPolar.hyperplanes hn).2 (fun z => f (x + z))
    (f.continuous.comp (continuous_const.add continuous_id)).stronglyMeasurable hi
  simp_rw [he] at hi hp
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [translate]
    exact hv
  · exact ((measurePreserving_add_left volume x).integrable_comp_emb
      (Homeomorph.addLeft x).measurableEmbedding (g := K)).mp hi
  · unfold backprojection
    simp_rw [translate]
    unfold euclideanVolume at hp
    rw [integral_add_left_eq_self K x (μ := volume)] at hp
    exact hp

end JointExpansions.AN16.C05_03

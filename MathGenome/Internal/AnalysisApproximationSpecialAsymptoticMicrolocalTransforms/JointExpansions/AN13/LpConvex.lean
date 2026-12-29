import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.LpConvex
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped ENNReal

namespace JointExpansions.AN13

private theorem scalar_midpoint_lt {𝕜 : Type*} [RCLike 𝕜] {q : ℝ} (hq : 1 < q)
    {x y : 𝕜} (hne : x ≠ y) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ q < 1 / 2 * ‖x‖ ^ q + 1 / 2 * ‖y‖ ^ q := by
  rcases eq_or_ne ‖x‖ ‖y‖ with h | h
  · rw [← h, ← add_mul, add_halves, one_mul]
    exact Real.rpow_lt_rpow (norm_nonneg _) ((norm_midpoint_lt_iff h).2 hne)
      (lt_trans zero_lt_one hq)
  · have hs := (strictConvexOn_rpow hq).2 (Set.mem_Ici.mpr (norm_nonneg x))
      (Set.mem_Ici.mpr (norm_nonneg y)) h one_half_pos one_half_pos (add_halves (1 : ℝ))
    refine lt_of_le_of_lt (Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith : 0 ≤ q)) hs
    rw [norm_smul, Real.norm_of_nonneg one_half_pos.le, smul_eq_mul, smul_eq_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le x y) one_half_pos.le

theorem strictConvexSpaceLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (𝕜 : Type*) [RCLike 𝕜] {p : ℝ≥0∞} (hp : 1 < p) (ht : p < ∞) :
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    StrictConvexSpace ℝ (Lp 𝕜 p μ) := by
  let _ : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).2 hp
  have unit (u : Lp 𝕜 p μ) (hu : ‖u‖ = 1) : ∫ a, ‖u a‖ ^ p.toReal ∂μ = 1 := by
    have hn : 0 ≤ ∫ a, ‖u a‖ ^ p.toReal ∂μ := integral_nonneg fun _ => by positivity
    rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm hp0 ht.ne,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)] at hu
    rw [← Real.rpow_inv_rpow hn (lt_trans zero_lt_one hq).ne', hu, Real.one_rpow]
  apply StrictConvexSpace.of_norm_combo_ne_one
  intro f g hf hg hne
  refine ⟨1/2, 1/2, one_half_pos.le, one_half_pos.le, add_halves _, ?_⟩
  rw [← smul_add]
  intro hm
  let m := (1/2 : ℝ) • (f + g)
  have hm' : ∀ᵐ a ∂μ, m a = (1/2 : ℝ) • (f a + g a) := by
    filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (f + g), Lp.coeFn_add f g] with a ha hb
    simpa only [m, Pi.smul_apply, hb, Pi.add_apply] using ha
  have hi (u : Lp 𝕜 p μ) : Integrable (fun a => ‖u a‖ ^ p.toReal) μ :=
    (Lp.memLp u).integrable_norm_rpow hp0 ht.ne
  have hle : ∀ᵐ a ∂μ, ‖m a‖ ^ p.toReal ≤
      1/2 * ‖f a‖ ^ p.toReal + 1/2 * ‖g a‖ ^ p.toReal := by
    filter_upwards [hm'] with a ha
    rw [ha]
    rcases eq_or_ne (f a) (g a) with h | h
    · rw [h, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
        one_smul, ← add_mul, ← one_div, add_halves, one_mul]
    · exact (scalar_midpoint_lt hq h).le
  have he := (integral_eq_iff_of_ae_le (hi m)
    (((hi f).const_mul (1/2)).add ((hi g).const_mul (1/2))) hle).mp (by
      simp only [Pi.add_apply]
      rw [integral_add ((hi f).const_mul _) ((hi g).const_mul _),
        integral_const_mul, integral_const_mul, unit m hm, unit f hf, unit g hg]
      norm_num)
  apply hne
  apply Lp.ext
  filter_upwards [hm', he] with a ha heq
  by_contra h
  have hs := scalar_midpoint_lt hq h
  rw [← ha] at hs
  exact hs.ne heq

end JointExpansions.AN13

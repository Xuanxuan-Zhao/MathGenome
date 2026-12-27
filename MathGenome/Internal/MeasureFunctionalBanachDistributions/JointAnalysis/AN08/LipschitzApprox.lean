import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.LipschitzApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory Filter ContinuousLinearMap
open scoped NNReal ContDiff Topology Convolution
namespace JointAnalysis.AN08

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasureSpace V] [BorelSpace V] [Measure.IsAddHaarMeasure (volume : Measure V)]

private theorem convLip {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] ℝ →L[ℝ] B)
    {k : V → A} (hc : HasCompactSupport k) (hk : Continuous k)
    {g : V → ℝ} {b : ℝ≥0} (hg : LipschitzWith b g)
    {w : V → ℝ} (hw : Integrable w) (hle : ∀ t, ‖L (k t)‖ ≤ w t)
    {c : ℝ≥0} (h : (∫ t, w t) * b ≤ (c : ℝ)) :
    LipschitzWith c (k ⋆[L, volume] g) := by
  have hi := hc.convolutionExists_left L hk (hg.continuous.locallyIntegrable (μ := volume))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, convolution_def, convolution_def, ← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_of_norm_le (hw.mul_const ((b : ℝ) * dist x y))
    (Eventually.of_forall fun t => ?_)).trans ?_
  · rw [← map_sub]
    refine ((L (k t)).le_opNorm _).trans (mul_le_mul (hle t) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (hle t)))
    rw [← dist_eq_norm, ← dist_sub_right x y t]
    exact hg.dist_le_mul _ _
  · rw [integral_mul_const, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h dist_nonneg

private theorem existsConvLip {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] ℝ →L[ℝ] B)
    {k : V → A} (hc : HasCompactSupport k) (hk : Continuous k)
    {g : V → ℝ} {b : ℝ≥0} (hg : LipschitzWith b g)
    : ∃ c : ℝ≥0, LipschitzWith c (k ⋆[L, volume] g) := by
  have hw := (hk.integrable_of_hasCompactSupport hc (μ := volume)).norm.const_mul ‖L‖
  exact ⟨_, convLip L hc hk hg hw (fun t => L.le_opNorm _) (Real.le_coe_toNNReal _)⟩

set_option maxHeartbeats 800000 in
private theorem derivLip {k g : V → ℝ} (hc : HasCompactSupport k)
    (hk : ContDiff ℝ 1 k) {b : ℝ≥0} (hg : LipschitzWith b g) :
    ∃ c : ℝ≥0, LipschitzWith c (fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] g)) := by
  let L := (lsmul ℝ ℝ (E := ℝ)).precompL V
  have he : fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] g) =
      (fderiv ℝ k ⋆[L, volume] g) := funext fun x =>
    (hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk (hg.continuous.locallyIntegrable (μ := volume)) x).fderiv
  rw [he]
  have hd := hk.continuous_fderiv one_ne_zero
  exact existsConvLip L (hc.fderiv ℝ) hd hg

end

set_option maxHeartbeats 800000 in
theorem lipschitzApprox : LipschitzApproxSpec := by
  intro n b f hf
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hr1 (j : ℕ) : r j ≤ 1 := by
    exact div_le_one_of_le₀ (by simp) (by positivity)
  let φ (j : ℕ) : ContDiffBump (0 : (EuclideanSpace ℝ (Fin n))) :=
    ⟨r j / 2, r j, half_pos (hr j), half_lt_self (hr j)⟩
  let g (j : ℕ) (x : (EuclideanSpace ℝ (Fin n))) := max (-(j : ℝ)) (min j (f x))
  have hg (j : ℕ) : LipschitzWith b (g j) := (hf.const_min _).const_max _
  let u (j : ℕ) := ((φ j).normed volume ⋆[lsmul ℝ ℝ, volume] g j)
  have err (j : ℕ) (x : (EuclideanSpace ℝ (Fin n))) : dist (u j x) (g j x) ≤ (b : ℝ) * r j := by
    apply (φ j).dist_normed_convolution_le (hg j).continuous.aestronglyMeasurable
    intro y hy
    exact ((hg j).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (Metric.mem_ball.mp hy).le b.coe_nonneg)
  refine ⟨u, fun j => ?_, fun x => ?_⟩
  · have hu : LipschitzWith b (u j) := by
      refine convLip (lsmul ℝ ℝ) (φ j).hasCompactSupport_normed
        (φ j).continuous_normed (hg j) (φ j).integrable_normed (fun t => ?_) ?_
      · apply opNorm_le_bound _ ((φ j).nonneg_normed t)
        intro a
        rw [lsmul_apply, norm_smul, Real.norm_of_nonneg ((φ j).nonneg_normed t)]
      · rw [(φ j).integral_normed, one_mul]
    obtain ⟨c, hc⟩ := derivLip ((φ j).hasCompactSupport_normed (μ := volume))
      (φ j).contDiff_normed (hg j)
    refine ⟨⟨(φ j).normed volume, (φ j).contDiff_normed, (φ j).hasCompactSupport_normed,
      (φ j).nonneg_normed, (φ j).integral_normed, (φ j).support_normed_eq.subset,
      fun x => rfl⟩, ?_, hu, ?_, fun x => (Real.dist_eq _ _ ▸ err j x), ?_⟩
    · exact (φ j).hasCompactSupport_normed.contDiff_convolution_left _
        (φ j).contDiff_normed (hg j).continuous.locallyIntegrable
    · refine ⟨max ((j : ℝ) + b) (max (b : ℝ) c), fun x => ⟨?_, ?_, ?_⟩⟩
      · apply le_max_of_le_left
        have hgj : |g j x| ≤ (j : ℝ) := abs_le.mpr
          ⟨le_max_left _ _, max_le (by simp) (min_le_left _ _)⟩
        have he := err j x
        rw [Real.dist_eq] at he
        have hb := mul_le_mul_of_nonneg_left (hr1 j) b.coe_nonneg
        linarith [abs_sub_abs_le_abs_sub (u j x) (g j x)]
      · exact le_max_of_le_right (le_max_of_le_left (norm_fderiv_le_of_lipschitz ℝ hu))
      · exact le_max_of_le_right (le_max_of_le_right (norm_fderiv_le_of_lipschitz ℝ hc))
    · intro x
      have hz : |g j 0| ≤ |f 0| := by
        unfold g
        rw [abs_le]
        constructor
        · exact le_max_of_le_right (le_min (le_trans (neg_nonpos.mpr (abs_nonneg _))
            (Nat.cast_nonneg _)) (neg_abs_le _))
        · exact max_le (le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) (abs_nonneg _))
            ((min_le_right _ _).trans (le_abs_self _))
      have he := err j 0
      have hx := hu.dist_le_mul x 0
      rw [Real.dist_eq] at he
      rw [dist_zero_right, Real.dist_eq] at hx
      linarith [mul_le_mul_of_nonneg_left (hr1 j) b.coe_nonneg,
        abs_sub_abs_le_abs_sub (u j 0) (g j 0), abs_sub_abs_le_abs_sub (u j x) (u j 0)]
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun j => (b : ℝ) * r j) ?_ ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)]
        with j hj
      have h : g j x = f x := by
        have ha := abs_le.mp hj
        exact (congrArg (max (-(j : ℝ))) (min_eq_right ha.2)).trans (max_eq_right ha.1)
      simpa only [h] using err j x
    · simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b : ℝ)
end JointAnalysis.AN08

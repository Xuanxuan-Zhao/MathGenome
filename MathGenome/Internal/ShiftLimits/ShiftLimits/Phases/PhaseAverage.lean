import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Moments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ShiftEndpoints
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.PhaseAverage
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory
open scoped Topology BigOperators NNReal

namespace ShiftLimits.PhaseAverage

noncomputable section

private theorem integral_uniformPrefix {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (N : ℕ+) (f : ℕ → E) :
    (∫ n, f n ∂(uniformPrefix N : Measure ℕ)) =
      ((N : ℕ) : ℝ)⁻¹ • ∑ n ∈ Finset.Icc 1 (N : ℕ), f n := by
  let s : Finset ℕ := Finset.Icc 1 (N : ℕ)
  have hs : (s : Set ℕ) = Set.Icc 1 (N : ℕ) := Finset.coe_Icc _ _
  have hi : IntegrableOn f (s : Set ℕ) Measure.count := by
    rw [← (s : Set ℕ).biUnion_of_singleton]
    simp [integrableOn_finset_iUnion]
  change (∫ n, f n ∂ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ))) = _
  rw [← hs, ProbabilityTheory.uniformOn, ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_finset s hi, Measure.count_apply_finset]
  simp [s, Nat.card_Icc]

private theorem integral_finiteMarginal_empirical (N : ℕ+) (row : Path Circle)
    (H : Finset ℤ) (f : (H → Circle) → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂(finiteMarginal H (empiricalLaw row N) : Measure (H → Circle))) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ), f (fun h ↦ row ((n : ℤ) + h))) / (N : ℝ) := by
  change (∫ x, f x ∂(((uniformPrefix N : Measure ℕ).map (shiftedRow row)).map
    (finiteProjection H))) = _
  rw [Measure.map_map (measurable_finiteProjection H) (measurable_shiftedRow row),
    integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    integral_uniformPrefix]
  simp only [smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]
  rfl

theorem tendsto_pathMoment : PhaseAverageSpec.pathMomentStatement := by
  intro rows N μ H a hlim
  have hc : Continuous (circleMonomial H a : Path Circle → ℂ) := by
    change Continuous (fun x : Path Circle ↦ ∏ i ∈ H, (x i : ℂ) ^ a i)
    simp_rw [← Circle.coe_zpow]
    exact continuous_finsetProd _ fun i _ ↦
      continuous_subtype_val.comp ((continuous_apply i).zpow (a i))
  let test : BoundedContinuousFunction (Path Circle) ℂ := BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim.2 test
  have he (j : ℕ) :
      (∫ x, test x ∂(empiricalLaw (rows j) (N j) : Measure (Path Circle))) =
        ShiftEndpoints.signedMean (N j) (fun n ↦ circleMonomial H a (fun h ↦ rows j (n + h))) := by
    change (∫ x, circleMonomial H a x ∂((uniformPrefix (N j) : Measure ℕ).map
      (shiftedRow (rows j)))) = _
    rw [integral_map (measurable_shiftedRow (rows j)).aemeasurable hc.aestronglyMeasurable,
      integral_uniformPrefix]
    simp only [ShiftEndpointSpec.signedMean, Phase.mean, Complex.real_smul,
      div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_natCast]
    rw [mul_comm]
    rfl
  simp_rw [he] at ht
  exact ht

theorem tendsto_mixedShiftAverage : PhaseAverageSpec.mixedMomentStatement := by
  intro rows N μ H a hlim
  let P (j : ℕ) := ShiftEndpoints.pathAverage (N j) (fun _ : H ↦ rows j)
    (fun h ↦ (h : ℤ)) (fun h ↦ a h) (fun _ ↦ 0)
  have hP : Tendsto P atTop (𝓝 (processMoment μ H a)) := by
    have hp : P = (fun j ↦ ShiftEndpoints.signedMean (N j) fun n ↦
        circleMonomial H a (fun h ↦ (rows j).circleExtend (n + h))) := by
      funext j
      simp only [P, ShiftEndpointSpec.pathAverage, sub_zero, Circle.coe_zpow]
      congr 1
      funext n
      exact Finset.prod_coe_sort H (fun h ↦ ((rows j).circleExtend (n + h) : ℂ) ^ a h)
    rw [hp]
    exact tendsto_pathMoment (fun j ↦ (rows j).circleExtend) N μ H a hlim
  refine hP.congr_dist ?_
  have hB : Tendsto (fun j ↦
      (2 * ((∑ h : H, (-(h : ℤ)).toNat : ℕ) : ℝ)) / ((N j : ℕ) : ℝ))
      atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat _).comp hlim.1
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hB
  simpa only [P, dist_eq_norm, norm_sub_rev, ShiftEndpoints.centeredAverage_zero,
    norm_zero, add_zero, Finset.prod_const_one, mul_one] using
      ShiftEndpoints.norm_centeredAverage_sub_pathAverage_le (N j)
        (fun _ : H ↦ rows j) (fun h ↦ (h : ℤ)) (fun h ↦ a h) (fun _ ↦ 0)

private theorem dist_circle_le_two (x y : Circle) : dist x y ≤ 2 := by
  change dist (x : ℂ) (y : ℂ) ≤ 2
  rw [dist_eq_norm]
  simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (x : ℂ) (y : ℂ)

theorem tendsto_shiftedMeanDistance : PhaseAverageSpec.shiftedDistanceStatement := by
  intro rows other N hN hclose h
  let D (j : ℕ) (n : ℤ) := dist (rows j n) (other j n)
  have he (j : ℕ) (b : ℤ) :
      ShiftEndpoints.signedMean (N j) (fun n ↦ (D j (n + b) : ℂ)) =
        (((∑ n ∈ Finset.Icc 1 (N j : ℕ), D j (n + b)) / (N j : ℝ) : ℝ) : ℂ) := by
    simp [ShiftEndpointSpec.signedMean, Phase.mean]
  have hB : Tendsto (fun j ↦ 2 * (h.natAbs : ℝ) * 2 / ((N j : ℕ) : ℝ))
      atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat _).comp hN
  refine hclose.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hB)
  have hj := ShiftEndpoints.norm_signedMean_translate_sub_le (N j)
    (fun n ↦ (D j n : ℂ)) 2 h (fun n ↦ by
      simpa [abs_of_nonneg dist_nonneg, D] using dist_circle_le_two (rows j n) (other j n))
  have he0 := he j 0
  simp only [add_zero] at he0
  rw [he j h, he0] at hj
  rw [dist_comm, Real.dist_eq]
  simpa only [D, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hj

private theorem mean_test_dist_le (N : ℕ+) (H : Finset ℤ) (x y : ℕ → H → Circle)
    {f : (H → Circle) → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    dist ((∑ n ∈ Finset.Icc 1 (N : ℕ), f (x n)) / (N : ℝ))
         ((∑ n ∈ Finset.Icc 1 (N : ℕ), f (y n)) / (N : ℝ)) ≤
      (L : ℝ) * ∑ h : H,
        (∑ n ∈ Finset.Icc 1 (N : ℕ), dist (x n h) (y n h)) / (N : ℝ) := by
  let s := Finset.Icc 1 (N : ℕ)
  change dist ((∑ n ∈ s, f (x n)) / _) ((∑ n ∈ s, f (y n)) / _) ≤ _
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hpoint (n : ℕ) : ‖f (x n) - f (y n)‖ ≤
      (L : ℝ) * ∑ h : H, dist (x n h) (y n h) := by
    rw [← dist_eq_norm]
    apply (hf.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ L.property
    refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)).2 fun h ↦ ?_
    exact Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_univ h)
  rw [dist_eq_norm, ← sub_div, norm_div, Real.norm_of_nonneg hN,
    ← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ s, (f (x n) - f (y n))‖ / (N : ℝ) ≤
        (∑ n ∈ s, ‖f (x n) - f (y n)‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right (norm_sum_le _ _) hN
    _ ≤ (∑ n ∈ s, (L : ℝ) * ∑ h : H, dist (x n h) (y n h)) / (N : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ hpoint n) hN
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]

private theorem shiftLimit_of_meanDistance (rows other : ℕ → Path Circle) (N : ℕ → ℕ+)
    (μ : ProcessLaw Circle)
    (hclose : Tendsto (fun j ↦ (∑ n ∈ Finset.Icc 1 (N j : ℕ),
      dist (rows j n) (other j n)) / (N j : ℝ)) atTop (𝓝 0))
    (hlim : IsShiftLimitAlong rows N μ) : IsShiftLimitAlong other N μ := by
  refine ⟨hlim.1, (weakConverges_iff_finiteMarginals _ _).2 fun H ↦ ?_⟩
  have hfinite := (weakConverges_iff_finiteMarginals _ _).1 hlim.2 H
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb ⟨L, hL⟩
  have htest := tendsto_iff_forall_lipschitz_integral_tendsto.mp
    hfinite f hb ⟨L, hL⟩
  refine htest.congr_dist ?_
  simp_rw [integral_finiteMarginal_empirical _ _ _ _ hL.continuous]
  have hshift := tendsto_shiftedMeanDistance rows other N hlim.1 hclose
  have hsum : Tendsto (fun j ↦ (L : ℝ) * ∑ h : H,
      (∑ n ∈ Finset.Icc 1 (N j : ℕ), dist (rows j ((n : ℤ) + h))
        (other j ((n : ℤ) + h))) / (N j : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ
      (fun (h : H) _ ↦ hshift (h : ℤ))).const_mul (L : ℝ)
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ mean_test_dist_le (N j) H
    (fun n h ↦ rows j ((n : ℤ) + h)) (fun n h ↦ other j ((n : ℤ) + h)) hL) hsum

theorem isShiftLimitAlong_congr : PhaseAverageSpec.shiftLimitCongrStatement := by
  intro rows other N μ hclose
  exact ⟨shiftLimit_of_meanDistance rows other N μ hclose,
    shiftLimit_of_meanDistance other rows N μ (by simpa [dist_comm] using hclose)⟩

end

end ShiftLimits.PhaseAverage

import Mathlib.MeasureTheory.Function.Floor
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SlitLogGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Complex MeasureTheory Set Filter Topology
namespace JointExpansions.AN14

private def K (z : ℂ) (t : ℝ) := (stirlingP2 t : ℂ) / (z + t)^2

private lemma shift {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    z + t ∈ slitPlane := by
  simp only [mem_slitPlane_iff, add_re, add_im, ofReal_re, ofReal_im, add_zero] at *
  rcases hz with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr h

private lemma p_bound (t : ℝ) : ‖(stirlingP2 t : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_eq_abs, abs_le]
  unfold stirlingP2
  have h := Int.fract_nonneg t
  have h' := Int.fract_lt_one t
  constructor <;> nlinarith [sq_nonneg (Int.fract t)]

private lemma kernel (z : ℂ) (hz : z ∈ slitPlane) :
    IntegrableOn (K z) (Ioi 0) ∧
    DifferentiableAt ℂ (fun w => ∫ t in Ioi (0:ℝ), K w t) z := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_slitPlane.mem_nhds hz)
  let s := Metric.ball z (r/2)
  let C := 1 + (1 + ‖z‖ + r/2) / (r/2)
  have hp : 0 < r/2 := by positivity
  have lower (t : ℝ) (ht : 0 < t) (w : ℂ) (hw : w ∈ s) :
      r/2 ≤ ‖w + t‖ ∧ t + 1 ≤ C * ‖w + t‖ := by
    have hw' := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hw'
    have hd : r ≤ ‖z + t‖ := by
      by_contra! h
      have hmem : -(t:ℂ) ∈ slitPlane := hball (by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm, sub_neg_eq_add]; exact h)
      simp [mem_slitPlane_iff] at hmem
      linarith
    have h1 : r/2 ≤ ‖w + t‖ := by
      have H := norm_sub_le (w + t) (w - z)
      rw [show w + (t:ℂ) - (w - z) = z + t by ring] at H
      linarith
    refine ⟨h1, ?_⟩
    have H := norm_sub_le (w + t) w
    rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos ht] at H
    have H' := norm_add_le (w - z) z
    rw [sub_add_cancel] at H'
    unfold C
    rw [add_mul, one_mul]
    have h2 := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ (1 + ‖z‖ + r/2) / (r/2) by positivity)
    rw [div_mul_cancel₀ _ hp.ne'] at h2
    linarith
  let B := fun t : ℝ => C^2 * (t+1)^(-2:ℝ)
  have bi : IntegrableOn B (Ioi 0) := (integrableOn_add_rpow_Ioi_of_lt
    (by norm_num : (-2:ℝ) < -1) (by norm_num : -(1:ℝ) < 0)).const_mul _
  have aux (t : ℝ) (ht : 0 < t) (w : ℂ) (hw : w ∈ s) :
      ‖K w t‖ ≤ B t := by
    obtain ⟨a,b⟩ := lower t ht w hw
    have hw0 := hp.trans_le a
    unfold K B
    rw [norm_div, norm_pow, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ 1 * (t+1)^2 := by gcongr; exact p_bound t
      _ ≤ _ := by rw [one_mul, ← mul_pow]; gcongr
  have mf : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  have meas (w : ℂ) : Measurable (K w) := by unfold K stirlingP2; fun_prop
  have hi : IntegrableOn (K z) (Ioi 0) :=
    Integrable.mono' bi (meas z).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => aux t ht z (Metric.mem_ball_self hp))
  refine ⟨hi, ?_⟩
  let D := fun (w : ℂ) (t : ℝ) => -2 * K w t / (w + t)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := D)
    (Metric.ball_mem_nhds z hp) (Eventually.of_forall fun w => (meas w).aestronglyMeasurable)
    hi (by apply Measurable.aestronglyMeasurable; unfold D K stirlingP2; fun_prop) ?_ (bi.const_mul (2/(r/2))) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    have a := (lower t ht w hw).1
    unfold D
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, mul_div_right_comm]
    gcongr
    · exact aux t ht w hw
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro w hw
    have hn := norm_pos_iff.mp (hp.trans_le (lower t ht w hw).1)
    unfold D K
    convert (hasDerivAt_const w (stirlingP2 t : ℂ)).div (((hasDerivAt_id' w).add_const (t:ℂ)).pow 2)
      (pow_ne_zero 2 hn) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring

private def A (z : ℂ) := (z - 1/2) * log z + 1/(12*z)

private lemma intK {z : ℂ} (hz : z ∈ slitPlane) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (K z) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((kernel z hz).1.mono_set fun _ h => ha.trans_lt h.1)

private lemma unitK {z : ℂ} (hz : z ∈ slitPlane) (k : ℕ) :
    (∫ t : ℝ in (k:ℝ)..(k:ℝ)+1, K z t) =
    1 + A (z+k) - A (z+k+1) + log (z+k) := by
  let p := fun x : ℂ => ((x-k)^2 - (x-k) + 1/6)/2
  let F := fun x : ℂ => x - (z+k+1/2) * log (z+x) - p x / (z+x)
  have der (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun y : ℝ => F y) (p t / (z+t)^2) t := by
    have h := shift hz ht
    have hn := slitPlane_ne_zero h
    apply HasDerivAt.comp_ofReal
    have d := hasDerivAt_id' (t:ℂ)
    have e := d.sub_const (k:ℂ)
    have f := d.const_add z
    convert (d.sub ((f.clog h).const_mul (z+k+1/2))).sub
      (((((e.pow 2).sub e).add_const (1/6:ℂ)).div_const 2).div f hn) using 1
    unfold p
    simp only [Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hle : (k:ℝ) ≤ k+1 := by linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y : ℝ => F y) hle
    (fun t ht => (der t (le_trans (by positivity) ht.1)).continuousAt.continuousWithinAt)
    _ (intK hz (by positivity) hle)]
  · unfold F p A
    push_cast
    rw [← add_assoc z (k:ℂ) 1]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro t ht
    have hf : ⌊t⌋ = (k:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨ht.1.le,ht.2⟩)
    unfold K stirlingP2 Int.fract
    rw [hf]
    push_cast
    exact der t (le_trans (by positivity) ht.1.le)

private lemma sumK {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    ∑ k ∈ Finset.range n, log (z+k) =
      (∫ t : ℝ in 0..n, K z t) - n - A z + A (z+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intK hz le_rfl (Nat.cast_nonneg n)) (intK hz (b := (n:ℝ)+1) (by positivity) (by linarith)), unitK hz]
    rw [← add_assoc z (n:ℂ) 1]
    ring

private def correction (n : ℕ) : ℝ :=
  Real.log n.factorial - ((n:ℝ)+1/2) * Real.log n + n

private lemma corr_limit : Tendsto (fun n => (correction n : ℂ)) atTop
    (𝓝 ((Real.log (2 * Real.pi) : ℂ) / 2)) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const
    (Real.log 2 / 2)
  have h' := (Complex.continuous_ofReal.tendsto _).comp h
  rw [Real.log_sqrt (by positivity), ← add_div, add_comm (Real.log Real.pi)] at h'
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  rw [ofReal_div, ofReal_ofNat] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, correction, Stirling.log_stirlingSeq_formula,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0),
    Real.log_div (by positivity : (n:ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
  congr 1
  ring

private lemma nzshift {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) : z + n ≠ 0 := by
  simpa using slitPlane_ne_zero (shift hz (Nat.cast_nonneg (α := ℝ) n))

private def eulerLog (z : ℂ) (n : ℕ) :=
  log (n:ℂ) * z + (Real.log n.factorial : ℂ) -
    ∑ j ∈ Finset.range (n+1), log (z+j)

private lemma expEuler {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) (hn : 0 < n) :
    exp (eulerLog z n) = GammaSeq z n := by
  unfold eulerLog GammaSeq
  rw [exp_sub, exp_add, exp_sum, ← ofReal_exp, Real.exp_log (by positivity),
    ofReal_natCast, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')]
  simp only [exp_log (nzshift hz _)]

private lemma logshift {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) (hn : 0 < n) :
    log (z+n) = (Real.log n : ℂ) + log (1 + z/n) := by
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : (↑(n:ℝ):ℂ) * (1 + z/n) = z+n := by push_cast; field_simp; ring
  have hm := nzshift hz n
  rw [← he] at hm
  exact he ▸ (log_ofReal_mul (Nat.cast_pos.mpr hn) (right_ne_zero_of_mul hm))

private lemma eulerLimit {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (eulerLog z) atTop (𝓝 (slitLogGamma z)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
  have hg : Tendsto (fun n : ℕ => 1 + z/(n:ℂ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (hn.const_mul z).const_add 1
  have hl : Tendsto (fun n : ℕ => log (1 + z/(n:ℂ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (differentiableAt_log (z := 1) (by simp [mem_slitPlane_iff])).continuousAt.tendsto.comp hg
  have hnl := tendsto_nat_mul_log_one_add_of_tendsto (g := fun n => z/n) (t := z) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
    field_simp)
  have hi := intervalIntegral_tendsto_integral_Ioi 0 (kernel z hz).1 tendsto_natCast_atTop_atTop
  have h := (((((corr_limit.add_const (A z)).sub hi).sub hnl).sub
    (hl.const_mul (z+1/2))).sub ((hn.div hg one_ne_zero).div_const 12))
  have eq : (Real.log (2 * Real.pi) : ℂ)/2 + A z - (∫ t in Ioi (0:ℝ), K z t) -
      z - (z+1/2)*0 - 0/1/12 = slitLogGamma z := by
    unfold A slitLogGamma K
    ring
  rw [eq] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn0 : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
  have hd : (n:ℂ)⁻¹ / (1 + z/n) / 12 = 1/(12*(z+n)) := by
    rw [← one_div, div_div, div_div]
    congr 1
    field_simp
    ring
  unfold eulerLog correction
  simp only [Pi.div_apply]
  rw [Finset.sum_range_succ, sumK hz, hd]
  unfold A
  rw [logshift hz n hn']
  push_cast
  ring

theorem slitLogGamma_spec : Specs.slitLogGamma_spec := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold slitLogGamma
    refine DifferentiableAt.sub ?_ (kernel z hz).2
    have h := slitPlane_ne_zero hz
    have hl := differentiableAt_log hz
    fun_prop (disch := simp [h])
  · intro z hz
    refine ⟨(kernel z hz).1, tendsto_nhds_unique ?_ (GammaSeq_tendsto_Gamma z)⟩
    apply ((continuous_exp.tendsto _).comp (eulerLimit hz)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn using expEuler hz n hn
  · intro x hx
    have he : slitLogGamma x = (↑((x-1/2) * Real.log x - x + Real.log (2*Real.pi)/2 +
        1/(12*x) - ∫ t : ℝ in Ioi 0, stirlingP2 t / (x+t)^2) : ℂ) := by
      unfold slitLogGamma
      rw [ofReal_sub, ← integral_complex_ofReal]
      simp only [ofReal_add, ofReal_sub, ofReal_mul, ofReal_div, ofReal_pow, ofReal_one,
        ofReal_ofNat, ofReal_log hx.le]
    rw [he, ofReal_im]

end JointExpansions.AN14

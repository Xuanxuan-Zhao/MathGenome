import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_GENERALIZED
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BoundarySeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BoundaryOne
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN14
open Filter Topology FormalMultilinearSeries
open scoped ENNReal
open private boundaryTheta powerError from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BoundarySeries

theorem convergenceAtOne : Expected.convergenceAtOne := by
  intro q a b ha hb
  let σ := (∑ j, b j) - ∑ i, a i
  constructor
  · rintro ⟨L,hL⟩
    have ht : Tendsto (generalCoeff a b) atTop (𝓝 0) := by
      simpa [Finset.sum_range_succ] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    have hs : -1 < σ.re := by
      have h := boundaryTheta a b ha hb 1 norm_one
      have hp := h.tendsto_zero_iff.mpr (by simpa using ht.norm)
      by_contra! hle
      obtain ⟨n,hn,hn'⟩ := ((hp.eventually (gt_mem_nhds zero_lt_one)).and
        (eventually_ge_atTop 1)).exists
      exact hn.not_ge (Real.one_le_rpow (by exact_mod_cast hn') (by unfold σ at hle; linarith))
    by_contra! hhi
    obtain ⟨hc,e,he,ee⟩ := boundaryAsymptotic a b ha hb
    let C := (∏ j, Complex.Gamma (b j)) / ∏ i, Complex.Gamma (a i)
    let s := -1 - σ
    have hn : s.re < 0 := by simp only [s, Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
    have herr : Summable (fun n : ℕ => generalCoeff a b n - C * (n : ℂ) ^ s) := by
      apply ((powerError hn he).mul_left C).congr_atTop
      filter_upwards [ee] with n h
      rw [h]
      unfold C s σ
      ring
    have hu := (hL.comp (tendsto_add_atTop_nat 1)).sub_const (generalCoeff a b 0)
    have hv := ((summable_nat_add_iff 1).mpr herr).hasSum.tendsto_sum_nat
    apply boundaryOne σ hs hhi _
    apply ((hu.sub hv).div_const C).congr'
    filter_upwards with N
    simp only [Function.comp_apply, Finset.sum_range_succ', add_sub_cancel_right,
      Finset.sum_sub_distrib, sub_sub_cancel, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
    exact mul_div_cancel_left₀ _ hc
  · intro h
    have hs : Summable (generalCoeff a b) := by
      apply Summable.of_norm
      simpa using (boundaryAbsolute a b ha hb 1 norm_one).mpr h
    exact ⟨_, hs.hasSum.tendsto_sum_nat⟩

variable {p q : ℕ} {f : ℂ → ℂ} {u : ℕ → ℂ} {r : ℝ≥0∞}

private theorem expandBall (hr : 0 < r)
    (h : ∀ z ∈ Metric.eball (0 : ℂ) r, HasSum (fun n => u n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (ofScalars ℂ u) 0 r := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun t ht => ?_, hr, fun {z} hz => ?_⟩
  · have hz : (t : ℂ) ∈ Metric.eball (0 : ℂ) r := by
      simpa [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] using ht
    apply le_radius_of_tendsto (l := 0)
    simpa [ofScalars_norm, norm_mul, norm_pow] using (h _ hz).summable.tendsto_atTop_zero.norm
  · simpa only [zero_add, ofScalars_apply_eq, smul_eq_mul] using h z hz

private theorem shiftBall (hf : HasFPowerSeriesOnBall f (ofScalars ℂ u) 0 r) (c : ℂ) :
    HasFPowerSeriesOnBall (thetaShift c f) (ofScalars ℂ (fun n => (c+n)*u n)) 0 r := by
  apply expandBall hf.r_pos
  intro z hz
  have hd := (ContinuousLinearMap.apply ℂ ℂ z).hasSum (hf.fderiv.hasSum hz)
  have hθ : HasSum (fun n : ℕ => (n : ℂ) * u n * z ^ n) (z * deriv f z) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    simp only [ContinuousLinearMap.apply_apply, zero_add, derivSeries_apply_diag,
      ofScalars_apply_eq, smul_eq_mul, nsmul_eq_mul] at hd
    rw [show z * deriv f z = fderiv ℂ f z z by
      rw [deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]]
    exact hd.congr_fun fun n => by ring
  have h := hf.hasSum hz
  rw [zero_add] at h
  apply (hθ.add (h.mul_left c)).congr_fun
  intro n
  rw [ofScalars_apply_eq, smul_eq_mul]
  ring

private theorem productBall (hf : HasFPowerSeriesOnBall f (ofScalars ℂ u) 0 r)
    (a : Fin p → ℂ) :
    HasFPowerSeriesOnBall (thetaProduct a f)
      (ofScalars ℂ (fun n => (∏ i, (a i + n))*u n)) 0 r := by
  induction p with
  | zero => simpa [thetaProduct] using hf
  | succ p ih =>
    simpa only [thetaProduct, Fin.prod_univ_succ, mul_assoc] using
      shiftBall (ih fun i => a i.succ) (a 0)

private def timesX (v : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => v n

private theorem timesXBall (hf : HasFPowerSeriesOnBall f (ofScalars ℂ u) 0 r) :
    HasFPowerSeriesOnBall (fun z => z * f z) (ofScalars ℂ (timesX u)) 0 r := by
  apply expandBall hf.r_pos
  intro z hz
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, timesX, zero_mul, sub_zero]
  have h := hf.hasSum hz
  rw [zero_add] at h
  apply (h.mul_left z).congr_fun
  intro n
  rw [ofScalars_apply_eq, smul_eq_mul, pow_succ]
  ring

theorem equation_iff_recurrence (hf : HasFPowerSeriesOnBall f (ofScalars ℂ u) 0 r)
    (a : Fin p → ℂ) (b : Fin q → ℂ) :
    (∀ z ∈ Metric.eball (0 : ℂ) r, generalEquation a b f z) ↔ generalRecurrence a b u := by
  let v := fun n : ℕ => (0 + (n : ℂ)) * ((∏ j, (b j - 1 + n))*u n)
  let w := timesX (fun n : ℕ => (∏ i, (a i + n))*u n)
  have hl : HasFPowerSeriesOnBall (thetaShift 0 (thetaProduct (fun j => b j - 1) f))
      (ofScalars ℂ v) 0 r := shiftBall (productBall hf _) 0
  have hr : HasFPowerSeriesOnBall (fun z => z * thetaProduct a f z)
      (ofScalars ℂ w) 0 r := timesXBall (productBall hf a)
  have hs (n : ℕ) : v (n+1) = ((n : ℂ)+1) * (∏ j, (b j + n)) * u (n+1) := by
    simp only [v, zero_add, Nat.cast_add, Nat.cast_one, mul_assoc,
      show ∀ x y : ℂ, x - 1 + (y + 1) = x + y by intros; ring]
  constructor
  · intro he
    have hv : v = w := ofScalars_series_injective ℂ ℂ
      ((hl.congr (g := fun z => z * thetaProduct a f z) he).hasFPowerSeriesAt.eq_formalMultilinearSeries
        hr.hasFPowerSeriesAt)
    intro n
    rw [← hs, hv]
    rfl
  · intro he z hz
    have hv : v = w := by
      funext n
      cases n with
      | zero => simp [v,w,timesX]
      | succ n => rw [hs, he]; rfl
    rw [hv] at hl
    simpa only [zero_add, generalEquation] using (hl.hasSum hz).unique (hr.hasSum hz)

private theorem factor_ne (b : Fin q → ℂ) (hb : ∀ j, allowed (b j)) (n : ℕ) :
    ((n : ℂ)+1) * (∏ j, (b j + n)) ≠ 0 := by
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  · exact_mod_cast Nat.succ_ne_zero n
  · exact mt add_eq_zero_iff_eq_neg.mp (hb j n)

theorem generalCoeff_recurrence (a : Fin p → ℂ) (b : Fin q → ℂ)
    (hb : ∀ j, allowed (b j)) : generalRecurrence a b (generalCoeff a b) := by
  intro n
  have step (x : ℂ) : rising x (n+1) = rising x n * (x+n) := by
    rw [rising_eq_prod, Finset.prod_range_succ, rising_eq_prod]
  simp only [generalCoeff, step, Finset.prod_mul_distrib, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show ((n : ℂ)+1) * (n.factorial : ℂ) *
      ((∏ j, rising (b j) n) * ∏ j, (b j + n)) =
      (((n : ℂ)+1) * ∏ j, (b j + n)) * ((n.factorial : ℂ) * ∏ j, rising (b j) n) by ring,
      div_mul_eq_div_div, mul_div_assoc', mul_div_cancel₀ _ (factor_ne b hb n)]
  ring

theorem generalODE : Expected.generalODE := by
  intro p q a b hb
  have h0 : generalCoeff a b 0 = 1 := by simp [generalCoeff, rising_eq_prod]
  have hc := generalCoeff_recurrence a b hb
  have uniq (v : ℕ → ℂ) (hv : v 0 = 1) (he : generalRecurrence a b v) :
      v = generalCoeff a b := by
    funext n
    induction n with
    | zero => exact hv.trans h0.symm
    | succ n ih =>
      apply mul_left_cancel₀ (factor_ne b hb n)
      rw [he n, hc n, ih]
  refine ⟨h0, hc, uniq, ?_, ?_⟩
  · intro z hz
    have hp := (ofScalars ℂ (generalCoeff a b)).hasFPowerSeriesOnBall
      (lt_of_le_of_lt bot_le (Metric.mem_eball.mp hz))
    have he : generalSeries a b = (ofScalars ℂ (generalCoeff a b)).sum := by
      funext x
      exact (ofScalars_sum_eq (generalCoeff a b) x).symm
    rw [he]
    exact (equation_iff_recurrence hp a b).mpr hc z hz
  · intro r _ f v hf hv he
    exact uniq v hv ((equation_iff_recurrence hf a b).mp he)

theorem generalized : Expected.generalized :=
  ⟨GeneralSeries.termination, GeneralSeries.entire, GeneralSeries.radiusOne,
    GeneralSeries.radiusZero, boundaryAbsolute, convergenceAtOne, boundaryOrdinary, generalODE⟩

end JointExpansions.AN14

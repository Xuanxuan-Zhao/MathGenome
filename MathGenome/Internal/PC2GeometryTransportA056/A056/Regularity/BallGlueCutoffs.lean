import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.BallGlueCutoffs
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BallGlueCoarea
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal
namespace A056.BallGlueCutoffs

private def ramp (r h t : ℝ) := smoothTransition ((t-r)/h)

variable {r h : ℝ}
private lemma smooth (r h : ℝ) : ContDiff ℝ 1 (ramp r h) :=
  (smoothTransition.contDiff (n := 1)).comp
    ((contDiff_id.sub contDiff_const).div_const h)

private lemma low (hh : 0 < h) {t : ℝ} (ht : t ≤ r) : ramp r h t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hh.le)

private lemma high (hh : 0 < h) {t : ℝ} (ht : r+h ≤ t) : ramp r h t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hh).mpr (by linarith))

private lemma positive (r : ℝ) (hh : 0 < h) (t : ℝ) : 0 ≤ deriv (ramp r h) t := by
  have hm : Monotone (ramp r h) := fun _ _ hab =>
    smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hh.le)
  exact hm.deriv_nonneg

private lemma outside (hh : 0 < h) {t : ℝ} (ht : t ∉ closedBall r h) :
    deriv (ramp r h) t = 0 := by
  rw [Real.closedBall_eq_Icc, mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht|ht
  · have he : ramp r h =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show t < r by linarith)] with u hu using low hh (le_of_lt hu)
    rw [he.deriv_eq, deriv_const]
  · have he : ramp r h =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [lt_mem_nhds ht] with u hu using high hh (le_of_lt hu)
    rw [he.deriv_eq, deriv_const]

private lemma mass (r : ℝ) (hh : 0 < h) :
    (∫ t in closedBall r h, deriv (ramp r h) t) = 1 := by
  rw [Real.closedBall_eq_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show r-h ≤ r+h by linarith),
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (smooth r h).differentiable (by simp) t)
      (((smooth r h).continuous_deriv le_rfl).intervalIntegrable _ _),
    high hh le_rfl, low hh (sub_le_self _ hh.le), sub_zero]

private lemma bound : ∃ C : ℝ, ∀ r h : ℝ, 0 < h → ∀ t ∈ closedBall r h,
    ‖deriv (ramp r h) t‖ ≤ C / h := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨C, fun r h hh t ht => ?_⟩
  rw [Real.closedBall_eq_Icc, mem_Icc] at ht
  have hm : (t-r)/h ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hh).mpr (by linarith), (div_le_iff₀ hh).mpr (by linarith)⟩
  have hd := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((t-r)/h)).hasDerivAt.comp t (((hasDerivAt_id' t).sub_const r).div_const h)
  unfold ramp
  rw [show (fun x => smoothTransition ((x-r)/h)) = smoothTransition ∘ (fun x => (x-r)/h)
    from rfl, hd.deriv, norm_mul, norm_div, norm_one, Real.norm_of_nonneg hh.le, mul_one_div]
  exact div_le_div_of_nonneg_right (hC _ hm) hh.le

private lemma converge {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {δ : ℕ → ℝ} (hp : ∀ j, 0 < δ j) (hd : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ r : ℝ ∂volume, Tendsto (fun j =>
      ∫ t in closedBall r (δ j), deriv (ramp r (δ j)) t * f t) atTop (𝓝 (f r)) := by
  obtain ⟨C,hC⟩ := bound
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with r hr
  have ha := hr (fun _ => r) δ (tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall hp⟩) (Eventually.of_forall fun j => mem_closedBall_self
      (by simpa using (hp j).le))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun j => norm_nonneg _) ?_ (show Tendsto _ _ (𝓝 (0 : ℝ)) by
    simpa only [mul_zero] using ha.const_mul (2*C))
  intro j
  have hh := hp j
  let B := closedBall r (δ j)
  let k := deriv (ramp r (δ j))
  have hc : IsCompact B := isCompact_closedBall _ _
  have hk : Continuous k := (smooth r (δ j)).continuous_deriv le_rfl
  have hi := hf.integrableOn_isCompact hc
  have hi' : IntegrableOn (fun t => k t * f t) B volume :=
    IntegrableOn.continuousOn_mul hk.continuousOn hi hc
  have he : (∫ t in B, k t * f r) = f r := by
    rw [integral_mul_const, mass r hh, one_mul]
  change ‖(∫ t in B, k t * f t) - f r‖ ≤
    2*C * (⨍ t in B, ‖f t - f r‖)
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← integral_sub hi' ((hk.continuousOn.integrableOn_compact hc).mul_const (f r))]
  have herr : Integrable (fun t => ‖f t - f r‖) (volume.restrict B) :=
    (hi.sub (integrableOn_const (measure_closedBall_lt_top.ne))).norm
  refine le_trans (norm_integral_le_of_norm_le (herr.const_mul (C / δ j)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_closedBall] with t ht
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC r _ hh t ht) (norm_nonneg _)
  · rw [integral_const_mul, setAverage_eq, Real.volume_real_closedBall hh.le, smul_eq_mul]
    exact le_of_eq (by field_simp)

private def cutoff {m : ℕ} (z : E (m+1)) (r h : ℝ) (x : E (m+1)) :=
  1 - ramp r h (dist x z)

private lemma regular {m : ℕ} (z : E (m+1)) (hr : 0 < r) (hh : 0 < h) :
    ContDiff ℝ 1 (cutoff z r h) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = z
  · subst x
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds z hr] with y hy
    simp [cutoff, low hh (mem_ball.mp hy).le]
  · exact contDiffAt_const.sub ((smooth r h).contDiffAt.comp x
      (contDiffAt_id.dist ℝ contDiffAt_const hx))

private lemma gradient {m : ℕ} {x z : E (m+1)} (hx : x ≠ z) (r : ℝ) (hh : 0 < h) :
    ‖fderiv ℝ (cutoff z r h) x‖ = deriv (ramp r h) (dist x z) := by
  have hd : DifferentiableAt ℝ (fun y => ‖y‖) (x-z) :=
    differentiableAt_id.norm ℝ (sub_ne_zero.mpr hx)
  let D := fderiv ℝ (fun y : E (m+1) => ‖y‖) (x-z)
  have hd' : HasFDerivAt (fun y => dist y z) D x := by
    simpa [dist_eq_norm, D, Function.comp_def] using
      hd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  have hg : HasFDerivAt (cutoff z r h) (-(deriv (ramp r h) (dist x z) • D)) x :=
    (((smooth r h).differentiable (by simp) (dist x z)).hasDerivAt.comp_hasFDerivAt_of_eq x hd' rfl).const_sub 1
  rw [hg.fderiv, norm_neg, norm_smul, Real.norm_of_nonneg (positive r hh _),
    show ‖D‖ = 1 from norm_fderiv_norm hd, mul_one]

private lemma convertIntegral {S : ℝ → ℝ≥0∞} (hfin : ∀ᵐ t ∂volume, S t < ∞)
    (hi : LocallyIntegrable (fun t => (S t).toReal) volume) (r : ℝ) (hh : 0 < h) :
    ENNReal.ofReal (∫ t in closedBall r h, deriv (ramp r h) t * (S t).toReal) =
      ∫⁻ t, ENNReal.ofReal (deriv (ramp r h) t) * S t := by
  have hc := isCompact_closedBall r h
  have hs : ∀ t ∉ closedBall r h, deriv (ramp r h) t * (S t).toReal = 0 :=
    fun t ht => by rw [outside hh ht, zero_mul]
  have hg := IntegrableOn.continuousOn_mul
    ((smooth r h).continuous_deriv le_rfl).continuousOn (hi.integrableOn_isCompact hc) hc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ofReal_integral_eq_lintegral_ofReal (hg.integrable_of_forall_notMem_eq_zero hs)
      (Eventually.of_forall fun t => mul_nonneg (positive r hh t) ENNReal.toReal_nonneg)]
  apply lintegral_congr_ae
  filter_upwards [hfin] with t ht
  rw [ENNReal.ofReal_mul (positive r hh t), ENNReal.ofReal_toReal ht.ne]

end A056.BallGlueCutoffs
namespace A056
open BallGlueCutoffs

theorem ballGlueCutoffs : BallGlueCutoffsSpec.statement := by
  intro m s G hs hG z
  obtain ⟨_,hfin,hi,hw⟩ := ballGlueCoarea hs hG z
  obtain ⟨δ,_,hp,hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  filter_upwards [hfin, converge hi hp hd] with r hr ht
  intro hr'
  refine ⟨hr, δ, fun j => cutoff z r (δ j), hp, hd, ?_, ?_⟩
  · intro j
    refine ⟨regular z hr' (hp j), fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact ⟨sub_nonneg.mpr (smoothTransition.le_one _),
        sub_le_self _ (smoothTransition.nonneg _)⟩
    · simp [cutoff, low (hp j) (mem_closedBall.mp hx)]
    · simp [cutoff, high (hp j) (le_of_not_gt (mt mem_ball.mpr hx))]
  · have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hr.ne] at hl
    apply hl.congr'
    refine Eventually.of_forall fun j => ?_
    simp only [Function.comp_apply]
    rw [convertIntegral hfin hi r (hp j), ← hw _
      (((smooth r (δ j)).continuous_deriv le_rfl).measurable.ennreal_ofReal)]
    apply lintegral_congr_ae
    filter_upwards [(euclideanVolume (m+1)).ae_ne z] with x hx
    rw [gradient hx r (hp j)]

end A056

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HalfGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin

noncomputable section
open Filter D12Complex.OrderDivisorDefinitions
open scoped Topology
namespace FourVolumeAnalysis.AN04.HalfGrowth

private theorem normSeries (z : ℂ) :
    HasSum (fun n : ℕ => ‖(-1 : ℂ)^n * z^n / (2*n).factorial‖)
      (Real.cosh (Real.sqrt ‖z‖)) := by
  simpa [norm_div, norm_mul, norm_pow, pow_mul, Real.sq_sqrt (norm_nonneg z)]
    using Real.hasSum_cosh (Real.sqrt ‖z‖)

theorem series (z : ℂ) :
    HasSum (fun n : ℕ => (-1 : ℂ)^n * z^n / (2*n).factorial) (F z) :=
  (normSeries z).summable.of_norm.hasSum

theorem square (w : ℂ) : F (w^2) = Complex.cos w := by
  apply (series _).unique
  simpa only [pow_mul] using Complex.hasSum_cos w

open FormalMultilinearSeries in
theorem entire : Differentiable ℂ F := by
  let c := fun n : ℕ => (-1 : ℂ)^n / (2*n).factorial
  let p := ofScalars ℂ c
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    simp only [p, ofScalars_norm]
    simpa [c, norm_div, norm_mul, norm_pow, div_eq_inv_mul] using
      (normSeries (r : ℝ)).summable
  have he : F = p.sum := by
    funext z
    change F z = ofScalarsSum c z
    simp [F, ofScalars_sum_eq, c, div_mul_eq_mul_div]
  rw [he]
  intro z
  exact ((p.hasFPowerSeriesOnBall (by simp [hr])).analyticAt_of_mem
    (y := z) (by simp [hr])).differentiableAt

theorem maximum (r : ℝ) (hr : 0 ≤ r) :
    F (-(r : ℂ)) = (Real.cosh (Real.sqrt r) : ℂ) ∧
    maximumModulus F r = Real.cosh (Real.sqrt r) := by
  have h : F (-(r : ℂ)) = (Real.cosh (Real.sqrt r) : ℂ) := by
    have e : ((Real.sqrt r : ℂ) * Complex.I)^2 = -(r : ℂ) := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr, mul_neg_one]
    rw [← e, square, Complex.cos_mul_I, Complex.ofReal_cosh]
  refine ⟨h, ?_⟩
  have hm : Real.cosh (Real.sqrt r) ∈ (fun z => ‖F z‖) '' Metric.sphere (0 : ℂ) r :=
    ⟨-(r : ℂ), by simp [abs_of_nonneg hr], by simp only [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]⟩
  apply IsGreatest.csSup_eq
  refine ⟨hm, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have ez : ‖z‖ = r := by simpa using hz
  rw [← ez, ← (normSeries z).tsum_eq]
  exact norm_tsum_le_tsum_norm (normSeries z).summable

open Real in
private theorem bounds (x : ℝ) (hx : 1 ≤ x) (h2 : 2 * log 2 ≤ x) :
    x / 2 ≤ log (max (exp 1) (cosh x)) ∧ log (max (exp 1) (cosh x)) ≤ x := by
  constructor
  · calc
      x / 2 ≤ x - log 2 := by linarith
      _ = log (exp x / 2) := by rw [log_div (exp_pos _).ne' (by norm_num), log_exp]
      _ ≤ _ := by
        apply log_le_log (by positivity)
        apply le_trans _ (le_max_right _ _)
        rw [cosh_eq]
        linarith [exp_pos (-x)]
  · refine le_trans (log_le_log (lt_of_lt_of_le (exp_pos 1) (le_max_left _ _))
      (show max (exp 1) (cosh x) ≤ exp x from ?_)) (log_exp x).le
    apply max_le (exp_le_exp.mpr hx)
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (show -x ≤ x by linarith)]

open Real in
private theorem growth :
    Tendsto (growthQuotient F) atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun r : ℝ => log 2 / log r) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa using (tendsto_const_nhds (x := log 2)).mul
      (tendsto_inv_atTop_zero.comp tendsto_log_atTop)
  have hl : Tendsto (fun r : ℝ => 1 / 2 - log 2 / log r) atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub h0
  have hb : ∀ᶠ r : ℝ in atTop, 1 / 2 - log 2 / log r ≤ growthQuotient F r ∧
      growthQuotient F r ≤ 1 / 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop 1), tendsto_sqrt_atTop.eventually
      (eventually_ge_atTop (2 * log 2))] with r hr hs ht
    have hp : 0 < r := by linarith
    have hd := log_pos hr
    have h := bounds (√r) hs ht
    change 1 / 2 - log 2 / log r ≤ log (log (max (exp 1) (maximumModulus F r))) / log r ∧
      log (log (max (exp 1) (maximumModulus F r))) / log r ≤ 1 / 2
    rw [(maximum r hp.le).2]
    have ha := log_le_log (by positivity) h.1
    rw [log_div (by positivity) (by norm_num), log_sqrt hp.le] at ha
    have hu := log_le_log (lt_of_lt_of_le (by positivity) h.1) h.2
    rw [log_sqrt hp.le] at hu
    constructor
    · rw [le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
      linarith
    · rw [div_le_iff₀ hd]
      linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem halfOrder : ∃ f : NonzeroEntireFunction,
    f.toFun = F ∧ order f = ENNReal.ofReal (1 / 2) := by
  have hz : F 0 = 1 := by simpa using square 0
  refine ⟨⟨F, ⟨isOpen_univ, fun z _ => entire z⟩, 0, by simp [hz]⟩, rfl, ?_⟩
  exact (ENNReal.tendsto_ofReal growth).limsup_eq

end FourVolumeAnalysis.AN04.HalfGrowth

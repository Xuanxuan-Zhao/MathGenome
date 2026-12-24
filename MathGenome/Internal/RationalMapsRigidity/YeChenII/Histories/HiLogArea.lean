import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLogArea
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ConformalArea
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal Function

namespace YeChenII

private abbrev U := DiskSpec.unitDisk

private theorem mem_unit {z : ℂ} : z ∈ U ↔ ‖z‖ < 1 := mem_ball_zero_iff

private theorem zero_unit : (0 : ℂ) ∈ U := mem_unit.mpr (by simp)

private theorem unit_domain : DiskSpec.IsDomain U :=
  ⟨⟨0, zero_unit⟩, isOpen_ball, (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected⟩

private theorem branch_injective {g L : ℂ → ℂ} {y : ℂ} (hg : InjOn g U)
    (hL : ∀ z ∈ U, Complex.exp (L z) = g z - y) : InjOn L U := by
  intro z hz w hw h
  apply hg hz hw
  exact sub_left_injective ((hL z hz).symm.trans ((congrArg Complex.exp h).trans (hL w hw)))

theorem existsLogBranch : HiLogAreaSpec.existsLogBranch_type := by
  intro g y hg hy
  have hc : ContractibleSpace U := (convex_ball (0 : ℂ) (1 : ℝ)).contractibleSpace ⟨0, zero_unit⟩
  have hs : IsSimplyConnected U := by
    change SimplyConnectedSpace U
    infer_instance
  obtain ⟨L, hL, hexp⟩ := (simply_connected_planar_calculus U unit_domain hs).2.1
    (fun z => g z - y) ⟨isOpen_ball, fun z hz => (hg.1.2 z hz).sub_const y⟩
    (fun z hz h => hy ⟨z, hz, sub_eq_zero.mp h⟩)
  exact ⟨L, ⟨hL, branch_injective hg.2 hexp⟩, hexp⟩

private theorem univalent_growth_upper {g : ℂ → ℂ} (hg : DiskSpec.UnivalentOn U g) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z ∈ U, ‖g z‖ ≤ A / (1 - ‖z‖) ^ 2 := by
  have hd : deriv g 0 ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      _ _ unit_domain hg.1 hg.2 _ zero_unit
  let f : ℂ → ℂ := fun z => (g z - g 0) / deriv g 0
  have hf : NormalizedUnivalent f := by
    refine ⟨⟨⟨isOpen_ball, fun z hz => ((hg.1.2 z hz).sub_const _).div_const _⟩,
      ?_⟩, by simp [f], ?_⟩
    · intro z hz w hw h
      exact hg.2 hz hw (sub_left_injective ((div_left_inj' hd).mp h))
    · rw [show deriv f 0 = deriv g 0 / deriv g 0 from
        (((hg.1.2 0 zero_unit).hasDerivAt.sub_const (g 0)).div_const (deriv g 0)).deriv,
        div_self hd]
  refine ⟨1 + ‖g 0‖ + ‖deriv g 0‖, by linarith [norm_nonneg (g 0), norm_nonneg (deriv g 0)], ?_⟩
  intro z hz
  have hr := mem_unit.mp hz
  have hb : 0 < (1 - ‖z‖) ^ 2 := by positivity
  have hb' : (1 - ‖z‖) ^ 2 ≤ 1 := by
    nlinarith only [norm_nonneg z, hr, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hr.le)]
  have hgrowth := (koebeGrowth f hf z hz).2
  rw [show ‖f z‖ = ‖g z - g 0‖ / ‖deriv g 0‖ from norm_div ..] at hgrowth
  have h := (div_le_div_iff₀ (norm_pos_iff.mpr hd) hb).mp hgrowth
  apply (le_div_iff₀ hb).mpr
  have htri : ‖g z‖ ≤ ‖g z - g 0‖ + ‖g 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (g z - g 0) (g 0)
  nlinarith only [mul_le_mul_of_nonneg_right htri hb.le, h,
    mul_le_mul_of_nonneg_left hr.le (norm_nonneg (deriv g 0)),
    mul_le_mul_of_nonneg_left hb' (norm_nonneg (g 0))]

private theorem branch_real_bounds {g L : ℂ → ℂ} {y : ℂ} (hg : DiskSpec.UnivalentOn U g)
    (hy : y ∉ g '' U) (hL : ∀ z ∈ U, Complex.exp (L z) = g z - y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ z ∈ U,
      -a - 2 * Real.log (1 / (1 - ‖z‖)) ≤ (L z).re ∧
      (L z).re ≤ b + 2 * Real.log (1 / (1 - ‖z‖)) := by
  have hn : ∀ z ∈ U, g z - y ≠ 0 := fun z hz h => hy ⟨z, hz, sub_eq_zero.mp h⟩
  have h₁ : DiskSpec.UnivalentOn U (fun z => g z - y) :=
    ⟨⟨isOpen_ball, fun z hz => (hg.1.2 z hz).sub_const y⟩,
      fun _ hz _ hw h => hg.2 hz hw (sub_left_injective h)⟩
  have h₂ : DiskSpec.UnivalentOn U (fun z => (g z - y)⁻¹) :=
    ⟨⟨isOpen_ball, fun z hz => (h₁.1.2 z hz).inv (hn z hz)⟩,
      fun _ hz _ hw h => h₁.2 hz hw (inv_injective h)⟩
  obtain ⟨B, hB, hupper⟩ := univalent_growth_upper h₁
  obtain ⟨A, hA, hlower⟩ := univalent_growth_upper h₂
  refine ⟨Real.log A, Real.log B, Real.log_nonneg hA, Real.log_nonneg hB, ?_⟩
  intro z hz
  have hp : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_unit.mp hz)
  have he : ‖g z - y‖ = Real.exp (L z).re := by rw [← hL z hz, Complex.norm_exp]
  have log_div_sq (K : ℝ) (hK : 0 < K) :
      Real.log (K / (1 - ‖z‖) ^ 2) =
        Real.log K + 2 * Real.log (1 / (1 - ‖z‖)) := by
    rw [Real.log_div hK.ne' (pow_ne_zero 2 hp.ne'), Real.log_pow,
      Real.log_div one_ne_zero hp.ne', Real.log_one]
    push_cast
    ring
  have hu := hupper z hz
  change ‖g z - y‖ ≤ _ at hu
  rw [he] at hu
  have hl := hlower z hz
  change ‖(g z - y)⁻¹‖ ≤ _ at hl
  rw [norm_inv, he, ← Real.exp_neg] at hl
  have H₁ := Real.log_le_log (Real.exp_pos _) hu
  have H₂ := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp, log_div_sq B (by linarith)] at H₁
  rw [Real.log_exp, log_div_sq A (by linarith)] at H₂
  exact ⟨by linarith, H₁⟩


private theorem strip_area {s : Set ℂ} (hs : MeasurableSet s)
    (hi : InjOn Complex.exp s) {a b : ℝ} (hb : a ≤ b)
    (hstrip : ∀ z ∈ s, z.re ∈ Icc a b) :
    (volume : Measure ℂ) s ≤ ENNReal.ofReal ((b - a) * (2 * Real.pi)) := by
  let p : ℝ := 2 * Real.pi
  have hp : 0 < p := mul_pos two_pos Real.pi_pos
  let shift (n : ℤ) : ℂ := n * (2 * Real.pi * Complex.I)
  have hshift (n : ℤ) : (shift n).re = 0 ∧ (shift n).im = (n : ℝ) * p := by
    simp [shift, p, Complex.mul_re, Complex.mul_im, mul_assoc]
  let R : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Icc a b ×ˢ Ico 0 p)
  have hR : MeasurableSet R :=
    (measurableSet_Icc.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable
  let T (n : ℤ) : Set ℂ := (fun z => shift n + z) ⁻¹' s ∩ R
  have hT (n : ℤ) : MeasurableSet (T n) := (hs.preimage (by fun_prop)).inter hR
  have hdis : Pairwise (Disjoint on T) := by
    intro n m hnm
    refine disjoint_left.mpr fun z hn hm => hnm ?_
    have he : Complex.exp (shift n + z) = Complex.exp (shift m + z) := by
      rw [add_comm (shift n), add_comm (shift m)]
      exact (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, rfl⟩).trans
        (Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, rfl⟩).symm
    have h := add_right_cancel (hi hn.1 hm.1 he)
    have h' : (n : ℝ) * p = (m : ℝ) * p := by rw [← (hshift n).2, ← (hshift m).2, h]
    exact_mod_cast mul_right_cancel₀ hp.ne' h'
  let Q (n : ℤ) : Set ℂ := (fun z => -shift n + z) ⁻¹' T n
  have hcover : s ⊆ ⋃ n, Q n := by
    intro z hz
    let n := ⌊z.im / p⌋
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change shift n + (-shift n + z) ∈ s ∧
      ((-shift n + z).re ∈ Icc a b ∧ (-shift n + z).im ∈ Ico 0 p)
    refine ⟨by simpa, ?_, ?_⟩
    · simpa [Complex.add_re, Complex.neg_re, (hshift n).1] using hstrip z hz
    · simp only [neg_add_eq_sub, Complex.sub_im, (hshift n).2, mem_Ico]
      exact ⟨Int.sub_floor_div_mul_nonneg z.im hp, Int.sub_floor_div_mul_lt z.im hp⟩
  calc
    (volume : Measure ℂ) s ≤ (volume : Measure ℂ) (⋃ n, Q n) := measure_mono hcover
    _ ≤ ∑' n, (volume : Measure ℂ) (Q n) := measure_iUnion_le Q
    _ = ∑' n, (volume : Measure ℂ) (T n) := by simp [Q, measure_preimage_add]
    _ = (volume : Measure ℂ) (⋃ n, T n) := (measure_iUnion hdis hT).symm
    _ ≤ (volume : Measure ℂ) R := measure_mono (iUnion_subset fun _ => inter_subset_right)
    _ = _ := by
      rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Ico).nullMeasurableSet]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico, sub_zero,
        ENNReal.ofReal_mul (sub_nonneg.mpr hb)]

theorem logBranchAreaBound : HiLogAreaSpec.logBranchAreaBound_type := by
  intro g L y hg hy hL hexp
  obtain ⟨a, b, ha, hb, hab⟩ := branch_real_bounds hg hy hexp
  refine ⟨(a + b + 4) * (2 * Real.pi), by positivity, ?_⟩
  intro t ht
  let m := Real.log (1 / (1 - t))
  have hm : 0 ≤ m := Real.log_nonneg ((le_div_iff₀ (sub_pos.mpr ht.2)).mpr (by linarith [ht.1]))
  have hsub : DiskSpec.disk (0 : ℂ) t ⊆ U := ball_subset_ball ht.2.le
  have hinj : InjOn L U := branch_injective hg.2 hexp
  have himage : IsOpen (L '' DiskSpec.disk 0 t) := by
    have hd : DifferentiableOn ℂ L U := fun z hz => (hL.2 z hz).differentiableWithinAt
    have han : AnalyticOnNhd ℂ L U := hd.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected with hc | ho
    · obtain ⟨c, hc⟩ := hc
      have hh : (1 / 2 : ℂ) ∈ U := mem_unit.mpr (by
        rw [norm_div]; simp; norm_num)
      have he := hinj zero_unit hh ((hc 0 zero_unit).trans (hc _ hh).symm)
      norm_num at he
    · exact ho _ hsub isOpen_ball
  have hstrip : ∀ w ∈ L '' DiskSpec.disk 0 t, w.re ∈ Icc (-a - 2 * m) (b + 2 * m) := by
    rintro w ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < t := mem_ball_zero_iff.mp hz
    have hlog : Real.log (1 / (1 - ‖z‖)) ≤ m := by
      exact Real.log_le_log (one_div_pos.mpr (sub_pos.mpr (hz'.trans ht.2)))
        (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr ht.2) (by linarith))
    obtain ⟨hl, hu⟩ := hab z (hsub hz)
    exact ⟨by linarith, by linarith⟩
  have he : InjOn Complex.exp (L '' DiskSpec.disk 0 t) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hexp z (hsub hz), hexp w (hsub hw)] at h
    exact congrArg L (hg.2 (hsub hz) (hsub hw) (sub_left_injective h))
  refine (strip_area himage.measurableSet he (by linarith) hstrip).trans (ENNReal.ofReal_le_ofReal ?_)
  change _ ≤ (a + b + 4) * (2 * Real.pi) * (1 + m)
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 2 * Real.pi)
  nlinarith only [ha, hb, hm, mul_nonneg (show 0 ≤ a + b by linarith) hm]


private def layerWeight (t : ℝ) : ℝ := 1 / (2 * Real.sqrt (1 - t))

private theorem layerWeight_rpow {t : ℝ} (ht : t < 1) :
    layerWeight t = (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ) := by
  rw [layerWeight, Real.sqrt_eq_rpow, Real.rpow_neg (sub_nonneg.mpr ht.le)]
  ring

private theorem intervalIntegrable_power_sub {r a : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ r) volume a 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - a) hr).comp_sub_left 1
  simpa using h.symm

private theorem layerWeight_integral {a : ℝ} (ha : a < 1) :
    (∫⁻ t in Ioo a 1, ENNReal.ofReal (layerWeight t)) = ENNReal.ofReal (Real.sqrt (1 - a)) := by
  let q : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ)
  have hq : IntervalIntegrable q volume a 1 :=
    (intervalIntegrable_power_sub (by norm_num)).const_mul _
  rw [setLIntegral_congr_fun measurableSet_Ioo
    (g := fun t => ENNReal.ofReal (q t)) (fun t ht => congrArg ENNReal.ofReal (layerWeight_rpow ht.2))]
  have hqi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hq
  rw [← ofReal_integral_eq_lintegral_ofReal hqi]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le]
    change (∫ t in a..1, (1 / 2 : ℝ) * (1 - t) ^ (-(1 / 2) : ℝ)) = _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) 1, sub_self, integral_rpow (Or.inl (by norm_num))]
    rw [Real.sqrt_eq_rpow]
    norm_num
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)

private theorem finite_layer_majorant {C : ℝ} (hC : 0 < C) :
    (∫⁻ t in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (C * (1 + Real.log (1 / (1 - t)))) *
        ENNReal.ofReal (layerWeight t)) < ∞ := by
  let F : ℝ → ℝ := fun t => (5 * C / 2) * (1 - t) ^ (-(3 / 4) : ℝ)
  have hF : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegrable_power_sub (by norm_num)).const_mul _)
  have hfinite : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F t)) < ∞ :=
    (lintegral_ofReal_le_lintegral_enorm F).trans_lt hF.2
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfinite
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  let x : ℝ := 1 - t
  have hx : 0 < x := sub_pos.mpr ht.2
  have hx' : x ≤ 1 := by dsimp [x]; linarith [ht.1]
  have hw : 0 ≤ layerWeight t := by unfold layerWeight; positivity
  have hlog := Real.log_le_rpow_div (x := 1 / x) (ε := 1 / 4) (by positivity) (by norm_num)
  rw [one_div, ← Real.rpow_neg_eq_inv_rpow] at hlog
  have hpow : 1 ≤ x ^ (-(1 / 4) : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx hx' (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
  rw [← ENNReal.ofReal_mul' hw]
  apply ENNReal.ofReal_le_ofReal
  calc
    C * (1 + Real.log (1 / (1 - t))) * layerWeight t
        ≤ (C * (5 * x ^ (-(1 / 4) : ℝ))) * layerWeight t := by
      gcongr
      change 1 + Real.log (1 / x) ≤ _
      rw [one_div]
      linarith
    _ = F t := by
      rw [layerWeight_rpow ht.2]
      change C * (5 * x ^ (-(1 / 4) : ℝ)) * (1 / 2 * x ^ (-(1 / 2) : ℝ)) = _
      rw [show F t = (5 * C / 2) * (x ^ (-(1 / 4) : ℝ) * x ^ (-(1 / 2) : ℝ)) by
        rw [← Real.rpow_add hx]
        norm_num [F, x]]
      ring


private theorem layer_identity {L : ℂ → ℂ} (hL : DiskSpec.HolomorphicOn U L)
    (hInj : InjOn L U) :
    (∫⁻ z in U, ENNReal.ofReal (‖deriv L z‖ ^ 2 * Real.sqrt (1 - ‖z‖))) =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        (volume : Measure ℂ) (L '' DiskSpec.disk 0 t) * ENNReal.ofReal (layerWeight t) := by
  classical
  let J : ℂ → ℝ≥0∞ := U.indicator (fun z => ENNReal.ofReal (‖deriv L z‖ ^ 2))
  let W : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (layerWeight t)
  let K : ℂ → ℝ → ℝ≥0∞ := fun z t => if ‖z‖ < t then J z * W t else 0
  have hU : MeasurableSet U := isOpen_ball.measurableSet
  have hI : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hJ (z : ℂ) (hz : z ∈ U) : J z = ENNReal.ofReal (‖deriv L z‖ ^ 2) :=
    indicator_of_mem hz _
  have hd : DifferentiableOn ℂ L U := fun z hz => (hL.2 z hz).differentiableWithinAt
  have hdc : ContinuousOn (deriv L) U := (hd.deriv isOpen_ball).continuousOn
  have hmJ : Measurable J := by
    change Measurable (U.piecewise (fun z => ENNReal.ofReal (‖deriv L z‖ ^ 2)) (fun _ => 0))
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hdc.norm.pow 2)).measurable_piecewise continuousOn_const hU
  have hmW : Measurable W := by
    unfold W layerWeight
    fun_prop
  have hmK : Measurable (Function.uncurry K) := by
    exact Measurable.piecewise (measurableSet_lt measurable_fst.norm measurable_snd)
      ((hmJ.comp measurable_fst).mul (hmW.comp measurable_snd)) measurable_const
  calc
    _ = ∫⁻ z in U, ∫⁻ t in Ioo (0 : ℝ) 1, K z t := by
      apply setLIntegral_congr_fun hU
      intro z hz
      have hz' := mem_unit.mp hz
      have hcut : Ioi ‖z‖ ∩ Ioo (0 : ℝ) 1 = Ioo ‖z‖ 1 := by
        ext t
        simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, (norm_nonneg z).trans_lt h.1, h.2⟩
      change _ = ∫⁻ t in Ioo (0 : ℝ) 1, (Ioi ‖z‖).indicator (fun t => J z * W t) t
      rw [setLIntegral_indicator measurableSet_Ioi, hcut, lintegral_const_mul _ hmW]
      rw [show (∫⁻ t in Ioo ‖z‖ 1, W t) = _ from layerWeight_integral hz', hJ z hz]
      exact ENNReal.ofReal_mul (sq_nonneg (‖deriv L z‖))
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z in U, K z t :=
      lintegral_lintegral_swap hmK.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun hI
      intro t ht
      have hsub : DiskSpec.disk (0 : ℂ) t ⊆ U := ball_subset_ball ht.2.le
      have hball : MeasurableSet (DiskSpec.disk (0 : ℂ) t) := isOpen_ball.measurableSet
      have hslice : (fun z => K z t) = (DiskSpec.disk (0 : ℂ) t).indicator (fun z => J z * W t) := by
        funext z
        simp only [K, indicator, DiskSpec.disk, mem_ball_zero_iff]
      change (∫⁻ z in U, K z t) = (volume : Measure ℂ) (L '' DiskSpec.disk 0 t) * W t
      rw [hslice, setLIntegral_indicator hball, inter_eq_left.mpr hsub,
        lintegral_mul_const _ hmJ]
      congr 1
      rw [D12Complex.ConformalArea.area U _ L hL hInj hball.nullMeasurableSet hsub]
      exact setLIntegral_congr_fun hball fun z hz => hJ z (hsub hz)

theorem logBranchEnergy : HiLogAreaSpec.logBranchEnergy_type := by
  intro g L y hg hy hL hexp
  have hid := layer_identity hL (branch_injective hg.2 hexp)
  refine ⟨hid, ?_⟩
  change (∫⁻ z in U, ENNReal.ofReal (‖deriv L z‖ ^ 2 * Real.sqrt (1 - ‖z‖))) < ∞
  rw [hid]
  obtain ⟨C, hC, hb⟩ := logBranchAreaBound g L y hg hy hL hexp
  refine (lintegral_mono_ae ?_).trans_lt (finite_layer_majorant hC)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_le_mul' (hb t ht) le_rfl

end YeChenII

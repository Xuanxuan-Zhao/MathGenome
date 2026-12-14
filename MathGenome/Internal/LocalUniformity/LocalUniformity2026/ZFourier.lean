import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFourier
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Weak
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBessel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZZeta
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace LocalUniformity.Eisenstein.ZFourier

open ZFourierSpec ZSeriesSpec ZContinuationSpec ZHeightTestSpec
open BesselSpec (logKernel)
open CuspSpec (elementNorm)
open Classical

noncomputable section

open private K_eq_integral integral_hasDerivAt_order
  majorant majorant_integrable norm_le_majorant
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBessel

def gaussSum : gaussSumType := ZFourierSpec.gaussSum

def dirichletSeries : dirichletSeriesType := ZFourierSpec.dirichletSeries

def deletedSeries : deletedSeriesType := ZFourierSpec.deletedSeries

private theorem embedding_ne_zero {h : Integer} (hh : h ≠ 0) : embedding h ≠ 0 :=
  fun hz => hh (Eisenstein.embedding_injective (hz.trans (map_zero _).symm))

private theorem elementNorm_pos {h : Integer} (hh : h ≠ 0) : 0 < elementNorm h :=
  pow_pos (norm_pos_iff.mpr (embedding_ne_zero hh)) _

private theorem argumentScale_pos {h : Integer} (hh : h ≠ 0) :
    0 < 4 * Real.pi * ‖embedding h / lambda‖ := by
  have hl : lambda ≠ 0 := by
    intro hz
    have he := congrArg Complex.im hz
    simp [lambda, Complex.mul_im, Eisenstein.omega_coordinates.2, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)] at he
  have hn : 0 < ‖embedding h / lambda‖ := norm_pos_iff.mpr (div_ne_zero (embedding_ne_zero hh) hl)
  positivity

private theorem domain_open : IsOpen continuationDomain :=
  isOpen_lt continuous_const Complex.continuous_re

private def spectralFactor (h : Integer) (s : ℂ) : ℂ :=
  BesselSpec.B s * (elementNorm h : ℂ) ^ ((s - 1) / 2)

private theorem spectralFactor_differentiable {h : Integer} (hh : h ≠ 0) {s : ℂ}
    (hs : s ∈ continuationDomain) : DifferentiableAt ℂ (spectralFactor h) s := by
  have hs' : 0 < s.re := (by norm_num : (0 : ℝ) < 7 / 6).trans hs
  have hpol : ∀ n : ℕ, s ≠ -↑n := by
    intro n he
    have hle : 0 ≤ (n : ℝ) := by positivity
    rw [he, Complex.neg_re, Complex.natCast_re] at hs'
    linarith
  have hG := Complex.differentiableAt_Gamma s hpol
  have hGn := Complex.Gamma_ne_zero hpol
  have hsq := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hb := Complex.ofReal_ne_zero.mpr (show 0 < 2 * Real.pi / Real.sqrt 3 by positivity).ne'
  have hh' := Complex.ofReal_ne_zero.mpr (elementNorm_pos hh).ne'
  unfold spectralFactor BesselSpec.B
  simp_rw [Complex.cpow_def_of_ne_zero hb, Complex.cpow_def_of_ne_zero hh']
  refine ((differentiableAt_const _).div ((differentiableAt_const _).mul hG)
    (mul_ne_zero hsq hGn)).mul ?_ |>.mul ?_
  · fun_prop
  · fun_prop

private theorem measurable_integrated_kernel (m : ℕ) (w : ℂ) (k : ℝ) :
    StronglyMeasurable (fun y : ℝ => ∫ u : ℝ, logKernel m 0 w (k * y) u) := by
  apply StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) (f := fun p : ℝ × ℝ => logKernel m 0 w (k * p.1) p.2)
  apply Continuous.stronglyMeasurable
  unfold logKernel
  fun_prop

private theorem norm_integrated_kernel_le (m : ℕ) {w : ℂ} {M a x : ℝ}
    (hM : |w.re| ≤ M) (ha : 0 < a) (hx : a ≤ x) :
    ‖∫ u : ℝ, logKernel m 0 w x u‖ ≤ ∫ u : ℝ, majorant m 0 M a u :=
  norm_integral_le_of_norm_le (majorant_integrable m 0 M ha)
    (Eventually.of_forall (norm_le_majorant m 0 hM ha hx))

private theorem height_kernel_differentiable {a b k : ℝ} (ha : 0 < a) (hk : 0 < k)
    {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Differentiable ℂ (fun s : ℂ => ∫ y in Icc a b,
      BesselSpec.K (s - 1) (k * y) * ((y : ℂ) * φ y)) := by
  classical
  simp_rw [K_eq_integral]
  intro s
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let F (m : ℕ) (v : ℂ) (y : ℝ) :=
    (∫ u : ℝ, logKernel m 0 (v - 1) (k * y) u) * ((y : ℂ) * φ y)
  have hmeas (m : ℕ) (v : ℂ) : AEStronglyMeasurable (F m v) μ :=
    ((measurable_integrated_kernel m (v - 1) k).mul
      ((Complex.continuous_ofReal.mul hφ).stronglyMeasurable)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun y => (y : ℂ) * φ y) (Complex.continuous_ofReal.mul hφ).continuousOn
  let M := ‖s - 1‖ + 1
  let bound (m : ℕ) := (∫ u : ℝ, majorant m 0 M (k * a) u) * max C 0
  have hM (v : ℂ) (hv : v ∈ ball s 1) : |(v - 1).re| ≤ M := by
    have hd : ‖v - s‖ < 1 := by simpa [dist_eq_norm] using hv
    have ht := norm_add_le (v - s) (s - 1)
    rw [sub_add_sub_cancel] at ht
    exact (Complex.abs_re_le_norm _).trans (ht.trans (by dsimp [M]; linarith))
  have hbound (m : ℕ) (v : ℂ) (hv : v ∈ ball s 1) (y : ℝ) (hy : y ∈ Icc a b) :
      ‖F m v y‖ ≤ bound m := by
    rw [show F m v y = _ from rfl, norm_mul]
    exact mul_le_mul (norm_integrated_kernel_le m (hM v hv) (mul_pos hk ha)
      (mul_le_mul_of_nonneg_left hy.1 hk.le)) ((hC y hy).trans (le_max_left _ _))
      (norm_nonneg _) ((norm_nonneg _).trans
        (norm_integrated_kernel_le m (hM v hv) (mul_pos hk ha)
          (mul_le_mul_of_nonneg_left hy.1 hk.le)))
  change DifferentiableAt ℂ (fun v => ∫ y, F 0 v y ∂μ) s
  apply HasDerivAt.differentiableAt
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => bound 1)
    (ball_mem_nhds s (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (hmeas 0))
    ((integrable_const (bound 0)).mono' (hmeas 0 s) ?_)
    (hmeas 1 s) ?_ (integrable_const (bound 1)) ?_).2
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    exact hbound 0 s (mem_ball_self (by norm_num)) y hy
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy v hv
    exact hbound 1 v hv y hy
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy v hv
    have h := integral_hasDerivAt_order 0 0 (v - 1) (mul_pos hk (ha.trans_le hy.1))
    simpa only [F, zero_add, mul_one, Function.comp_def, id_eq] using
      (h.comp v ((hasDerivAt_id v).sub_const 1)).mul_const ((y : ℂ) * φ y)

private theorem height_integral_analytic {h : Integer} (hh : h ≠ 0)
    {a b : ℝ} (ha : 0 < a) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    AnalyticOnNhd ℂ (heightIntegral a b φ h) continuationDomain := by
  let k := 4 * Real.pi * ‖embedding h / lambda‖
  have he : heightIntegral a b φ h = fun s =>
      spectralFactor h s * ∫ y in Icc a b, BesselSpec.K (s - 1) (k * y) * ((y : ℂ) * φ y) := by
    funext s
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by unfold transform spectralFactor k; ring
  rw [he]
  apply DifferentiableOn.analyticOnNhd _ domain_open
  intro s hs
  exact ((spectralFactor_differentiable hh hs).mul
    (height_kernel_differentiable ha (argumentScale_pos hh) hφ s)).differentiableWithinAt

private theorem transform_critical_pos {h : Integer} (hh : h ≠ 0) {y : ℝ} (hy : 0 < y) :
    0 < (transform h y criticalParameter).re ∧ (transform h y criticalParameter).im = 0 := by
  let x := 4 * Real.pi * ‖embedding h / lambda‖ * y
  have hx : 0 < x := mul_pos (argumentScale_pos hh) hy
  have hK := Bessel.positivity (1 / 3 : ℝ) x hx
  have hKarg : criticalParameter - 1 = ((1 / 3 : ℝ) : ℂ) := by
    norm_num [criticalParameter]
  have hpow : (criticalParameter - 1) / 2 = ((1 / 6 : ℝ) : ℂ) := by
    norm_num [criticalParameter]
  have hcrit : criticalParameter = ((4 / 3 : ℝ) : ℂ) := by norm_num [criticalParameter]
  have hKreal : BesselSpec.K (criticalParameter - 1) x =
      ((BesselSpec.K ((1 / 3 : ℝ) : ℂ) x).re : ℂ) := by
    rw [hKarg]
    exact Complex.ext rfl hK.2
  have hreal : transform h y criticalParameter =
      ((4 * Real.pi / (Real.sqrt 3 * Real.Gamma (4 / 3)) *
        (2 * Real.pi / Real.sqrt 3) ^ (1 / 3 : ℝ) *
        elementNorm h ^ (1 / 6 : ℝ) * y *
        (BesselSpec.K ((1 / 3 : ℝ) : ℂ) x).re : ℝ) : ℂ) := by
    change _ * BesselSpec.K (criticalParameter - 1) x = _
    rw [hKreal]
    unfold BesselSpec.B
    rw [hpow, hKarg, hcrit, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow (x := 2 * Real.pi / Real.sqrt 3) (by positivity),
      ← Complex.ofReal_cpow (elementNorm_pos hh).le]
    push_cast
    ring
  rw [hreal, Complex.ofReal_re, Complex.ofReal_im]
  have hg : 0 < Real.Gamma (4 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hn := elementNorm_pos hh
  have hp := hK.1
  exact ⟨by positivity, rfl⟩

private theorem transform_continuous_height {h : Integer} (hh : h ≠ 0) (s : ℂ) :
    ContinuousOn (fun y => transform h y s) (Ioi 0) := by
  have hk := argumentScale_pos hh
  unfold transform
  apply ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul _)
  exact ((Bessel.regularity.2.1 (s - 1)).continuousOn.comp
    (continuous_const.mul continuous_id).continuousOn
    (fun y (hy : 0 < y) => mul_pos hk hy))

theorem height_integral : heightIntegralStatement := by
  intro h hh a b ha hab
  refine ⟨fun φ hφ => height_integral_analytic hh ha hφ.1.continuous, ?_⟩
  let c := (a + b) / 2
  let β : ContDiffBump c :=
    ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let φ (y : ℝ) : ℂ := β y
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc₁ : β c = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
  have he : tsupport φ = tsupport (β : ℝ → ℝ) := by
    unfold tsupport
    congr 1
    exact Set.ext fun y => by simp [Function.mem_support, φ]
  have hφcont : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp β.contDiff
  refine ⟨φ, ⟨hφcont, (show IsCompact (tsupport φ) by rw [he]; exact β.hasCompactSupport), ?_⟩, ?_,
    fun y => ⟨β.nonneg, Complex.ofReal_im _⟩, ?_⟩
  · rw [he, β.tsupport_eq]
    intro y hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    change -( (b - a) / 4) ≤ y - c ∧ y - c ≤ (b - a) / 4 at hy
    dsimp [c] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro hz
    have hv := congrArg (fun f : ℝ → ℂ => (f c).re) hz
    simp [φ, hc₁] at hv
  let F (y : ℝ) := transform h y criticalParameter * φ y
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hF : ContinuousOn F (Icc a b) :=
    ((transform_continuous_height hh criticalParameter).mono
      (fun y hy => ha.trans_le hy.1)).mul hφcont.continuous.continuousOn
  have hFi : Integrable F μ := hF.integrableOn_compact isCompact_Icc
  have hpos (y : ℝ) (hy : y ∈ Icc a b) :
      0 ≤ (F y).re ∧ (F y).im = 0 := by
    have hty := transform_critical_pos hh (ha.trans_le hy.1)
    simp [F, φ, Complex.mul_re, Complex.mul_im, hty.2, mul_nonneg hty.1.le β.nonneg]
  have hre : (∫ y, F y ∂μ).re = ∫ y, (F y).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hFi).symm
  have him : (∫ y, F y ∂μ).im = ∫ y, (F y).im ∂μ :=
    (Complex.imCLM.integral_comp_comm hFi).symm
  change 0 < (∫ y, F y ∂μ).re ∧ (∫ y, F y ∂μ).im = 0
  rw [hre, him]
  constructor
  · apply (integral_pos_iff_support_of_nonneg_ae ?_ (Complex.reCLM.integrable_comp hFi)).2
    · have hsubset : ball c β.rOut ⊆ Function.support (fun y => (F y).re) := by
        intro y hy
        have hy' : y ∈ Ioo a b := by
          rw [mem_ball, Real.dist_eq, abs_lt] at hy
          change -((b - a) / 4) < y - c ∧ y - c < (b - a) / 4 at hy
          dsimp [c] at hy
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hty := transform_critical_pos hh (ha.trans hy'.1)
        exact (show 0 < (F y).re by
          simpa [F, φ, Complex.mul_re] using mul_pos hty.1 (β.pos_of_mem_ball hy)).ne'
      have hball : ball c β.rOut ⊆ Icc a b := by
        intro y hy
        rw [mem_ball, Real.dist_eq, abs_lt] at hy
        change -((b - a) / 4) < y - c ∧ y - c < (b - a) / 4 at hy
        dsimp [c] at hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc
        0 < μ (ball c β.rOut) := by
          change 0 < (volume.restrict (Icc a b)) (ball c β.rOut)
          rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hball]
          exact isOpen_ball.measure_pos _ ⟨c, mem_ball_self β.rOut_pos⟩
        _ ≤ μ (Function.support (fun y => (F y).re)) := measure_mono hsubset
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
      exact (hpos y hy).1
  · rw [← integral_zero (μ := μ) (G := ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
    exact (hpos y hy).2

private theorem critical_mem : criticalParameter ∈ continuationDomain := by
  norm_num [continuationDomain, CuspSpec.continuationDomain, ZZetaSpec.halfPlane, criticalParameter]

private theorem convergence_open : IsOpen convergenceDomain :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem convergence_subset : convergenceDomain ⊆ continuationDomain :=
  fun _ hs => (by norm_num : (7 / 6 : ℝ) < 2).trans hs

private theorem domain_preconnected : IsPreconnected continuationDomain := by
  apply Convex.isPreconnected
  exact convex_halfSpace_re_gt _

private theorem analytic_nonzero_order {f : ℂ → ℂ} {s : ℂ}
    (hf : AnalyticAt ℂ f s) (hne : f s ≠ 0) : meromorphicOrderAt f s = 0 := by
  rw [← WithTop.coe_zero, meromorphicOrderAt_eq_int_iff hf.meromorphicAt]
  exact ⟨f, hf, hne, Eventually.of_forall (by simp)⟩

/-- Divide one tested coefficient by its holomorphic height integral. On the
initial domain one can retain the original values even at zeros of that integral. -/
private theorem continue_quotient {D₀ N G : ℂ → ℂ}
    (hN : MeromorphicOn N continuationDomain)
    (hbound : -(1 : WithTop ℤ) ≤ meromorphicOrderAt N criticalParameter)
    (hG : AnalyticOnNhd ℂ G continuationDomain) (hGne : G criticalParameter ≠ 0)
    (hD₀cont : ContinuousOn D₀ convergenceDomain)
    (hprod : ∀ s ∈ convergenceDomain, N =ᶠ[𝓝[≠] s] fun z => G z * D₀ z) :
    ∃ D A, ContinuesDirichlet D₀ D A := by
  classical
  let Q := fun z => N z / G z
  let D := fun z => if z ∈ convergenceDomain then D₀ z else Q z
  have hQ : MeromorphicOn Q continuationDomain := hN.div hG.meromorphicOn
  have hGo := analytic_nonzero_order (hG criticalParameter critical_mem) hGne
  have hQbound : -(1 : WithTop ℤ) ≤ meromorphicOrderAt Q criticalParameter := by
    have hgInv := ((hG criticalParameter critical_mem).inv hGne).meromorphicAt
    have hgInvOrder := analytic_nonzero_order
      ((hG criticalParameter critical_mem).inv hGne) (inv_ne_zero hGne)
    change -(1 : WithTop ℤ) ≤ meromorphicOrderAt (N * G⁻¹) criticalParameter
    rw [meromorphicOrderAt_mul (hN _ critical_mem) hgInv, hgInvOrder, add_zero]
    exact hbound
  have hEq (s : ℂ) (hs : s ∈ continuationDomain) :
      Q =ᶠ[𝓝[≠] s] D := by
    have hord := hG.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      domain_preconnected critical_mem hs (by rw [hGo]; exact WithTop.zero_ne_top)
    have hnonzero : ∀ᶠ z in 𝓝[≠] s, G z ≠ 0 := by
      have he := (meromorphicOrderAt_ne_top_iff_mul_inv_eventuallyEq
        (hG s hs).meromorphicAt).mp hord
      filter_upwards [he] with z hz
      intro hz₀
      have hz' : G z * (G z)⁻¹ = 1 := hz
      simp [hz₀] at hz'
    filter_upwards [(hN s hs).eventually_analyticAt, hnonzero] with z hz hne
    by_cases hmem : z ∈ convergenceDomain
    · have hcont := (hG z (convergence_subset hmem)).continuousAt.mul
        ((hD₀cont z hmem).continuousAt (convergence_open.mem_nhds hmem))
      have he := ((hz.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont).mp
        (hprod z hmem)).eq_of_nhds
      simp [D, hmem, Q, he, mul_div_cancel_left₀ _ hne]
    · exact (ite_eq_right hmem).symm
  have hDom : MeromorphicOn D continuationDomain := fun s hs => (hQ s hs).congr (hEq s hs)
  have hD₀ : meromorphicOrderAt Q criticalParameter = meromorphicOrderAt D criticalParameter :=
    meromorphicOrderAt_congr (hEq _ critical_mem)
  obtain ⟨A, hA⟩ := Weak.exists_residue_of_order (hDom _ critical_mem) (hD₀ ▸ hQbound)
  exact ⟨D, A, hDom, (fun _ hs => ite_eq_left hs), hD₀ ▸ hQbound, hA⟩

open private primary_associated_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private primary_cubic_coprime_pow characterValue_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
open private primary_symbol_zero_of_not_coprime from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspLocalFactors
open private norm_phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private norm_of_generator from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private theorem modulusIdeal_injective : Function.Injective modulusIdeal := by
  intro c d h
  apply Subtype.ext
  exact primary_associated_eq c.property.1 d.property.1
    (Ideal.span_singleton_eq_span_singleton.mp (congrArg Subtype.val h))

private theorem norm_cubic_le (c : PrimaryModulus) (a : Integer) :
    ‖cubicSymbol (modulusIdeal c) a‖ ≤ 1 := by
  by_cases hc : IsCoprime c.val a
  · exact (Complex.norm_eq_one_of_pow_eq_one
      (primary_cubic_coprime_pow c.property.1 hc) (by decide : (3 : ℕ) ≠ 0)).le
  · have he : cubicSymbol (modulusIdeal c) a = 0 :=
      primary_symbol_zero_of_not_coprime c.val a c.property.1 hc
    simp [he]

private theorem norm_modulusIdeal (c : PrimaryModulus) :
    (idealNorm (modulusIdeal c) : ℝ) = elementNorm c.val :=
  norm_of_generator (modulusIdeal c) rfl

private theorem gaussSum_norm_le (h : Integer) (c : PrimaryModulus) :
    ‖ZFourierSpec.gaussSum h c‖ ≤ elementNorm c.val := by
  classical
  let : Finite (Integer ⧸ principal c.val) := Symbols.finite_residue (modulusIdeal c)
  let := Fintype.ofFinite (Integer ⧸ principal c.val)
  rw [ZFourierSpec.gaussSum, tsum_fintype, ← norm_modulusIdeal c]
  calc
    _ ≤ ∑ _ : Integer ⧸ principal c.val, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro x _
      simpa only [norm_mul, norm_phase, mul_one] using norm_cubic_le c (CuspSpec.representative c.val x)
    _ = _ := by
      rw [show idealNorm (modulusIdeal c) = Nat.card (Integer ⧸ principal c.val) from rfl,
        Nat.card_eq_fintype_card]
      simp

private theorem dirichletTerm_norm_le
    (ν : Character) (h : Integer) (c : PrimaryModulus) {r : ℝ} {s : ℂ} (hs : r ≤ s.re) :
    ‖dirichletTerm ν h s c‖ ≤ (idealNorm (modulusIdeal c) : ℝ) ^ (1 - r) := by
  have hp := elementNorm_pos c.property.2
  have h1 : 1 ≤ elementNorm c.val := by
    rw [← norm_modulusIdeal c]
    exact_mod_cast ZCount.ideal_norm_pos (modulusIdeal c)
  rw [dirichletTerm, norm_mul, norm_mul, characterValue_norm (ν := ν) c.property.1, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re, norm_modulusIdeal c,
    sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  exact mul_le_mul (gaussSum_norm_le h c) (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hs))
    (Real.rpow_nonneg hp.le _) hp.le

private theorem summable_dirichlet_majorant {ι : Type}
    (e : ι → PrimaryModulus) (he : Function.Injective e) {r : ℝ} (hr : 2 < r) :
    Summable (fun i => (idealNorm (modulusIdeal (e i)) : ℝ) ^ (1 - r)) := by
  have h := ZZeta.absolute_convergence (fun _ => 1) ((r - 1 : ℝ) : ℂ)
    ⟨1, by simp⟩ (by rw [Complex.ofReal_re]; linarith)
  have heq (I : NonzeroIdeal) :
      ‖ZZetaSpec.dirichletTerm (fun _ => 1) ((r - 1 : ℝ) : ℂ) I‖ =
        (idealNorm I : ℝ) ^ (1 - r) := by
    rw [ZZetaSpec.dirichletTerm, one_mul,
      Complex.norm_natCast_cpow_of_pos (ZCount.ideal_norm_pos I), Complex.neg_re,
      Complex.ofReal_re]
    ring_nf
  simp_rw [heq] at h
  exact h.comp_injective (modulusIdeal_injective.comp he)

private theorem dirichlet_summable {ι : Type} (e : ι → PrimaryModulus)
    (he : Function.Injective e) (ν : Character) (h : Integer) {s : ℂ} (hs : 2 < s.re) :
    Summable (fun i => dirichletTerm ν h s (e i)) :=
  (summable_dirichlet_majorant e he hs).of_norm_bounded
    (fun i => dirichletTerm_norm_le ν h (e i) le_rfl)

private theorem dirichlet_continuous {ι : Type} (e : ι → PrimaryModulus)
    (he : Function.Injective e) (ν : Character) (h : Integer) :
    ContinuousOn (fun s => ∑' i, dirichletTerm ν h s (e i)) convergenceDomain := by
  intro s hs
  obtain ⟨r, hr, hrs⟩ := exists_between (show 2 < s.re from hs)
  have hopen : IsOpen (ZZetaSpec.halfPlane r) := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousOn (fun s => ∑' i, dirichletTerm ν h s (e i))
      (ZZetaSpec.halfPlane r) := by
    apply continuousOn_tsum (f := fun i z => dirichletTerm ν h z (e i))
      _ (summable_dirichlet_majorant e he hr)
      (fun i z hz => dirichletTerm_norm_le ν h (e i) (le_of_lt hz))
    intro i
    have hn := Complex.ofReal_ne_zero.mpr (elementNorm_pos (e i).property.2).ne'
    unfold dirichletTerm
    simp_rw [Complex.cpow_def_of_ne_zero hn]
    fun_prop
  exact ((hcont s hrs).continuousAt (hopen.mem_nhds hrs)).continuousWithinAt

open private phase_add phase_integral from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
open private primary_cubic_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries
open private residue_reduce_representative from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CuspLocalFactors

private theorem gauss_integrand_congr (h : Integer) (c : PrimaryModulus) {a b : Integer}
    (hab : reduceAt c.val a = reduceAt c.val b) :
    cubicSymbol (modulusIdeal c) a * phase (embedding (h * a) / embedding c.val) =
      cubicSymbol (modulusIdeal c) b * phase (embedding (h * b) / embedding c.val) := by
  rw [show cubicSymbol (modulusIdeal c) a = cubicSymbol (modulusIdeal c) b from
    Symbols.symbol_mk_eq 3 (modulusIdeal c) 1 a b hab]
  change Ideal.Quotient.mk (principal c.val) a = Ideal.Quotient.mk (principal c.val) b at hab
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab)
  have he : h * a = h * b + (h * t) * c.val := by linear_combination h * ht
  rw [he, map_add, map_mul embedding (h * t), add_div,
    mul_div_cancel_right₀ _ (embedding_ne_zero c.property.2), phase_add, phase_integral, mul_one]

/-- The extra symbol in the U series cancels the frequency change at πh. -/
private theorem gaussSum_mul_prime (π : PrimaryPrime) (h : Integer) (c : PrimaryModulus)
    (hc : ¬ π.val ∣ c.val) :
    cubicSymbol (primeIdeal π) c.val * ZFourierSpec.gaussSum (π.val * h) c =
      ZFourierSpec.gaussSum h c := by
  have hcop := π.property.2.irreducible.coprime_iff_not_dvd.mpr hc
  obtain ⟨unit, hu⟩ := (CuspLocalFactors.isUnit_reduced_iff_coprime c.val π.val).mpr hcop.symm
  let e := unit.mulLeft
  have hχ : cubicSymbol (primeIdeal π) c.val = cubicSymbol (modulusIdeal c) π.val := by
    symm
    apply Recip.cubic_reciprocity (primeIdeal π) (modulusIdeal c) π.val c.val
      rfl rfl π.property.1 c.property.1
    apply (Ideal.eq_top_iff_one _).mpr
    obtain ⟨a, b, hab⟩ := hcop
    rw [show (primeIdeal π).val ⊔ (modulusIdeal c).val =
      Ideal.span ({π.val, c.val} : Set Integer) from
      (Ideal.span_union _ _).symm]
    exact Ideal.mem_span_pair.mpr ⟨a, b, hab⟩
  unfold ZFourierSpec.gaussSum
  rw [← tsum_mul_left]
  rw [← e.tsum_eq (f := fun x =>
    cubicSymbol (modulusIdeal c) (CuspSpec.representative c.val x) *
      phase (embedding (h * CuspSpec.representative c.val x) / embedding c.val))]
  apply tsum_congr
  intro x
  let a := CuspSpec.representative c.val x
  let b := CuspSpec.representative c.val (e x)
  have hred : reduceAt c.val (π.val * a) = reduceAt c.val b := by
    rw [map_mul, residue_reduce_representative, residue_reduce_representative, ← hu]
    rfl
  have he := gauss_integrand_congr h c hred
  have hm : (π.val * h) * a = h * (π.val * a) := by ring
  have hmul : cubicSymbol (modulusIdeal c) (π.val * a) =
      cubicSymbol (modulusIdeal c) π.val * cubicSymbol (modulusIdeal c) a :=
    primary_cubic_mul c.property.1 π.val a
  rw [← he, hχ, hm, hmul]
  ring

private theorem test_residue_identity {D N G : ℂ → ℂ} {D₀ : ℂ → ℂ}
    {A r : ℂ} (hD : ContinuesDirichlet D₀ D A)
    (hN : MeromorphicOn N continuationDomain) (hNr : WeakSpec.HasResidue N r)
    (hG : AnalyticOnNhd ℂ G continuationDomain)
    (hprod : ∀ s ∈ convergenceDomain, N =ᶠ[𝓝[≠] s] fun z => G z * D₀ z) :
    r = G criticalParameter * A := by
  let diff := fun z => N z - G z * D z
  have hdiff : MeromorphicOn diff continuationDomain :=
    hN.sub (hG.meromorphicOn.mul hD.1)
  let s₁ : ℂ := 3
  have hs₁ : s₁ ∈ convergenceDomain := by
    change (2 : ℝ) < s₁.re
    norm_num [s₁]
  have hzero : diff =ᶠ[𝓝[≠] s₁] 0 := by
    filter_upwards [nhdsWithin_le_nhds (convergence_open.mem_nhds hs₁), hprod s₁ hs₁]
      with z hz hp
    exact sub_eq_zero.mpr (by simpa only [hD.2.1 hz] using hp)
  have hzero' := meromorphicOrderAt_eq_top_iff.mp (hdiff.meromorphicOrderAt_eq_top_of_isPreconnected
    domain_preconnected (convergence_subset hs₁) critical_mem
    (meromorphicOrderAt_eq_top_iff.mpr hzero))
  have hlim : Tendsto (fun z => (z - criticalParameter) • N z)
      (𝓝[≠] criticalParameter) (𝓝 (G criticalParameter * A)) := by
    unfold WeakSpec.HasResidue at hNr
    have hDlim := hD.2.2.2
    unfold WeakSpec.HasResidue at hDlim
    refine (((hG _ critical_mem).continuousAt.mono_left nhdsWithin_le_nhds).mul hDlim).congr' ?_
    filter_upwards [hzero'] with z hz
    change N z - G z * D z = 0 at hz
    rw [sub_eq_zero.mp hz, smul_eq_mul, smul_eq_mul]
    ring
  exact tendsto_nhds_unique hNr hlim

open private affinePlane affinePlane_continuous map_affinePlane_volume
  integral_unit_squares integerCoordinatesEquiv primitiveRowsByFirst
  primitive_shift_iff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp

private abbrev squarePlane := affinePlane 1 0

private theorem squarePlane_apply (t : ℝ × ℝ) :
    squarePlane t = (t.1 : ℂ) + (t.2 : ℂ) * omega := by
  simp [affinePlane]

private theorem squarePlane_injective : Function.Injective squarePlane := by
  intro u v h
  rw [squarePlane_apply, squarePlane_apply] at h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add] at hi
  have ho : omega.im ≠ 0 := by
    rw [Eisenstein.omega_coordinates.2]
    positivity
  have hy : u.2 = v.2 := mul_right_cancel₀ ho hi
  have hx := congrArg Complex.re h
  rw [hy] at hx
  simp only [Complex.add_re, Complex.ofReal_re] at hx
  exact Prod.ext (add_right_cancel hx) hy

private theorem squarePlane_measurePreserving :
    MeasurePreserving squarePlane (volume : Measure (ℝ × ℝ)) haar := by
  refine ⟨(affinePlane_continuous 1 0).measurable, ?_⟩
  rw [map_affinePlane_volume 1 0 one_ne_zero]
  unfold haar normSquared
  simp

private theorem cell_integral (f : ℂ → ℂ) :
    (∫ z in infinityCell.region, f z ∂haar) =
      ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, f (squarePlane t) := by
  have hemb : MeasurableEmbedding squarePlane :=
    (affinePlane_continuous 1 0).measurable.measurableEmbedding squarePlane_injective
  have hcell : infinityCell.region = squarePlane '' (Icc 0 1 ×ˢ Icc 0 1) := by
    unfold PeriodCell.region
    congr 1
    funext t
    simp [squarePlane_apply, infinityCell]
  rw [hcell, squarePlane_measurePreserving.setIntegral_image_emb hemb]
  have hi : Icc (0 : ℝ) 1 =ᵐ[(volume : Measure ℝ)] Ico 0 1 :=
    Ico_ae_eq_Icc.symm
  have hp : Icc (0 : ℝ) 1 ×ˢ Icc 0 1 =ᵐ[(volume : Measure (ℝ × ℝ))] Ico 0 1 ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq hi hi
  exact setIntegral_congr_set hp

private theorem characterAt_period (h t : Integer) (z : ℂ) :
    characterAt h (z + embedding t) = characterAt h z := by
  rw [characterAt, mul_add, phase_add, ← map_mul embedding, phase_integral, mul_one]
  rfl

private theorem phase_star (w : ℂ) : star (phase w) = phase (-w) := by
  have hp : phase w ≠ 0 := fun hz => by simpa [hz] using norm_phase w
  apply mul_right_cancel₀ hp
  rw [← phase_add, neg_add_cancel, mul_comm (star (phase w))]
  change phase w * (starRingEnd ℂ) (phase w) = phase 0
  rw [Complex.mul_conj', norm_phase]
  simp [phase, additivePhase, trace]

private theorem twist_shift (h : Integer) (z b : ℂ) :
    star (characterAt h z) = star (characterAt h (z + b)) * characterAt h b := by
  have hn : star (characterAt h b) * characterAt h b = 1 := by
    rw [characterAt, phase_star, ← phase_add, neg_add_cancel]
    simp [phase, additivePhase, trace]
  have he : characterAt h (z + b) = characterAt h z * characterAt h b := by
    simp [characterAt, mul_add, phase_add]
  rw [he, star_mul, mul_comm (star (characterAt h b)), mul_assoc, hn, mul_one]

private theorem characterAt_continuous (h : Integer) : Continuous (characterAt h) := by
  unfold characterAt phase additivePhase trace
  fun_prop

private theorem infinityCell_character (h : Integer) :
    PeriodCharacter infinityCell (characterAt h) := by
  refine ⟨characterAt_continuous h, fun z => norm_phase _, fun z w => ?_, ?_, ?_⟩
  · simp [characterAt, mul_add, phase_add]
  · simpa [characterAt, infinityCell] using phase_integral h
  · change phase (embedding h * omega) = 1
    have he : embedding integralOmega = omega := by
      rw [Eisenstein.embedding_apply]
      simp [integralOmega]
    rw [← he, ← map_mul]
    exact phase_integral _

private def radialKernel (y : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  (y : ℂ) ^ s / ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s

private theorem radialKernel_continuous {y : ℝ} (hy : 0 < y) (s : ℂ) :
    Continuous (radialKernel y s) := by
  unfold radialKernel
  have hk : Continuous (fun z : ℂ => ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s) := by
    apply Continuous.cpow (by unfold normSquared; fun_prop) continuous_const
    intro z
    exact Complex.ofReal_mem_slitPlane.mpr
      (add_pos_of_nonneg_of_pos (by unfold normSquared; positivity) (sq_pos_of_pos hy))
  apply continuous_const.div hk
  intro z
  refine Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ?_))
  exact (add_pos_of_nonneg_of_pos (by unfold normSquared; positivity) (sq_pos_of_pos hy)).ne'

private theorem kernelTerm_scaled (c : PrimaryModulus) (D : Integer)
    (z : ℂ) {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (Hyperbolic.rowHeight (embedding c.val) (embedding D) (CuspSpec.coordinatesAt z y) : ℂ) ^ s =
      (elementNorm c.val : ℂ) ^ (-s) *
        radialKernel y s (z + embedding D / embedding c.val) := by
  have he : embedding c.val * z + embedding D =
      embedding c.val * (z + embedding D / embedding c.val) := by
    rw [mul_add, mul_comm (embedding c.val) (embedding D / embedding c.val),
      div_mul_cancel₀ _ (embedding_ne_zero c.property.2)]
  have hcpos := elementNorm_pos c.property.2
  have hdpos : 0 < normSquared (z + embedding D / embedding c.val) + y ^ 2 :=
    add_pos_of_nonneg_of_pos (by unfold normSquared; positivity) (sq_pos_of_pos hy)
  change ((y / (normSquared (embedding c.val * z + embedding D) +
    normSquared (embedding c.val) * y ^ 2) : ℝ) : ℂ) ^ s = _
  rw [he, show ∀ A B : ℂ, normSquared (A * B) = normSquared A * normSquared B from
    fun A B => by simp [normSquared, mul_pow], ← mul_add]
  unfold radialKernel
  change (((y / (elementNorm c.val * _) : ℝ) : ℂ)) ^ s = _
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hy.le (mul_pos hcpos hdpos).le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hcpos.le hdpos.le,
    Complex.cpow_neg]
  ring

private theorem radial_twist_integral (h : Integer) (hh : h ≠ 0) {y : ℝ} (hy : 0 < y)
    {s : ℂ} (hs : 2 < s.re) :
    let F := fun z => radialKernel y s z * star (characterAt h z)
    Integrable F haar ∧ (∫ z, F z ∂haar) = transform h y s := by
  dsimp
  obtain ⟨hi, he⟩ := Bessel.fourier s y (embedding h) hs hy (embedding_ne_zero hh)
  have hkernel (z : ℂ) : star (characterAt h z) = fourierKernel z (embedding h) := by
    rw [characterAt, phase_star, fourierKernel, mul_comm]
  constructor
  · apply hi.norm.mono' ((radialKernel_continuous hy s).mul
      (continuous_star.comp (characterAt_continuous h))).aestronglyMeasurable
    exact Eventually.of_forall fun z => by simp [characterAt, norm_phase, radialKernel]
  · calc
      _ = fourier (radialKernel y s) (embedding h) := by
        unfold fourier
        exact integral_congr_ae (Eventually.of_forall fun z => by
          change radialKernel y s z * star (characterAt h z) =
            radialKernel y s z * fourierKernel z (embedding h)
          rw [hkernel])
      _ = _ := he

private theorem squarePlane_shift (t : ℝ × ℝ) (l : Integer) :
    squarePlane (t + ((l.re : ℝ), (l.im : ℝ))) = squarePlane t + embedding l := by
  rw [Eisenstein.embedding_apply l]
  simp only [squarePlane_apply, Prod.fst_add, Prod.snd_add, Complex.ofReal_add]
  push_cast
  ring

set_option maxHeartbeats 400000 in
/-- Unfold the orbit D+cℤ[ω] of a fixed primitive residue. -/
private theorem sum_twisted_row (h : Integer) (hh : h ≠ 0) (c : PrimaryModulus)
    (D : Integer) {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 2 < s.re) :
    (∑' l : Integer, ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
      (Hyperbolic.rowHeight (embedding c.val) (embedding (D + c.val * l))
        (CuspSpec.coordinatesAt (squarePlane t) y) : ℂ) ^ s *
          star (characterAt h (squarePlane t))) =
      (elementNorm c.val : ℂ) ^ (-s) *
        phase (embedding (h * D) / embedding c.val) * transform h y s := by
  let b := embedding D / embedding c.val
  let F (z : ℂ) := radialKernel y s z * star (characterAt h z)
  obtain ⟨hF, hFint⟩ := radial_twist_integral h hh hy hs
  have hab : MeasurePreserving (affinePlane 1 b) (volume : Measure (ℝ × ℝ)) haar := by
    refine ⟨(affinePlane_continuous 1 b).measurable, ?_⟩
    rw [map_affinePlane_volume 1 b one_ne_zero]
    unfold haar normSquared
    simp
  have hinj : Function.Injective (affinePlane 1 b) := by
    intro t u he
    apply squarePlane_injective
    apply add_right_cancel (b := b)
    simpa [affinePlane] using he
  have hemb := (affinePlane_continuous 1 b).measurable.measurableEmbedding hinj
  have hF' : Integrable (F ∘ affinePlane 1 b) :=
    (hab.integrable_comp_emb hemb).2 hF
  have htrans : (∫ t, F (affinePlane 1 b t)) = transform h y s := by
    rw [← hFint]
    exact hab.integral_comp hemb F
  have hpart : (∑' l : Integer, ∫ t in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
      F (affinePlane 1 b (t + ((l.re : ℝ), (l.im : ℝ))))) = transform h y s := by
    rw [← htrans, ← integerCoordinatesEquiv.symm.tsum_eq]
    exact integral_unit_squares hF'
  rw [← hpart, ← tsum_mul_left]
  apply tsum_congr
  intro l
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [kernelTerm_scaled c (D + c.val * l) (squarePlane t) hy s]
  have he : squarePlane t + embedding (D + c.val * l) / embedding c.val =
      squarePlane (t + ((l.re : ℝ), (l.im : ℝ))) + b := by
    rw [squarePlane_shift, map_add, map_mul, add_div,
      mul_comm (embedding c.val), mul_div_cancel_right₀ _ (embedding_ne_zero c.property.2)]
    unfold b
    ring
  let t' := t + ((l.re : ℝ), (l.im : ℝ))
  have hperiod : characterAt h (squarePlane t) = characterAt h (squarePlane t') := by
    change _ = characterAt h (squarePlane (t + ((l.re : ℝ), (l.im : ℝ))))
    rw [squarePlane_shift, characterAt_period]
  have hphase : phase (embedding (h * D) / embedding c.val) = characterAt h b := by
    rw [characterAt, map_mul, mul_div_assoc]
  rw [he, hperiod, twist_shift h (squarePlane t') b, hphase]
  have hplane : affinePlane 1 b t' = squarePlane t' + b := by simp [affinePlane]
  rw [hplane]
  dsimp only [F]
  ring

open private residueTranslateEquiv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Cusp
open private W_primary primary_nonzero prime_symbol_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeries

private abbrev unitSquare := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1

private def rowIntegral (w : Weight) (h : Integer) (y : ℝ) (s : ℂ)
    (v : PrimitiveRow) : ℂ :=
  ∫ t in unitSquare, summand w s v (CuspSpec.coordinatesAt (squarePlane t) y) *
    star (characterAt h (squarePlane t))

private theorem coefficient_tsum_rows (w : Weight) (h : Integer) {y : ℝ} (hy : 0 < y)
    {s : ℂ} (hw : NormalSpatial w s) :
    Summable (rowIntegral w h y s) ∧
      coefficient (series w) h y s = ∑' v, rowIntegral w h y s v := by
  let p (t : ℝ × ℝ) := CuspSpec.coordinatesAt (squarePlane t) y
  let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let F (v : PrimitiveRow) (t : ℝ × ℝ) :=
    summand w s v (p t) * star (characterAt h (squarePlane t))
  let K := p '' Q
  have hp : Continuous p := by
    have hc := affinePlane_continuous 1 0
    unfold p CuspSpec.coordinatesAt
    fun_prop
  have hpu (t : ℝ × ℝ) : p t ∈ Hyperbolic.upper := hy
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hp
  have hKu : K ⊆ Hyperbolic.upper := by rintro _ ⟨t, _, rfl⟩; exact hpu t
  have hsub : unitSquare ⊆ Q := Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
  have hFi (v : PrimitiveRow) : IntegrableOn (F v) unitSquare := by
    apply IntegrableOn.mono_set _ hsub
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact ((hw.1 v).continuousOn.comp hp.continuousOn (fun t _ => hpu t)).mul
      (continuous_star.comp ((characterAt_continuous h).comp
        (affinePlane_continuous 1 0))).continuousOn
  obtain ⟨B, hB, hbound⟩ := hw.2.1 K hK hKu 0
  let : Countable Integer := Function.Injective.countable (f := fun z : Integer => (z.re, z.im))
    (fun _ _ he => QuadraticAlgebra.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
  have hvol : (volume : Measure (ℝ × ℝ)).restrict unitSquare univ = 1 := by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod]
    unfold unitSquare
    rw [Measure.prod_prod, Real.volume_Ico]
    norm_num
  have hfin : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict unitSquare) := ⟨by simp [hvol]⟩
  have hnorm : Summable (fun v => ∫ t in unitSquare, ‖F v t‖) := by
    apply hB.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    intro v
    have he : (∫ _ : ℝ × ℝ, B v ∂volume.restrict unitSquare) = B v := by
      simp [Measure.real, hvol]
    rw [← he]
    apply integral_mono_ae (hFi v).norm (integrable_const _)
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with t ht
    have hb := hbound v (p t) ⟨t, hsub ht, rfl⟩
    simpa [F, norm_mul, characterAt, norm_phase, norm_iteratedFDeriv_zero] using hb
  constructor
  · exact hnorm.of_norm_bounded fun v => norm_integral_le_integral_norm (F v)
  · unfold coefficient
    rw [cell_integral]
    change (∫ t in unitSquare, series w (p t) s * star (characterAt h (squarePlane t))) =
      ∑' v, ∫ t in unitSquare, F v t
    refine Eq.trans ?_ (integral_tsum_of_summable_integral_norm hFi hnorm).symm
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change (∑' v, summand w s v (p t)) * star (characterAt h (squarePlane t)) =
        ∑' v, F v t
      rw [tsum_mul_right]

private abbrev primitiveClasses (c : PrimaryModulus) :=
  {d : Integer ⧸ principal c.val // IsCoprime c.val (CuspSpec.representative c.val d)}

private def primitiveTranslations (c : PrimaryModulus) :
    primitiveClasses c × Integer ≃ {D : Integer // IsCoprime c.val D} :=
  Equiv.ofBijective (fun dl => ⟨CuspSpec.representative c.val dl.1.val + c.val * dl.2,
    (primitive_shift_iff _ _ _).mpr dl.1.property⟩) <| by
    let E := residueTranslateEquiv c.val c.property.2
    constructor
    · rintro ⟨d, l⟩ ⟨d', l'⟩ h
      have he : (d.val, l) = (d'.val, l') := E.injective (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun dl : (Integer ⧸ principal c.val) × Integer => dl.2) he)
    · intro D
      obtain ⟨⟨d, l⟩, he⟩ := E.surjective D.val
      change CuspSpec.representative c.val d + c.val * l = D.val at he
      have hd : IsCoprime c.val (CuspSpec.representative c.val d + c.val * l) := he.symm ▸ D.property
      exact ⟨(⟨d, (primitive_shift_iff _ _ _).mp hd⟩, l), Subtype.ext he⟩

private theorem unfold_weighted_coefficient (w : Weight) (weight : PrimaryModulus → ℂ)
    (hw : ∀ v : PrimitiveRow, w v =
      if hc : IsPrimary (v.val 0) then
        weight ⟨v.val 0, hc, primary_nonzero hc⟩ *
          cubicSymbol (modulusIdeal ⟨v.val 0, hc, primary_nonzero hc⟩) (v.val 1)
      else 0)
    (h : Integer) (hh : h ≠ 0) {y : ℝ} (hy : 0 < y) {s : ℂ} (hs : 2 < s.re)
    (hnormal : NormalSpatial w s) :
    coefficient (series w) h y s =
      transform h y s * ∑' c : PrimaryModulus,
        weight c * ZFourierSpec.gaussSum h c * (elementNorm c.val : ℂ) ^ (-s) := by
  classical
  let T := rowIntegral w h y s
  obtain ⟨hT, hcoeff⟩ := coefficient_tsum_rows w h hy hnormal
  let S (C : Integer) := ∑' D : {D : Integer // IsCoprime C D}, T (primitiveRowsByFirst ⟨C,D⟩)
  have hS : Summable (fun CD : Σ C : Integer, {D : Integer // IsCoprime C D} =>
      T (primitiveRowsByFirst CD)) := hT.comp_injective primitiveRowsByFirst.injective
  have heq : coefficient (series w) h y s = ∑' C : Integer, S C := by
    rw [hcoeff, ← primitiveRowsByFirst.tsum_eq, hS.tsum_sigma]
  have hcut : (∑' C : Integer, S C) = ∑' c : PrimaryModulus, S c.val := by
    refine Eq.trans ?_ (tsum_subtype {C : Integer | IsPrimary C ∧ C ≠ 0} S).symm
    apply tsum_congr
    intro C
    by_cases hC : IsPrimary C
    · simp [Set.indicator, hC, primary_nonzero hC]
    · have hnone : S C = 0 := by
        refine (tsum_congr fun D => ?_).trans tsum_zero
        have hz : w (primitiveRowsByFirst ⟨C,D⟩) = 0 := by
          rw [hw]
          exact dite_eq_right hC
        simp [T, rowIntegral, summand, hz]
      have hn : C ∉ {C : Integer | IsPrimary C ∧ C ≠ 0} :=
        fun hm => hC hm.1
      rw [Set.indicator_of_notMem hn, hnone]
  rw [heq, hcut, ← tsum_mul_left]
  apply tsum_congr
  intro c
  let E := primitiveTranslations c
  have hSE : Summable (fun dl : primitiveClasses c × Integer =>
      T (primitiveRowsByFirst ⟨c.val, E dl⟩)) :=
    (hS.sigma_factor c.val).comp_injective E.injective
  unfold S
  rw [← E.tsum_eq, hSE.tsum_prod]
  have hfixed (d : primitiveClasses c) :
      (∑' l : Integer, T (primitiveRowsByFirst ⟨c.val, E (d,l)⟩)) =
        (weight c * ((elementNorm c.val : ℂ) ^ (-s) * transform h y s)) *
          (cubicSymbol (modulusIdeal c) (CuspSpec.representative c.val d.val) *
            phase (embedding (h * CuspSpec.representative c.val d.val) / embedding c.val)) := by
    let D := CuspSpec.representative c.val d.val
    calc
      _ = (weight c * cubicSymbol (modulusIdeal c) D) *
          ∑' l : Integer, ∫ t in unitSquare,
            (Hyperbolic.rowHeight (embedding c.val) (embedding (D + c.val * l))
              (CuspSpec.coordinatesAt (squarePlane t) y) : ℂ) ^ s *
                star (characterAt h (squarePlane t)) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro l
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          dsimp only
          unfold summand
          have hstep : reduceAt c.val (D + c.val * l) = reduceAt c.val D := by
            rw [map_add, map_mul, show reduceAt c.val c.val = 0 from
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul, add_zero]
          have hsym : cubicSymbol (modulusIdeal c) (D + c.val * l) =
              cubicSymbol (modulusIdeal c) D :=
            Symbols.symbol_mk_eq 3 (modulusIdeal c) 1 _ _ hstep
          have hw' : w (primitiveRowsByFirst ⟨c.val, E (d,l)⟩) =
              weight c * cubicSymbol (modulusIdeal c) (D + c.val * l) := by
            rw [hw]
            exact dite_eq_left c.property.1
          rw [hw', hsym]
          exact mul_assoc _ _ _
      _ = _ := by rw [sum_twisted_row h hh c D hy hs]; ring
  simp_rw [hfixed]
  rw [tsum_mul_left]
  have hG : (∑' d : primitiveClasses c,
      cubicSymbol (modulusIdeal c) (CuspSpec.representative c.val d.val) *
        phase (embedding (h * CuspSpec.representative c.val d.val) / embedding c.val)) =
      ZFourierSpec.gaussSum h c := by
    unfold ZFourierSpec.gaussSum
    refine Eq.trans (tsum_subtype
      {d : Integer ⧸ principal c.val | IsCoprime c.val (CuspSpec.representative c.val d)}
      (fun d => cubicSymbol (modulusIdeal c) (CuspSpec.representative c.val d) *
        phase (embedding (h * CuspSpec.representative c.val d) / embedding c.val))) ?_
    apply tsum_congr
    intro d
    by_cases hd : IsCoprime c.val (CuspSpec.representative c.val d)
    · simp [Set.indicator, hd]
    · have hz : cubicSymbol (modulusIdeal c) (CuspSpec.representative c.val d) = 0 :=
        primary_symbol_zero_of_not_coprime _ _ c.property.1 hd
      simp [hz]
  rw [hG]
  ring

theorem base_fourier : baseFourierStatement := by
  intro ν h hh s hs
  refine ⟨dirichlet_summable id Function.injective_id ν h hs, ?_⟩
  intro y hy
  exact unfold_weighted_coefficient (eWeight ν) (fun c => characterValue ν c.val)
    (fun v => by
      by_cases hv : IsPrimary (v.val 0)
      · rw [dite_eq_left hv, eWeight, W_primary v hv]
        rfl
      · simp [eWeight, characterValue, hv])
    h hh hy hs (ZSeries.normal_convergence.1 ν s hs).1

theorem deleted_fourier : deletedFourierStatement := by
  intro ν π h hh s hs
  refine ⟨dirichlet_summable Subtype.val Subtype.val_injective ν h hs, ?_⟩
  intro y hy
  rw [show U ν π = series (uWeight ν π) from rfl,
    unfold_weighted_coefficient (uWeight ν π)
      (fun c => characterValue ν c.val * cubicSymbol (primeIdeal π) c.val) ?_
      (π.val * h) (mul_ne_zero π.property.2.ne_zero hh) hy hs
      ((ZSeries.normal_convergence.1 ν s hs).2 π).1]
  · congr 1
    unfold ZFourierSpec.deletedSeries
    refine Eq.trans ?_ (tsum_subtype {c : PrimaryModulus | ¬ π.val ∣ c.val}
      (dirichletTerm ν h s)).symm
    apply tsum_congr
    intro c
    by_cases hc : π.val ∣ c.val
    · simp [Set.indicator, hc, prime_symbol_zero hc]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hc, not_false_eq_true, ite_eq_left]
      rw [show characterValue ν c.val * cubicSymbol (primeIdeal π) c.val *
          ZFourierSpec.gaussSum (π.val * h) c =
          characterValue ν c.val * ZFourierSpec.gaussSum h c by
            rw [mul_assoc, gaussSum_mul_prime π h c hc]]
      rfl
  · intro v
    by_cases hv : IsPrimary (v.val 0)
    · rw [dite_eq_left hv, uWeight, eWeight, W_primary v hv]
      change characterValue ν (v.val 0) *
        cubicSymbol (modulusIdeal ⟨v.val 0, hv, primary_nonzero hv⟩) (v.val 1) *
        cubicSymbol (primeIdeal π) (v.val 0) = _
      ring
    · simp [uWeight, eWeight, characterValue, hv]

open Hyperbolic ZEnergySpec ZQuotientSpec
open KubSpec (Group)
open private projection_on_upper projection_open projection_measurable prism_compact horizontal_continuous
  pullback_measure_le lp_pullback integralAction_one from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZHeightTest
open private normalized_cutoff_cover quotientBump quotientBump_apply lift_quotientBump_smooth
  liftReal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCore
open private productCoordinates productCoordinates_preserving productCoordinates_height
  productCoordinates_horizontal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyCuspMeasure

local instance (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) := borel _
local instance (H : Subgroup Group) : BorelSpace (OrbitSpace H) := ⟨rfl⟩

private theorem frame_quotient_volume {H : Subgroup Group} (h : QuotientCharts H)
    (d : VolumeFrame H) : IsQuotientVolume H d.measure := by
  intro U ho hu hinj
  let f : U → OrbitSpace H := fun p => project H ⟨p.val, hu p.property⟩
  have hf : f = projection H ∘ Subtype.val :=
    funext fun p => (projection_on_upper H p.val (hu p.property)).symm
  have hfcont : Continuous f :=
    isQuotientMap_quot_mk.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hfopen : IsOpenMap f := by
    rw [hf]
    intro V hV
    rw [Set.image_comp]
    exact projection_open h (ho.isOpenEmbedding_subtypeVal.isOpenMap V hV)
      ((Set.image_subset_range _ _).trans (by rw [Subtype.range_coe]; exact hu))
  let c : Chart H := ⟨U, ho, hu, IsOpenEmbedding.of_continuous_injective_isOpenMap
    hfcont (by
      change Function.Injective f
      rw [hf]
      exact fun p q hpq => Subtype.ext (hinj p.property q.property hpq)) hfopen⟩
  have hr : range c.chartMap = projection H '' U := by
    change range f = _
    rw [hf, range_comp, Subtype.range_coe]
  rw [← map_comap_subtype_coe ho.measurableSet, Measure.map_map (projection_measurable H)
    measurable_subtype_coe, ← hf, ← hr]
  exact d.local_volume c

private theorem localize_prism {H : Subgroup Group} {m : Integer} (hg : Geometry H m)
    (a b : ℝ) (ha : 0 < a) :
    ∃ χ : OrbitSpace H → ℂ, SmoothTest χ ∧
      EqOn χ (fun _ => 1) (projection H '' prism infinityCell a b) := by
  let : T2Space (OrbitSpace H) := hg.2.2.1.1
  let K := projection H '' prism infinityCell a b
  have hK : IsCompact K := by
    have hk := prism_compact infinityCell a b
    have hu : prism infinityCell a b ⊆ upper := fun _ hp => ha.trans_le hp.2.1
    apply hk.image_of_continuousOn
    have he : ∀ p : prism infinityCell a b, projection H p.val = project H ⟨p.val, hu p.property⟩ :=
      fun p => projection_on_upper H p.val (hu p.property)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (isQuotientMap_quot_mk.continuous.comp
      (continuous_subtype_val.subtype_mk _)).congr (fun p => (he p).symm)
  obtain ⟨n, c, b, hb, N, _, hKN, hN⟩ := normalized_cutoff_cover hg hK
  let ψ (j : Fin n) (x : OrbitSpace H) : ℂ := quotientBump (c j) (b j) x
  have hψ (j : Fin n) : SmoothTest (ψ j) := by
    constructor
    · let J := (Subtype.val : (c j).domain → Coordinates) ⁻¹' tsupport (b j)
      have hJ : IsCompact J :=
        (IsEmbedding.subtypeVal.isCompact_iff).2 (by
          unfold J
          rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr (hb j).2.2]
          exact (hb j).2.1)
      have hc := hJ.image (c j).open_embedding.continuous
      apply hc.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hc.isClosed
      intro x hx
      by_cases hx' : x ∈ range (c j).chartMap
      · obtain ⟨p, rfl⟩ := hx'
        refine ⟨p, subset_tsupport (b j) ?_, rfl⟩
        simpa [ψ, quotientBump_apply, Function.mem_support] using hx
      · exfalso
        exact hx (by simp [ψ, quotientBump, Function.extend_apply' _ _ _ hx'])
    · have hs := lift_quotientBump_smooth hg.2.2.1 (c j) (hb j).1 (hb j).2.1 (hb j).2.2
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hs).congr
        (fun x hx => by simp [liftScalar, liftReal, hx, ψ])
  refine ⟨fun x => ∑ j, ψ j x, ⟨?_, ?_⟩, ?_⟩
  · have hsum (s : Finset (Fin n)) : HasCompactSupport (fun x => ∑ i ∈ s, ψ i x) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]
                 exact HasCompactSupport.zero (α := OrbitSpace H) (β := ℂ)
      | insert j s hj hi =>
        simp only [Finset.sum_insert hj]
        exact (hψ j).1.add hi
    exact hsum Finset.univ
  · apply ContDiffOn.congr (ContDiffOn.sum (s := Finset.univ) fun j _ => (hψ j).2)
    intro p hp
    simp [liftScalar, hp]
  · intro x hx
    change (∑ j, (quotientBump (c j) (b j) x : ℂ)) = 1
    rw [← Complex.ofReal_sum, hN x (hKN hx), Complex.ofReal_one]

private theorem prism_pullback {H : Subgroup Group} {m : Integer} (hg : Geometry H m)
    (d : VolumeFrame H) {a b : ℝ} (ha : 0 < a) (_hab : a < b) :
    ∃ P : ScalarL2 d →L[ℂ] L2 (prismVolume infinityCell a b),
      (∀ f, P f =ᵐ[prismVolume infinityCell a b] fun p => f (projection H p)) ∧
      QuasiMeasurePreserving (projection H) (prismVolume infinityCell a b) d.measure := by
  obtain ⟨C, hC, hle⟩ := pullback_measure_le hg.2.2.1 (frame_quotient_volume hg.2.2.1 d)
    1 infinityCell ha isOpen_univ (Set.subset_univ _)
  have he : translatedProjection H 1 =ᵐ[prismVolume infinityCell a b] projection H := by
    filter_upwards [ae_restrict_mem (prism_compact infinityCell a b).isClosed.measurableSet]
      with p hp
    have hpu : p ∈ upper := ha.trans_le hp.2.1
    exact congrArg (projection H) (integralAction_one hpu)
  rw [Measure.restrict_univ, Measure.map_congr he] at hle
  obtain ⟨P, hP⟩ := lp_pullback (projection_measurable H) hC hle
  exact ⟨P, hP, projection_measurable H, Measure.absolutelyContinuous_of_le_smul hle⟩

private abbrev prismDensity : ℝ := 2 / Real.sqrt 3

private theorem prismDensity_pos : 0 < prismDensity := by unfold prismDensity; positivity

local instance : SFinite haar := by unfold haar; infer_instance

private theorem prism_product_preserving (a b : ℝ) :
    MeasurePreserving productCoordinates
      ((volume.restrict (Icc a b)).prod (haar.restrict infinityCell.region))
      (ENNReal.ofReal prismDensity • prismVolume infinityCell a b) := by
  have hrestrict : productCoordinates '' (Icc a b ×ˢ infinityCell.region) =
      prism infinityCell a b := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by simpa only [productCoordinates_horizontal] using hz.2,
        by simpa only [productCoordinates_height] using hz.1⟩
    · intro hp
      obtain ⟨z, rfl⟩ := productCoordinates.surjective p
      exact ⟨z, ⟨by simpa [productCoordinates_height] using hp.2,
        by simpa [productCoordinates_horizontal] using hp.1⟩, rfl⟩
  unfold haar prismVolume prismDensity
  rw [Measure.restrict_smul, Measure.prod_smul_right,
    Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℂ))
      (Icc a b) infinityCell.region, ← Measure.volume_eq_prod, ← hrestrict]
  exact (productCoordinates_preserving.restrict_image_emb
    productCoordinates.measurableEmbedding _).smul_measure _

private theorem productCoordinates_eq (p : ℝ × ℂ) :
    productCoordinates p = CuspSpec.coordinatesAt p.2 p.1 := by
  ext i
  fin_cases i <;> rfl

private theorem horizontal_integral_integrable {a b : ℝ} {f : Coordinates → ℂ}
    (hf : Integrable f (prismVolume infinityCell a b)) :
    Integrable (fun y => ∫ z in infinityCell.region, f (CuspSpec.coordinatesAt z y) ∂haar)
      (volume.restrict (Icc a b)) := by
  have hF := ((prism_product_preserving a b).integrable_comp_emb
    productCoordinates.measurableEmbedding).2 (hf.smul_measure ENNReal.ofReal_ne_top)
  simpa only [Function.comp_def, productCoordinates_eq] using hF.integral_prod_left

private theorem prism_fubini {a b : ℝ} {f : Coordinates → ℂ}
    (hf : Integrable f (prismVolume infinityCell a b)) :
    (∫ y in Icc a b, ∫ z in infinityCell.region, f (CuspSpec.coordinatesAt z y) ∂haar) =
      (prismDensity : ℂ) * ∫ p, f p ∂prismVolume infinityCell a b := by
  let mp := prism_product_preserving a b
  have hF := (mp.integrable_comp_emb productCoordinates.measurableEmbedding).2
    (hf.smul_measure ENNReal.ofReal_ne_top)
  have he := (integral_prod _ hF).symm
  simp only [Function.comp_def, productCoordinates_eq] at he
  rw [he]
  simp_rw [← productCoordinates_eq]
  rw [mp.integral_comp' f, integral_smul_measure, ENNReal.toReal_ofReal prismDensity_pos.le,
    Complex.real_smul]

private def twistPrism (h : Integer) (f : Coordinates → ℂ) (p : Coordinates) : ℂ :=
  f p * star (characterAt h (horizontal p))

private theorem twist_integrable {a b : ℝ} (h : Integer) {f : Coordinates → ℂ}
    (hf : Integrable f (prismVolume infinityCell a b)) :
    Integrable (twistPrism h f) (prismVolume infinityCell a b) := by
  have hcont : Continuous (fun p => star (characterAt h (horizontal p))) :=
    continuous_star.comp ((characterAt_continuous h).comp horizontal_continuous)
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by simp [twistPrism, characterAt, norm_phase]

private theorem prism_integral_test {a b : ℝ} (h : Integer) {φ : ℝ → ℂ}
    (hφ : Continuous φ) :
    ∃ L : L2 (prismVolume infinityCell a b) →L[ℂ] ℂ, ∀ r,
      L r = ∫ y in Icc a b, prismCoefficient a b h r y * φ y := by
  let μ := prismVolume infinityCell a b
  have hcompact := prism_compact infinityCell a b
  let : IsFiniteMeasure μ := ⟨by simpa [μ, prismVolume] using hcompact.measure_lt_top (μ := volume)⟩
  let w (p : Coordinates) := characterAt h (horizontal p) * star (φ (p 2))
  have hw : Continuous w := by
    unfold w
    exact ((characterAt_continuous h).comp horizontal_continuous).mul
      (continuous_star.comp (hφ.comp (continuous_apply 2)))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hw.continuousOn
  have hm : MemLp w 2 μ := MemLp.of_bound hw.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem hcompact.isClosed.measurableSet (μ := volume)]
      with p hp
    exact hC p hp)
  let L := (prismDensity : ℂ) • innerSL ℂ (hm.toLp w)
  refine ⟨L, fun r => ?_⟩
  change (prismDensity : ℂ) * innerSL ℂ (hm.toLp w) r = _
  rw [innerSL_apply_apply, L2.inner_def]
  let f (p : Coordinates) := twistPrism h r p * φ (p 2)
  have he : (fun p => inner (𝕜 := ℂ) (hm.toLp w p) (r p)) =ᵐ[μ] f := by
    filter_upwards [hm.coeFn_toLp] with p hp
    rw [RCLike.inner_apply, hp]
    simp [f, w, twistPrism, mul_comm, mul_assoc]
  have hf : Integrable f μ := (L2.integrable_inner (hm.toLp w) r).congr he
  rw [integral_congr_ae he, ← prism_fubini hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    unfold prismCoefficient
    rw [← integral_mul_const]
    rfl

private theorem horizontal_congr_ae {a b : ℝ} {f g : Coordinates → ℂ}
    (h : Integer) (he : f =ᵐ[prismVolume infinityCell a b] g) :
    (fun y => ∫ z in infinityCell.region, twistPrism h f (CuspSpec.coordinatesAt z y) ∂haar) =ᵐ[
      volume.restrict (Icc a b)]
    (fun y => ∫ z in infinityCell.region, twistPrism h g (CuspSpec.coordinatesAt z y) ∂haar) := by
  have hm := (prism_product_preserving a b).quasiMeasurePreserving.ae_eq_comp
    (Measure.ae_smul_measure he (ENNReal.ofReal prismDensity))
  filter_upwards [Measure.ae_ae_of_ae_prod hm] with y hy
  apply integral_congr_ae
  filter_upwards [hy] with z hz
  simpa only [twistPrism, Function.comp_def, productCoordinates_eq] using
    congrArg (fun v => v * star (characterAt h (horizontal (CuspSpec.coordinatesAt z y)))) hz

private theorem simple_pole_of_residue {F : ℂ → ℂ}
    (hm : MeromorphicAt F criticalParameter) {r : ℂ} (hr : WeakSpec.HasResidue F r) :
    -(1 : WithTop ℤ) ≤ meromorphicOrderAt F criticalParameter := by
  let L := fun s : ℂ => s - criticalParameter
  have hL : AnalyticAt ℂ L criticalParameter := by dsimp [L]; fun_prop
  have hLo : meromorphicOrderAt L criticalParameter = 1 := meromorphicOrderAt_id_sub_const
  have ho := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hL.meromorphicAt.smul hm)).1 ⟨r, hr⟩
  rw [meromorphicOrderAt_smul hL.meromorphicAt hm, hLo] at ho
  cases hn : meromorphicOrderAt F criticalParameter with
  | top => simp
  | coe n =>
    rw [hn] at ho
    have ho' : (0 : ℤ) ≤ 1 + n := by exact_mod_cast ho
    have hn' : ((-1 : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ) :=
      WithTop.coe_le_coe.mpr (by omega)
    simpa only [WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_one] using hn'

private theorem meromorphic_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) {f : ℂ → E}
    (hf : MeromorphicOn f continuationDomain) : MeromorphicOn (P ∘ f) continuationDomain := by
  intro s hs
  obtain ⟨n, hn⟩ := hf s hs
  refine ⟨n, ?_⟩
  have h := (P.analyticAt _).comp hn
  convert h using 1
  funext z
  exact (P.map_smul _ _).symm

private theorem residue_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) {f : ℂ → E} {r : E}
    (hr : WeakSpec.HasResidue f r) : WeakSpec.HasResidue (P ∘ f) (P r) := by
  unfold WeakSpec.HasResidue at *
  refine (P.continuous.continuousAt.tendsto.comp hr).congr' ?_
  exact Eventually.of_forall fun z => P.map_smul _ _

private theorem coefficient_equal_of_tests {a b : ℝ} {f g : ℝ → ℂ}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (htest : ∀ φ : ℝ → ℂ, HeightTest a b φ →
      (∫ y in Icc a b, f y * φ y) = ∫ y in Icc a b, g y * φ y) :
    f =ᵐ[volume.restrict (Icc a b)] g := by
  have hi : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo a b → f y - g y = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hg).locallyIntegrableOn.mono_set Ioo_subset_Icc_self)
    intro η hη hηc hηs
    let φ (y : ℝ) : ℂ := η y
    have hsupport : tsupport φ = tsupport η := by
      unfold tsupport
      congr 1
      exact Set.ext fun x => by simp [φ, Function.mem_support]
    have hφ : HeightTest a b φ := ⟨Complex.ofRealCLM.contDiff.comp hη,
      by rw [HasCompactSupport, hsupport]; exact hηc, hsupport ▸ hηs⟩
    change (∫ x, η x • (f x - g x)) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc a b) (f := fun y => η y • (f y - g y)) (by
        intro y hy
        have hn : η y = 0 := by
          by_contra hne
          exact hy (Ioo_subset_Icc_self (hηs (subset_tsupport η hne)))
        simp [hn])]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hη.continuous.continuousOn
    have hmul {q : ℝ → ℂ} (hq : IntegrableOn q (Icc a b)) :
        IntegrableOn (fun y => q y * φ y) (Icc a b) := by
      refine (hq.norm.mul_const C).mono' (hq.aestronglyMeasurable.mul
        (Complex.ofRealCLM.continuous.comp hη.continuous).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with y hy
      simp only [norm_mul, φ, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)
    have he : (fun y => η y • (f y - g y)) =
        fun y => f y * φ y - g y * φ y := by
      funext y
      rw [Complex.real_smul]
      dsimp only [φ]
      ring
    rw [he, integral_sub (hmul hf) (hmul hg), htest φ hφ, sub_self]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (hi.mono fun _ hy hx => sub_eq_zero.mp (hy hx))

private theorem tested_local_family
    {ν : Character} {π : PrimaryPrime}
    {weights : Fin 3 → ℂ} {H : Subgroup Group}
    (hg : Geometry H (KubSpec.level * π.val)) (hinv : CommonInvariance ν π H)
    (d : VolumeFrame H) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : Integer) {D₀ : ℂ → ℂ}
    (hfourier : ∀ (s : ℂ), s ∈ convergenceDomain → ∀ y : ℝ, 0 < y →
      coefficient (combination ν π weights) h y s = transform h y s * D₀ s) :
    ∃ (χ : OrbitSpace H → ℂ) (Fχ : ℂ → EnergySpace d)
      (P : ScalarL2 d →L[ℂ] L2 (prismVolume infinityCell a b))
      (r : L2 (prismVolume infinityCell a b)),
      SmoothTest χ ∧ EqOn χ (fun _ => 1) (projection H '' prism infinityCell a b) ∧
      WeakSpec.IsLocalContinuation ν π weights χ Fχ ∧
      (∀ f, P f =ᵐ[prismVolume infinityCell a b] fun p => f (projection H p)) ∧
      WeakSpec.HasResidue (fun s => P (scalarMap d (Fχ s))) r ∧
      ∀ φ : ℝ → ℂ, HeightTest a b φ →
        ∃ N R, MeromorphicOn N continuationDomain ∧ WeakSpec.HasResidue N R ∧
          (∀ s ∈ convergenceDomain,
            N =ᶠ[𝓝[≠] s] fun z => heightIntegral a b φ h z * D₀ z) ∧
          R = ∫ y in Icc a b, prismCoefficient a b h r y * φ y := by
  obtain ⟨χ, hχ, hχ₁⟩ := localize_prism hg a b ha
  obtain ⟨P, hP, hPmeasure⟩ := prism_pullback hg d ha hab
  obtain ⟨ends⟩ := ZEnergy.ends H _ hg 2 le_rfl
  obtain ⟨V₀, B, S, U₀, _, _, _, _, _, hlocal⟩ :=
    Weak.pole_order ν π weights H hg hinv 2 le_rfl d ends
  obtain ⟨Fχ, hFχ, _, _, hbound⟩ := hlocal χ hχ
  obtain ⟨rχ, hrχ⟩ := Weak.exists_residue_of_order (hFχ.1 _ critical_mem) hbound
  let A := P.comp (scalarMap d)
  refine ⟨χ, Fχ, P, A rχ, hχ, hχ₁, hFχ, hP, residue_map A hrχ, ?_⟩
  intro φ hφ
  obtain ⟨L, hL⟩ := prism_integral_test h hφ.1.continuous
  refine ⟨(L.comp A) ∘ Fχ, L (A rχ), meromorphic_map _ hFχ.1, residue_map _ hrχ, ?_,
    hL _⟩
  intro s hs
  have hs' : ∀ᶠ z in 𝓝[≠] s, z ∈ convergenceDomain :=
    nhdsWithin_le_nhds (convergence_open.mem_nhds hs)
  filter_upwards [hFχ.2 _ hs, hs'] with z hz hz'
  obtain ⟨f, hf, hfχ⟩ := hz
  have hrep : A (Fχ z) =ᵐ[prismVolume infinityCell a b]
      fun p => combination ν π weights p z := by
    refine (hP _).trans ?_
    have hχp := hPmeasure.ae_eq_comp hfχ
    filter_upwards [hχp, ae_restrict_mem (prism_compact infinityCell a b).isClosed.measurableSet]
      with p hp hpprism
    have hpu : p ∈ upper := ha.trans_le hpprism.2.1
    refine hp.trans ?_
    change χ (projection H p) * f (projection H p) = _
    rw [hχ₁ (mem_image_of_mem _ hpprism), one_mul, projection_on_upper H p hpu, hf]
  have hcoeff := horizontal_congr_ae h hrep
  change L (A (Fχ z)) = _
  rw [hL, heightIntegral, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hcoeff, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
    with y hy hya
  change prismCoefficient a b h (A (Fχ z)) y = coefficient (combination ν π weights) h y z at hy
  rw [hy, hfourier z hz' y (ha.trans_le hya.1)]
  ring

private theorem continue_one
    (ν : Character) (π : PrimaryPrime) (weights : Fin 3 → ℂ)
    (h : Integer) (hh : h ≠ 0) (D₀ : ℂ → ℂ)
    (hD₀ : ContinuousOn D₀ convergenceDomain)
    (hfourier : ∀ (s : ℂ), s ∈ convergenceDomain → ∀ y : ℝ, 0 < y →
      coefficient (combination ν π weights) h y s = transform h y s * D₀ s) :
    ∃ D A, ContinuesDirichlet D₀ D A ∧
      ∀ (H : Subgroup Group), Geometry H (KubSpec.level * π.val) →
        CommonInvariance ν π H → ∀ d : VolumeFrame H,
        LocalResidueCoefficient d ν π weights h A := by
  obtain ⟨_, H, _, _, _, _, _, _, hinv, hg⟩ := ZQuotient.common_quotient ν π
  obtain ⟨d⟩ := ZEnergy.volume_frame H _ hg
  obtain ⟨_, _, _, _, _, _, _, _, _, htest⟩ :=
    tested_local_family hg hinv d (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) h hfourier
  obtain ⟨han, φ, hφ, _, _, hpos, _⟩ := height_integral h hh 1 2 (by norm_num) (by norm_num)
  obtain ⟨N, R, hN, hR, hprod, _⟩ := htest φ hφ
  have hne : heightIntegral 1 2 φ h criticalParameter ≠ 0 := fun he => by
    simp [he] at hpos
  obtain ⟨D, A, hD⟩ :=
    continue_quotient hN (simple_pole_of_residue (hN _ critical_mem) hR) (han φ hφ) hne hD₀ hprod
  refine ⟨D, A, hD, ?_⟩
  intro H hg hinv d a b ha hab
  obtain ⟨χ, Fχ, P, r, hχ, hχ₁, hFχ, hP, hr, htest⟩ :=
    tested_local_family hg hinv d ha hab h hfourier
  refine ⟨χ, Fχ, P, r, hχ, hχ₁, hFχ, hP, hr, ?_⟩
  apply coefficient_equal_of_tests
  · let μ := prismVolume infinityCell a b
    let : IsFiniteMeasure μ := ⟨by simpa [μ, prismVolume] using
      (prism_compact infinityCell a b).measure_lt_top (μ := volume)⟩
    exact horizontal_integral_integrable (twist_integrable h ((Lp.memLp r).integrable (by norm_num)))
  · apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact ((transform_continuous_height hh criticalParameter).mono
      (fun y hy => ha.trans_le hy.1)).mul continuousOn_const
  · intro φ hφ
    obtain ⟨N, R, hN, hR, hprod, hRval⟩ := htest φ hφ
    rw [← hRval, test_residue_identity hD hN hR (height_integral_analytic hh ha hφ.1.continuous) hprod]
    rw [heightIntegral, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring

theorem continuation : ZFourierSpec.continuationStatement := by
  intro ν π h hh
  obtain ⟨D, A, hD, hA⟩ := continue_one ν π ![1, 0, 0] h hh
    (ZFourierSpec.dirichletSeries ν h) (dirichlet_continuous id Function.injective_id ν h) (by
      intro s hs y hy
      have he : combination ν π ![1, 0, 0] = E ν := by
        funext p z
        change (1 : ℂ) * E ν p z + 0 * U ν π p z + 0 * V ν π p z = E ν p z
        ring
      rw [he]
      exact (base_fourier ν h hh s hs).2 y hy)
  obtain ⟨D', A', hD', hA'⟩ := continue_one ν π ![0, 1, 0] (π.val * h)
    (mul_ne_zero π.property.2.ne_zero hh) (ZFourierSpec.deletedSeries ν π h)
    (dirichlet_continuous Subtype.val Subtype.val_injective ν h) (by
      intro s hs y hy
      have he : combination ν π ![0, 1, 0] = U ν π := by
        funext p z
        change (0 : ℂ) * E ν p z + 1 * U ν π p z + 0 * V ν π p z = U ν π p z
        ring
      rw [he]
      exact (deleted_fourier ν π h hh s hs).2 y hy)
  exact ⟨D, D', A, A', hD, hD', fun H hg hi d => ⟨hA H hg hi d, hA' H hg hi d⟩⟩

end
end LocalUniformity.Eisenstein.ZFourier

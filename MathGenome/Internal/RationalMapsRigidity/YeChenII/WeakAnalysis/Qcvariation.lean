import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcvariation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcbeurling
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open Set MeasureTheory Filter Metric Function
open scoped ENNReal Topology ContDiff
open D12Complex (SphereCoordinate)

noncomputable section

namespace YeChenII.Qcvariation

open DiskSpec CoefficientSpec QcSpec QcvariationSpec
open CauchyKernel (transform kernel)

local instance : IsFiniteMeasureOnCompacts planeArea :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℂ))

local instance : IsLocallyFiniteMeasure planeArea :=
  inferInstanceAs (IsLocallyFiniteMeasure (volume : Measure ℂ))
open private homeChart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private standard_conformal inverse_chart_holomorphic inverse_chart_nonconstant
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null

-- Pull back sphere-a.e. identities to plane-a.e. identities.
private def standardChart (c : SphereCoordinate) : OpenPartialHomeomorph S ℂ :=
  homeChart (M := .sphere) c

private theorem standardChart_target (c : SphereCoordinate) :
    (standardChart c).target = univ := by
  cases c <;> rfl

private theorem chart_pullback (c : SphereCoordinate) :
    QuasiMeasurePreserving (standardChart c).symm planeArea (sphericalArea.restrict univ) := by
  let e := standardChart c
  have h := Null.pullback_area (M := .plane) (N := .sphere)
    (inverse_chart_holomorphic (M := .sphere) e (fun _ hx => standard_conformal (M := .sphere) c hx))
    (inverse_chart_nonconstant (M := .sphere) e) sphereInfty
  have ht : e.target = univ := standardChart_target c
  rw [ht, piecewise_univ] at h
  simpa [ht, ChangeSpec.area] using h

private theorem cutoff_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) : cutoff z = 1 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le]
  · norm_cast
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]

private theorem cutoff_eq_zero {z : ℂ} (hz : 2 ≤ ‖z‖) : cutoff z = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.zero_of_nonpos]
  · norm_cast
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith

private theorem cutoff_contDiff : ContDiff ℝ ∞ cutoff := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hs : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
    exact (hre.mul hre).add (him.mul him)
  exact Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hs).div_const 3))

private theorem reciprocalCutoff_contDiff : ContDiff ℝ ∞ reciprocalCutoff := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
    symm
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    by_cases h : w = 0
    · simp [reciprocalCutoff, h]
    · have hw' := mem_ball_zero_iff.mp hw
      have hi : 2 ≤ ‖w⁻¹‖ := by
        rw [norm_inv, le_inv_comm₀ (by norm_num) (norm_pos_iff.mpr h)]
        simpa only [one_div] using hw'.le
      simp [reciprocalCutoff, h, cutoff_eq_zero hi]
  · have h : ContDiffAt ℝ ∞ (fun w : ℂ => 1 - cutoff w⁻¹) z :=
      contDiffAt_const.sub (cutoff_contDiff.contDiffAt.comp z (contDiffAt_inv ℝ hz))
    apply h.congr_of_eventuallyEq
    symm
    filter_upwards [eventually_ne_nhds hz] with w hw
    simp [reciprocalCutoff, hw]

private theorem norm_cutoff (z : ℂ) : ‖cutoff z‖ ≤ 1 := by
  unfold cutoff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem norm_reciprocalCutoff (z : ℂ) : ‖reciprocalCutoff z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [reciprocalCutoff, hz]
  · rw [reciprocalCutoff, ite_eq_right hz, cutoff, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg ((4 - Complex.normSq z⁻¹) / 3)]

private theorem data_supported (c : SphereCoordinate) (ν : BoundedBeltrami) :
    support (localData ν c) ⊆ closedBall 0 2 := by
  intro z hz
  by_contra h
  have hn : 2 < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using h
  apply hz
  cases c with
  | finite => simp [localData, cutoff_eq_zero hn.le]
  | reciprocal =>
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
    have hi : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv, inv_le_one₀ (by positivity)]
      linarith
    simp [localData, reciprocalCutoff, hz0, cutoff_eq_one hi]

private theorem chart_coefficient_finite (ν : S → ℂ) (z : ℂ) :
    sphereCoefficientIn .finite ν z = ν ((standardChart .finite).symm z) := rfl

private theorem chart_coefficient_reciprocal (ν : S → ℂ) {z : ℂ} (hz : z ≠ 0) :
    sphereCoefficientIn .reciprocal ν z =
      beltramiPullValue (-(z ^ 2)⁻¹) (ν ((standardChart .reciprocal).symm z)) := by
  change _ = beltramiPullValue (-(z ^ 2)⁻¹) (ν (D12Complex.infinityParametrization z))
  rw [D12Complex.infinityParametrization_ne_zero z hz]
  rfl

private theorem norm_beltramiPullValue (a v : ℂ) :
    ‖beltramiPullValue a v‖ ≤ ‖v‖ := by
  by_cases ha : a = 0
  · simp [beltramiPullValue, ha]
  · rw [beltramiPullValue, norm_mul, norm_div, norm_star,
      div_self (norm_ne_zero_iff.mpr ha), mul_one]

private theorem ae_nonzero : ∀ᵐ z ∂planeArea, z ≠ (0 : ℂ) := by
  change ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0
  simp [ae_iff, measure_singleton]

private theorem data_bound (ν : BoundedBeltrami) (c : SphereCoordinate) :
    ∀ᵐ z ∂planeArea, ‖localData ν c z‖ ≤ ‖ν‖ := by
  have hν : ∀ᵐ p ∂sphericalArea.restrict univ, ‖ν p‖ ≤ ‖ν‖ :=
    ae_le_lpNorm_exponent_top (Lp.memLp ν)
  have h := (chart_pullback c).ae hν
  cases c with
  | finite =>
    filter_upwards [h] with z hz
    rw [localData, norm_mul, chart_coefficient_finite]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff z)).trans hz
  | reciprocal =>
    filter_upwards [h, ae_nonzero] with z hνz hz
    rw [localData, norm_mul, chart_coefficient_reciprocal _ hz]
    calc
      _ ≤ ‖beltramiPullValue (-(z ^ 2)⁻¹) (ν ((standardChart .reciprocal).symm z))‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (norm_reciprocalCutoff z)
      _ ≤ _ := (norm_beltramiPullValue _ _).trans hνz

private theorem data_measurable (ν : BoundedBeltrami) (c : SphereCoordinate) :
    Measurable (localData ν c) := by
  have hν : Measurable (ν : S → ℂ) := ν.1.measurable
  have hc : Measurable cutoff := cutoff_contDiff.continuous.measurable
  have hr : Measurable reciprocalCutoff := reciprocalCutoff_contDiff.continuous.measurable
  have hf : Measurable (ν ∘ sphereFinite) := hν.comp D12Complex.continuous_sphereFinite.measurable
  cases c with
  | finite => exact hc.mul hf
  | reciprocal =>
    apply hr.mul
    change Measurable (fun z => (ν ∘ sphereFinite) z⁻¹ * (star (-(z ^ 2)⁻¹) / (-(z ^ 2)⁻¹)))
    exact (hf.comp measurable_inv).mul (by fun_prop)

private theorem data_memLp (ν : BoundedBeltrami) (c : SphereCoordinate) :
    MemLp (localData ν c) 2 planeArea := by
  let K := closedBall (0 : ℂ) 2
  have hK : IsCompact K := isCompact_closedBall _ _
  let : IsFiniteMeasure (planeArea.restrict K) :=
    isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := (volume : Measure ℂ))).ne
  have h := MemLp.of_bound (p := (2 : ℝ≥0∞))
    ((data_measurable ν c).aestronglyMeasurable (μ := planeArea.restrict K))
    ‖ν‖ (ae_restrict_of_ae (data_bound ν c))
  rw [← memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet] at h
  rwa [indicator_eq_self.mpr (data_supported c ν)] at h

private theorem data_transform_weak (ν : BoundedBeltrami) (c : SphereCoordinate) :
    HasWeakDbar univ (transform (localData ν c)) (localData ν c) ∧
    W12Loc (𝕜 := ℂ) univ (transform (localData ν c)) := by
  apply (Qcbeurling.weak_derivatives _ (data_memLp ν c) ?_).2
  refine ⟨closedBall 0 2, isCompact_closedBall _ _, Eventually.of_forall fun z hz => ?_⟩
  exact notMem_support.mp (fun h => hz (data_supported c ν h))


open private measurable_kernel norm_kernel
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.CauchyKernel

private theorem kernel_integrableOn (z : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (fun w => kernel (z - w)) K planeArea := by
  exact (((volume : Measure ℂ).measurePreserving_sub_left z).integrableOn_image
    (measurableEmbedding_subLeft z)).mp
    (CauchyKernel.locally_integrable.integrableOn_isCompact
      (hK.image (continuous_const.sub continuous_id)))

private theorem integrable_transform_integrand {u : ℂ → ℂ} (hu : AEStronglyMeasurable u planeArea)
    {K : Set ℂ} (hK : IsCompact K) (hs : support u ⊆ K) {M : ℝ}
    (hb : ∀ᵐ w ∂planeArea, ‖u w‖ ≤ M) (z : ℂ) :
    Integrable (fun w => kernel (z - w) * u w) planeArea := by
  have hlocal : IntegrableOn (fun w => kernel (z - w) * u w) K planeArea := by
    apply ((kernel_integrableOn z hK).norm.const_mul M).mono'
    · exact (measurable_kernel.comp (by fun_prop)).aestronglyMeasurable.mul hu.restrict
    · filter_upwards [ae_restrict_of_ae (s := K) hb] with w hw
      rw [norm_mul]
      simpa only [mul_comm M] using mul_le_mul_of_nonneg_left hw (norm_nonneg (kernel (z - w)))
  rw [← integrable_indicator_iff hK.measurableSet] at hlocal
  have hsub : support (fun w => kernel (z - w) * u w) ⊆ K := fun w hw =>
    hs (by intro hz; exact hw (mul_eq_zero_of_right _ hz))
  rwa [indicator_eq_self.mpr hsub] at hlocal

private theorem localData_add (ν tau : BoundedBeltrami) (c : SphereCoordinate) :
    localData (ν + tau) c =ᵐ[planeArea] localData ν c + localData tau c := by
  have h := (chart_pullback c).ae (Lp.coeFn_add ν tau)
  cases c with
  | finite =>
    filter_upwards [h] with z hz
    simp only [localData, chart_coefficient_finite, Pi.add_apply]
    rw [show (ν + tau) ((standardChart .finite).symm z) =
      ν ((standardChart .finite).symm z) + tau ((standardChart .finite).symm z) from hz, mul_add]
  | reciprocal =>
    filter_upwards [h, ae_nonzero] with z hz h0
    simp only [localData, chart_coefficient_reciprocal _ h0, Pi.add_apply]
    rw [show (ν + tau) ((standardChart .reciprocal).symm z) =
      ν ((standardChart .reciprocal).symm z) + tau ((standardChart .reciprocal).symm z) from hz]
    simp [beltramiPullValue, add_mul, mul_add]

private theorem localData_smul (a : ℂ) (ν : BoundedBeltrami) (c : SphereCoordinate) :
    localData (a • ν) c =ᵐ[planeArea] a • localData ν c := by
  have h := (chart_pullback c).ae (Lp.coeFn_smul a ν)
  cases c with
  | finite =>
    filter_upwards [h] with z hz
    simp only [localData, chart_coefficient_finite, Pi.smul_apply, smul_eq_mul]
    rw [show (a • ν) ((standardChart .finite).symm z) =
      a * ν ((standardChart .finite).symm z) from hz]
    ring
  | reciprocal =>
    filter_upwards [h, ae_nonzero] with z hz h0
    simp only [localData, chart_coefficient_reciprocal _ h0, Pi.smul_apply, smul_eq_mul]
    rw [show (a • ν) ((standardChart .reciprocal).symm z) =
      a * ν ((standardChart .reciprocal).symm z) from hz]
    simp only [beltramiPullValue]
    ring

private def chartTransform (c : SphereCoordinate) : BoundedBeltrami →ₗ[ℂ] (ℂ → ℂ) where
  toFun ν := transform (localData ν c)
  map_add' ν tau := by
    funext z
    change (∫ w, kernel (z - w) * localData (ν + tau) c w ∂planeArea) = _
    calc
      _ = ∫ w, (kernel (z - w) * localData ν c w + kernel (z - w) * localData tau c w)
          ∂planeArea := by
        apply integral_congr_ae
        filter_upwards [localData_add ν tau c] with w hw
        rw [hw, Pi.add_apply, mul_add]
      _ = _ := integral_add
        (integrable_transform_integrand (data_measurable ν c).aestronglyMeasurable
          (isCompact_closedBall 0 2) (data_supported c ν) (data_bound ν c) z)
        (integrable_transform_integrand (data_measurable tau c).aestronglyMeasurable
          (isCompact_closedBall 0 2) (data_supported c tau) (data_bound tau c) z)
  map_smul' a ν := by
    funext z
    change (∫ w, kernel (z - w) * localData (a • ν) c w ∂planeArea) =
      a * ∫ w, kernel (z - w) * localData ν c w ∂planeArea
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [localData_smul a ν c] with w hw
    rw [hw, Pi.smul_apply, smul_eq_mul]
    ring

private def inversionLinear : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun := invertDecaying
  map_add' f g := by ext z; simp [invertDecaying, mul_add]
  map_smul' a f := by ext z; simp [invertDecaying, mul_left_comm]

/-- The linear map with the two coefficient components of the specified solution. -/
def solutionLinear : BoundedBeltrami →ₗ[ℂ] ((ℂ → ℂ) × ℂ) :=
  (chartTransform .finite + inversionLinear.comp (chartTransform .reciprocal)).prod
    ((LinearMap.proj 0).comp (chartTransform .reciprocal))

theorem solutionLinear_apply (ν : BoundedBeltrami) :
    solutionLinear ν = ((solution ν).finite, (solution ν).atInfinity) := rfl

private theorem reciprocal_solution (ν : BoundedBeltrami) :
    sphereVectorIn .reciprocal (solution ν) =
      fun z => transform (localData ν .reciprocal) z +
        invertDecaying (transform (localData ν .finite)) z := by
  funext z
  by_cases hz : z = 0
  · simp [hz, sphereVectorIn, solution, invertDecaying]
  · simp only [sphereVectorIn, hz, ite_false, solution, invertDecaying, inv_inv, mul_add]
    have h : -(z ^ 2) * -(z⁻¹ ^ 2) = 1 := by
      rw [inv_pow, neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero _ hz)]
    rw [← mul_assoc, h, one_mul, add_comm]


-- Recenter the kernel estimates and evaluate the radial integral on the annulus.
private theorem kernel_ball_integral (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ w in ball x r, ‖kernel (x - w)‖ ∂planeArea) = 2 * r := by
  have hpre : (fun w : ℂ => x - w) ⁻¹' ball 0 r = ball x r := by
    ext w
    simp [mem_ball, dist_eq_norm, norm_sub_rev]
  rw [← hpre]
  exact ((volume : Measure ℂ).measurePreserving_sub_left x).setIntegral_preimage_emb
    (measurableEmbedding_subLeft x) (fun z => ‖kernel z‖) _ |>.trans
      (CauchyKernel.integral_norm_ball r hr)

private def annulus (a b : ℝ) : Set ℂ := {z | ‖z‖ ∈ Ioo a b}

private theorem annulus_measurable (a b : ℝ) : MeasurableSet (annulus a b) :=
  measurableSet_Ioo.preimage continuous_norm.measurable

private theorem inverse_square_annulus_integrable {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : ℂ => (‖z‖ ^ 2)⁻¹) (annulus a b) planeArea := by
  have hK := isCompact_closedBall (0 : ℂ) b
  have hs : annulus a b ⊆ closedBall 0 b := fun z hz => mem_closedBall_zero_iff.mpr hz.2.le
  have hfinite : IsFiniteMeasure (planeArea.restrict (annulus a b)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hs).trans_lt
      (hK.measure_lt_top (μ := (volume : Measure ℂ)))).ne
  apply (integrable_const (a ^ 2)⁻¹).mono'
  · exact (measurable_norm.pow_const 2).inv.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (annulus_measurable a b)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by gcongr; exact hz.1.le)

private theorem inverse_square_annulus_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in annulus a b, (‖z‖ ^ 2)⁻¹ ∂planeArea) = (2 * Real.pi) * Real.log (b / a) := by
  change (∫ z in annulus a b, (‖z‖ ^ 2)⁻¹) = _
  rw [← integral_indicator (annulus_measurable a b), ← Complex.integral_comp_polarCoord_symm]
  let f := (Ioo a b).indicator (fun t : ℝ => t⁻¹)
  let g := (Ioo (-Real.pi) Real.pi).indicator (fun _ : ℝ => (1 : ℝ))
  calc
    _ = ∫ p in Complex.polarCoord.target, f p.1 * g p.2 := by
      apply setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
      intro p hp
      have hp0 : 0 < p.1 := hp.1
      have hp2 : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
      have hm : Complex.polarCoord.symm p ∈ annulus a b ↔ p.1 ∈ Ioo a b := by
        simp [annulus, abs_of_pos hp0]
      dsimp only
      by_cases h : p.1 ∈ Ioo a b
      · rw [indicator_of_mem (hm.mpr h), Complex.norm_polarCoord_symm, abs_of_pos hp0,
          smul_eq_mul, show f p.1 = p.1⁻¹ from indicator_of_mem h _,
          show g p.2 = 1 from indicator_of_mem hp2 _]
        field_simp
      · rw [indicator_of_notMem (fun hz => h (hm.mp hz)), smul_zero,
          show f p.1 = 0 from indicator_of_notMem h _, zero_mul]
    _ = ∫ p : ℝ × ℝ, f p.1 * g p.2 := by
      rw [← integral_indicator Complex.polarCoord.open_target.measurableSet]
      congr 1
      funext p
      by_cases hp : p ∈ Complex.polarCoord.target
      · exact indicator_of_mem hp _
      · rw [indicator_of_notMem hp]
        by_cases h : p.1 ∈ Ioo a b
        · have hp2 : p.2 ∉ Ioo (-Real.pi) Real.pi := fun h2 => hp ⟨ha.trans h.1, h2⟩
          rw [show g p.2 = 0 from indicator_of_notMem hp2 _, mul_zero]
        · rw [show f p.1 = 0 from indicator_of_notMem h _, zero_mul]
    _ = _ := by
      rw [Measure.volume_eq_prod, integral_prod_mul]
      dsimp only [f, g]
      rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
        integral_inv_of_pos ha (ha.trans_le hab)]
      simp [sub_neg_eq_add, Real.pi_pos.le, ← two_mul, mul_comm]


private theorem norm_kernel_sub {x y w : ℂ} (hx : x ≠ w) (hy : y ≠ w) :
    ‖kernel (x - w) - kernel (y - w)‖ =
      dist x y / (Real.pi * (‖x - w‖ * ‖y - w‖)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : kernel (x - w) - kernel (y - w) =
      (y - x) / ((Real.pi : ℂ) * ((x - w) * (y - w))) := by
    unfold kernel CauchyKernelSpec.kernel
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy]
    ring
  rw [h, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, dist_eq_norm, norm_sub_rev y x]

-- Bound both kernels on the near disk and their difference on the outer annulus.
private theorem cauchy_log_modulus {u : ℂ → ℂ} (hu : AEStronglyMeasurable u planeArea)
    (hs : support u ⊆ closedBall (0 : ℂ) 2) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ w ∂planeArea, ‖u w‖ ≤ M) {R : ℝ} (hR : 0 ≤ R)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hr : 0 < dist x y) (hr' : dist x y < 1) :
    ‖transform u x - transform u y‖ ≤
      (14 + 4 * |Real.log (R + 3)|) * M * dist x y * (1 + |Real.log (dist x y)|) := by
  let r := dist x y
  let K := closedBall (0 : ℂ) 2
  let A := K ∩ ball x (2 * r)
  let B := K \ ball x (2 * r)
  let b := R + 3
  let g := fun w => (kernel (x - w) - kernel (y - w)) * u w
  have hi (z : ℂ) := integrable_transform_integrand hu (isCompact_closedBall 0 2) hs hb z
  have hg : Integrable g planeArea := by
    simpa only [g, sub_mul, Pi.sub_def] using (hi x).sub (hi y)
  have hnorm :
      ‖transform u x - transform u y‖ ≤ ∫ w in K, ‖g w‖ ∂planeArea := by
    change ‖(∫ w, kernel (x - w) * u w ∂planeArea) -
      (∫ w, kernel (y - w) * u w ∂planeArea)‖ ≤ _
    rw [← integral_sub (hi x) (hi y)]
    have heq : support g ⊆ K := fun w hw => hs (by
      intro hz
      apply hw
      simp [g, hz])
    have heqNorm : support (fun w => ‖g w‖) ⊆ K :=
      fun w hw => heq (fun hz => hw (by simp [hz]))
    rw [← integral_indicator measurableSet_closedBall, indicator_eq_self.mpr heqNorm]
    simpa only [g, sub_mul] using norm_integral_le_integral_norm (μ := planeArea) g
  have hA : MeasurableSet A := measurableSet_closedBall.inter measurableSet_ball
  have hB : MeasurableSet B := measurableSet_closedBall.diff measurableSet_ball
  have hsplit : A ∪ B = K := inter_union_sdiff K (ball x (2 * r))
  have hd : Disjoint A B := disjoint_left.mpr fun _ hA hB => hB.2 hA.2
  have hnear : (∫ w in A, ‖g w‖ ∂planeArea) ≤ 10 * M * r := by
    have hAy : A ⊆ ball y (3 * r) := by
      intro w hw
      have hwx := mem_ball.mp hw.2
      apply mem_ball.mpr
      linarith [dist_triangle w x y]
    have ha (z : ℂ) : IntegrableOn (fun w => ‖kernel (z - w)‖) A planeArea :=
      IntegrableOn.mono_set (kernel_integrableOn z (isCompact_closedBall 0 2)).norm inter_subset_left
    have hbball (z : ℂ) {s : ℝ} (hs : 0 ≤ s) (hsub : A ⊆ ball z s) :
        (∫ w in A, ‖kernel (z - w)‖ ∂planeArea) ≤ 2 * s := by
      rw [← kernel_ball_integral z hs]
      exact setIntegral_mono_set (IntegrableOn.mono_set (kernel_integrableOn z (isCompact_closedBall z s)).norm
        ball_subset_closedBall) (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub)
    calc
      _ ≤ ∫ w in A, M * (‖kernel (x - w)‖ + ‖kernel (y - w)‖) ∂planeArea := by
        apply integral_mono_ae hg.norm.integrableOn (((ha x).add (ha y)).const_mul M)
        filter_upwards [ae_restrict_of_ae (s := A) hb] with w hw
        rw [show g w = (kernel (x - w) - kernel (y - w)) * u w from rfl, norm_mul, mul_comm M]
        exact mul_le_mul (norm_sub_le _ _) hw (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := by
        rw [integral_const_mul, integral_add (ha x) (ha y)]
        have h₁ := hbball x (s := 2 * r) (by positivity) inter_subset_right
        have h₂ := hbball y (s := 3 * r) (by positivity) hAy
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hM]
  have hfar : (∫ w in B, ‖g w‖ ∂planeArea) ≤ 4 * M * r * Real.log (b / r) := by
    let invsq := fun w : ℂ => (‖x - w‖ ^ 2)⁻¹
    have hsub : B ⊆ (fun w => x - w) ⁻¹' annulus r b := by
      intro w hw
      have hlow : 2 * r ≤ ‖x - w‖ := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hw.2
      have hwbound := mem_closedBall_zero_iff.mp hw.1
      exact ⟨by linarith, by linarith [norm_sub_le x w]⟩
    have hm := (volume : Measure ℂ).measurePreserving_sub_left x
    have hi' : IntegrableOn invsq ((fun w => x - w) ⁻¹' annulus r b) planeArea :=
      (hm.integrableOn_comp_preimage (measurableEmbedding_subLeft x)).mpr
        (inverse_square_annulus_integrable hr)
    have hI := setIntegral_mono_set hi' (Eventually.of_forall fun w => inv_nonneg.mpr (sq_nonneg ‖x - w‖))
      (Eventually.of_forall hsub)
    have hval := hm.setIntegral_preimage_emb (measurableEmbedding_subLeft x)
      (fun z : ℂ => (‖z‖ ^ 2)⁻¹) (annulus r b)
    change (∫ w in (fun w => x - w) ⁻¹' annulus r b, invsq w ∂planeArea) = _ at hval
    have hba : r ≤ b := by dsimp [r, b]; linarith
    have hvalue : (∫ w in (fun w => x - w) ⁻¹' annulus r b, invsq w ∂planeArea) =
        (2 * Real.pi) * Real.log (b / r) :=
      hval.trans (inverse_square_annulus_integral (a := r) hr hba)
    rw [hvalue] at hI
    let d := 2 * M * r / Real.pi
    have hd0 : 0 ≤ d := by dsimp [d]; positivity
    calc
      _ ≤ ∫ w in B, d * invsq w ∂planeArea := by
        apply integral_mono_ae hg.norm.integrableOn ((hi'.mono_set hsub).const_mul d)
        filter_upwards [ae_restrict_of_ae (s := B) hb, ae_restrict_mem hB] with w hw hmem
        have hl : 2 * r ≤ ‖x - w‖ := by
          simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hmem.2
        have htri : ‖x - w‖ ≤ r + ‖y - w‖ := by
          simpa [r, dist_eq_norm] using dist_triangle x y w
        have hhalf : ‖x - w‖ / 2 ≤ ‖y - w‖ := by linarith
        have hxp : 0 < ‖x - w‖ := by linarith
        have hyp : 0 < ‖y - w‖ := by linarith
        have hxne : x ≠ w := sub_ne_zero.mp (norm_pos_iff.mp hxp)
        have hyne : y ≠ w := sub_ne_zero.mp (norm_pos_iff.mp hyp)
        rw [show g w = (kernel (x - w) - kernel (y - w)) * u w from rfl, norm_mul, norm_kernel_sub hxne hyne]
        calc
          _ ≤ (r / (Real.pi * (‖x - w‖ * (‖x - w‖ / 2)))) * M := by gcongr
          _ = _ := by dsimp [d, invsq]; field_simp
      _ = d * (∫ w in B, invsq w ∂planeArea) := integral_const_mul _ _
      _ ≤ d * ((2 * Real.pi) * Real.log (b / r)) := mul_le_mul_of_nonneg_left hI hd0
      _ = _ := by dsimp [d]; field_simp; ring
  rw [← hsplit, setIntegral_union hd hB hg.norm.integrableOn hg.norm.integrableOn] at hnorm
  have hlog : Real.log (b / r) ≤ |Real.log b| + |Real.log r| := by
    rw [Real.log_div (by dsimp [b]; positivity) hr.ne']
    linarith [le_abs_self (Real.log b), neg_le_abs (Real.log r)]
  have hmain := hnorm.trans (add_le_add hnear hfar)
  calc
    _ ≤ 10 * M * r + 4 * M * r * Real.log (b / r) := hmain
    _ ≤ 10 * M * r + 4 * M * r * (|Real.log b| + |Real.log r|) := by gcongr
    _ ≤ _ := by
      change _ ≤ (14 + 4 * |Real.log b|) * M * r * (1 + |Real.log r|)
      have hid :
          (14 + 4 * |Real.log b|) * M * r * (1 + |Real.log r|) -
            (10 * M * r + 4 * M * r * (|Real.log b| + |Real.log r|)) =
          M * r * (4 + (10 + 4 * |Real.log b|) * |Real.log r|) := by ring
      exact sub_nonneg.mp (hid.symm ▸ by positivity)


private theorem transform_norm_bound {u : ℂ → ℂ}
    (hs : support u ⊆ closedBall (0 : ℂ) 2) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ w ∂planeArea, ‖u w‖ ≤ M) (z : ℂ) :
    ‖transform u z‖ ≤ 2 * (‖z‖ + 3) * M := by
  let K := closedBall (0 : ℂ) 2
  let t := ‖z‖ + 3
  have hKA : K ⊆ ball z t := by
    intro w hw
    have hw' := mem_closedBall_zero_iff.mp hw
    rw [mem_ball, dist_eq_norm]
    linarith [norm_sub_le w z]
  have hi : IntegrableOn (fun w => ‖kernel (z - w)‖) (ball z t) planeArea :=
    IntegrableOn.mono_set (kernel_integrableOn z (isCompact_closedBall z t)).norm ball_subset_closedBall
  have hF : transform u z = ∫ w in K, kernel (z - w) * u w ∂planeArea := by
    change (∫ w, kernel (z - w) * u w ∂planeArea) = _
    rw [← integral_indicator measurableSet_closedBall]
    congr 1
    apply (indicator_eq_self.mpr ?_).symm
    intro w hw
    exact hs (by intro hz; exact hw (mul_eq_zero_of_right _ hz))
  rw [hF]
  calc
    _ ≤ ∫ w in K, M * ‖kernel (z - w)‖ ∂planeArea := by
      apply norm_integral_le_of_norm_le ((hi.mono_set hKA).const_mul M)
      filter_upwards [ae_restrict_of_ae (s := K) hb] with w hw
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = M * (∫ w in K, ‖kernel (z - w)‖ ∂planeArea) := integral_const_mul _ _
    _ ≤ M * (∫ w in ball z t, ‖kernel (z - w)‖ ∂planeArea) :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hKA)) hM
    _ = _ := by rw [kernel_ball_integral z (by dsimp [t]; positivity)]; ring

private def logModulus (r : ℝ) : ℝ := r * (1 + |Real.log r|)

private theorem logModulus_continuous : Continuous logModulus := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have he : ∀ x : ℝ, ‖logModulus x - logModulus 0‖ ≤ ‖x‖ + ‖x * Real.log x‖ := by
      intro y
      rw [show logModulus 0 = 0 by simp [logModulus], sub_zero]
      simp only [logModulus, Real.norm_eq_abs, abs_mul]
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |Real.log y|), mul_add, mul_one]
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hs := (continuous_norm.add (Real.continuous_mul_log.norm)).continuousAt (x := (0 : ℝ))
    have heps : ∀ᶠ y in 𝓝 (0 : ℝ), ‖y‖ + ‖y * Real.log y‖ < ε :=
      hs.eventually (gt_mem_nhds (by simpa using hε))
    exact heps.mono fun y hy => (by simpa only [dist_eq_norm] using (he y).trans_lt hy)
  · exact continuousAt_id.mul (continuousAt_const.add (Real.continuousAt_log hx).abs)

private theorem cauchy_continuous {u : ℂ → ℂ} (hu : AEStronglyMeasurable u planeArea)
    (hs : support u ⊆ closedBall (0 : ℂ) 2) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ w ∂planeArea, ‖u w‖ ≤ M) : Continuous (transform u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let C := (14 + 4 * |Real.log (‖x‖ + 3)|) * M
  have hv : Continuous (fun y => C * logModulus (dist x y)) :=
    continuous_const.mul (logModulus_continuous.comp (continuous_const.dist continuous_id))
  have ht : ∀ᶠ y in 𝓝 x, C * logModulus (dist x y) < ε :=
    hv.continuousAt.eventually (gt_mem_nhds (by simpa [logModulus] using hε))
  filter_upwards [ht, ball_mem_nhds x zero_lt_one] with y hy hy'
  by_cases hxy : x = y
  · simpa [hxy] using hε
  · have hbnd := cauchy_log_modulus hu hs hM hb (norm_nonneg x) le_rfl
      (dist_pos.mpr hxy) (by simpa [dist_comm x y] using mem_ball.mp hy')
    rw [dist_comm, dist_eq_norm]
    exact hbnd.trans_lt (by simpa only [C, logModulus, mul_assoc] using hy)

private theorem data_transform_continuous (ν : BoundedBeltrami) (c : SphereCoordinate) :
    Continuous (transform (localData ν c)) :=
  cauchy_continuous (data_measurable ν c).aestronglyMeasurable (data_supported c ν)
    (norm_nonneg ν) (data_bound ν c)

private theorem data_integrable (ν : BoundedBeltrami) (c : SphereCoordinate) :
    Integrable (localData ν c) planeArea := by
  let K := closedBall (0 : ℂ) 2
  have hi : IsFiniteMeasure (planeArea.restrict K) :=
    isFiniteMeasure_restrict.mpr ((isCompact_closedBall (0 : ℂ) 2).measure_lt_top
      (μ := (volume : Measure ℂ))).ne
  have h : IntegrableOn (localData ν c) K planeArea := (integrable_const ‖ν‖).mono'
    (data_measurable ν c).aestronglyMeasurable
    (ae_restrict_of_ae (data_bound ν c))
  rwa [← integrable_indicator_iff measurableSet_closedBall,
    indicator_eq_self.mpr (data_supported c ν)] at h

-- The exterior decay makes the transformed coefficient differentiable at zero.
private theorem invert_transform_at_zero (ν : BoundedBeltrami) (c : SphereCoordinate) :
    HasDerivAt (invertDecaying (transform (localData ν c))) 0 0 := by
  obtain ⟨R, hR, C, hC, he⟩ := CauchyKernel.transform_exterior
    (data_integrable ν c) (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 2) (data_supported c ν))
  let v := invertDecaying (transform (localData ν c))
  have hzero : v 0 = 0 := by simp [v, invertDecaying]
  apply hasDerivAt_iff_tendsto_slope.mpr
  change Tendsto (slope v 0) (𝓝[≠] 0) (𝓝 0)
  have ht : Tendsto (fun z : ℂ => C * ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => C * ‖z‖ ^ 2) := continuous_const.mul (continuous_norm.pow 2)
    simpa using hc.continuousAt (x := (0 : ℂ)) |>.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ ht
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < R⁻¹ :=
    ((show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 R⁻¹ from ball_mem_nhds _ (inv_pos.mpr hR)).filter_mono
      nhdsWithin_le_nhds).mono (fun z hz => mem_ball_zero_iff.mp hz)
  filter_upwards [hn, self_mem_nhdsWithin] with z hz hz0
  have hne : z ≠ 0 := hz0
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hlarge : R < ‖z⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ hR hp]
    exact hz
  have hb := (he _ hlarge).2.1
  rw [norm_inv, div_inv_eq_mul] at hb
  rw [slope_def_field, hzero, sub_zero, sub_zero, norm_div]
  change ‖-(z ^ 2) * transform (localData ν c) z⁻¹‖ / ‖z‖ ≤ _
  rw [norm_mul, norm_neg, norm_pow]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ ‖z‖ ^ 2 * (C * ‖z‖) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

open private hasDerivAt_transform_outside from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.CauchyKernel

private theorem invert_transform_holomorphic_near_zero (ν : BoundedBeltrami) (c : SphereCoordinate) :
    DifferentiableOn ℂ (invertDecaying (transform (localData ν c))) (ball 0 (1 / 8)) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    exact (invert_transform_at_zero ν c).differentiableAt.differentiableWithinAt
  · have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hb : ‖z‖ < (8 : ℝ)⁻¹ := by simpa [one_div] using mem_ball_zero_iff.mp hz
    have hlarge : 4 * (2 : ℝ) < ‖z⁻¹‖ := by
      rw [show (4 * (2 : ℝ)) = 8 by norm_num, norm_inv, lt_inv_comm₀ (by norm_num) hp]
      exact hb
    have hd := hasDerivAt_transform_outside (data_integrable ν c) (by norm_num : (0 : ℝ) < 2)
      (data_supported c ν) hlarge
    exact (((differentiableAt_id.pow 2).neg).mul
      (hd.differentiableAt.comp z (differentiableAt_inv hz0))).differentiableWithinAt

private theorem invert_transform_continuous (ν : BoundedBeltrami) (c : SphereCoordinate) :
    Continuous (invertDecaying (transform (localData ν c))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · exact hz ▸ (invert_transform_at_zero ν c).continuousAt
  · exact ((continuousAt_id.pow 2).neg).mul
      ((data_transform_continuous ν c).continuousAt.comp (continuousAt_inv₀ hz))

theorem solution_continuous (ν : BoundedBeltrami) (c : SphereCoordinate) :
    Continuous (sphereVectorIn c (solution ν)) := by
  cases c with
  | finite =>
    exact (data_transform_continuous ν .finite).add (invert_transform_continuous ν .reciprocal)
  | reciprocal =>
    rw [reciprocal_solution]
    exact (data_transform_continuous ν .reciprocal).add (invert_transform_continuous ν .finite)


private theorem logModulus_mono : MonotoneOn logModulus (Icc 0 1) := by
  let f := fun r : ℝ => r - r * Real.log r
  have he : EqOn logModulus f (Icc 0 1) := by
    intro r hr
    unfold logModulus f
    rw [abs_of_nonpos (Real.log_nonpos hr.1 hr.2)]
    ring
  have hmono : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_id.sub Real.continuous_mul_log).continuousOn
    · rw [interior_Icc]
      intro r hr
      exact ((hasDerivAt_id r).sub (Real.hasDerivAt_mul_log hr.1.ne')).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [show deriv f r = 1 - (Real.log r + 1) from
        ((hasDerivAt_id r).sub (Real.hasDerivAt_mul_log hr.1.ne')).deriv]
      linarith [Real.log_nonpos hr.1.le hr.2.le]
  intro x hx y hy hxy
  rw [he hx, he hy]
  exact hmono hx hy hxy

private theorem logModulus_scale {L r s : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hs : 0 ≤ s) (hle : s ≤ L * r) (hsmall : L * r ≤ 1) :
    logModulus s ≤ L * (1 + |Real.log L|) * logModulus r := by
  refine (logModulus_mono ⟨hs, hle.trans hsmall⟩ ⟨by positivity, hsmall⟩ hle).trans ?_
  unfold logModulus
  rw [Real.log_mul hL.ne' hr.ne']
  calc
    _ ≤ L * r * (1 + (|Real.log L| + |Real.log r|)) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by
      have hh := mul_nonneg (mul_nonneg hL.le hr.le)
        (mul_nonneg (abs_nonneg (Real.log L)) (abs_nonneg (Real.log r)))
      nlinarith

-- Local estimates pass through coordinate changes and can be made uniform on compact sets.
private def LocallyControlled (U : Set ℂ) (v : BoundedBeltrami → ℂ → ℂ) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ∃ C > 0, ball x r ⊆ U ∧
    (∀ ν z, z ∈ ball x r → ‖v ν z‖ ≤ C * ‖ν‖) ∧
    (∀ ν z w, z ∈ ball x r → w ∈ ball x r →
      ‖v ν z - v ν w‖ ≤ C * ‖ν‖ * logModulus (dist z w))

private theorem locallyControlled_logLipschitz {U : Set ℂ} {v : BoundedBeltrami → ℂ → ℂ}
    (h : LocallyControlled U v) : LogLipschitzBound U v := by
  classical
  intro K hK hKU
  choose r hr C hC hsub hnorm hdist using fun x : K => h x (hKU x.2)
  let V := fun x : K => ball x.1 (r x)
  have hcover : K ⊆ ⋃ x : K, V x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  have hcover' : K ⊆ ⋃ x : t, V x.1 := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x : t => V x.1) (fun _ => isOpen_ball) hcover'
  let D := 1 + ∑ x ∈ t, C x
  have hD : 0 < D := by
    dsimp [D]
    linarith [Finset.sum_nonneg (s := t) fun i _ => (hC i).le]
  refine ⟨D, hD, δ, hδ, fun ν z w hz _ _ hd => ?_⟩
  obtain ⟨x, hzx⟩ := hball z hz
  have hz' := hzx (mem_ball_self hδ)
  have hw' := hzx (mem_ball.mpr ((dist_comm w z).trans_lt hd))
  have hCx : C x.1 ≤ D := by
    dsimp [D]
    linarith [Finset.single_le_sum (f := C) (fun i _ => (hC i).le) x.2]
  calc
    _ ≤ C x.1 * ‖ν‖ * logModulus (dist z w) := hdist _ _ _ _ hz' hw'
    _ ≤ _ := by
      calc
        _ ≤ D * ‖ν‖ * logModulus (dist z w) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCx (norm_nonneg ν))
            (by unfold logModulus; positivity)
        _ = _ := by unfold logModulus; ring

private theorem local_add {U : Set ℂ} {v w : BoundedBeltrami → ℂ → ℂ}
    (hv : LocallyControlled U v) (hw : LocallyControlled U w) :
    LocallyControlled U (fun ν z => v ν z + w ν z) := by
  intro z hz
  obtain ⟨a, ha, C, hC, hUa, hva, hvv⟩ := hv z hz
  obtain ⟨b, hb, D, hD, _, hwa, hww⟩ := hw z hz
  have h₁ : ball z (min a b) ⊆ ball z a := ball_subset_ball (min_le_left ..)
  have h₂ : ball z (min a b) ⊆ ball z b := ball_subset_ball (min_le_right ..)
  refine ⟨min a b, lt_min ha hb, C + D, by positivity, h₁.trans hUa, ?_, ?_⟩
  · intro ν x hx
    calc
      _ ≤ ‖v ν x‖ + ‖w ν x‖ := norm_add_le _ _
      _ ≤ C * ‖ν‖ + D * ‖ν‖ := add_le_add (hva ν x (h₁ hx)) (hwa ν x (h₂ hx))
      _ = _ := by ring
  · intro ν x y hx hy
    rw [show v ν x + w ν x - (v ν y + w ν y) = (v ν x - v ν y) + (w ν x - w ν y) by ring]
    calc
      _ ≤ ‖v ν x - v ν y‖ + ‖w ν x - w ν y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hvv ν x y (h₁ hx) (h₁ hy)) (hww ν x y (h₂ hx) (h₂ hy))
      _ = _ := by ring

private theorem transform_local (c : SphereCoordinate) :
    LocallyControlled univ (fun ν => transform (localData ν c)) := by
  intro a _
  let R := ‖a‖ + 1
  let D := 2 * (R + 3) + (14 + 4 * |Real.log (R + 3)|)
  have hb {z : ℂ} (hz : z ∈ ball a (1 / 3)) : ‖z‖ ≤ R := by
    rw [mem_ball, dist_eq_norm] at hz
    have h := norm_add_le (z - a) a
    rw [sub_add_cancel] at h
    dsimp [R]
    linarith
  refine ⟨1 / 3, by norm_num, D, by dsimp [D, R]; positivity, subset_univ _, ?_, ?_⟩
  · intro ν z hz
    apply (transform_norm_bound (data_supported c ν)
      (norm_nonneg ν) (data_bound ν c) z).trans
    dsimp [D]
    gcongr
    linarith [hb hz, abs_nonneg (Real.log (R + 3))]
  · intro ν z w hz hw
    by_cases hz' : z = w
    · simp [hz', logModulus]
    have hsmall : dist z w < 1 := by
      have hz := mem_ball.mp hz
      have hw := mem_ball.mp hw
      linarith [dist_triangle z a w, dist_comm a w]
    have h := cauchy_log_modulus (data_measurable ν c).aestronglyMeasurable (data_supported c ν)
      (norm_nonneg ν) (data_bound ν c) (by dsimp [R]; positivity) (hb hz) (dist_pos.mpr hz') hsmall
    unfold logModulus
    refine h.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg ν)
    dsimp [D, R]
    linarith [norm_nonneg a]

private theorem local_mul_comp {U : Set ℂ} {v : BoundedBeltrami → ℂ → ℂ} {f a : ℂ → ℂ}
    (hv : LocallyControlled univ v) (hU : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℂ 1 f x) (ha : ∀ x ∈ U, ContDiffAt ℂ 1 a x) :
    LocallyControlled U (fun ν z => a z * v ν (f z)) := by
  intro x hx
  obtain ⟨r, hr, C, hC, _, hCv, hCd⟩ := hv (f x) trivial
  obtain ⟨Kf, sf, hsf, hLf⟩ := (hf x hx).exists_lipschitzOnWith
  obtain ⟨Ka, sa, hsa, hLa⟩ := (ha x hx).exists_lipschitzOnWith
  have ht : ∀ᶠ z in 𝓝 x, z ∈ U ∧ z ∈ sf ∧ z ∈ sa ∧ f z ∈ ball (f x) r ∧
      ‖a z‖ < ‖a x‖ + 1 := by
    filter_upwards [hU.mem_nhds hx, hsf, hsa,
      (hf x hx).continuousAt (ball_mem_nhds _ hr),
      (ha x hx).continuousAt.norm (gt_mem_nhds (by linarith : ‖a x‖ < ‖a x‖ + 1))]
      with z hz hzf hza hff haa using ⟨hz, hzf, hza, hff, haa⟩
  obtain ⟨s, hs, hball⟩ := eventually_nhds_iff_ball.mp ht
  let L : ℝ := (Kf : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let t := min s (1 / (2 * L))
  have ht0 : 0 < t := lt_min hs (by positivity)
  have hsub : ball x t ⊆ ball x s := ball_subset_ball (min_le_left ..)
  let D := (‖a x‖ + 1) * C * L * (1 + |Real.log L|) + C * (Ka : ℝ) + (‖a x‖ + 1) * C
  refine ⟨t, ht0, D, by dsimp [D]; positivity, fun z hz => (hball z (hsub hz)).1, ?_, ?_⟩
  · intro ν z hz
    obtain ⟨_, _, _, hfz, haz⟩ := hball z (hsub hz)
    rw [norm_mul]
    calc
      _ ≤ (‖a x‖ + 1) * (C * ‖ν‖) := mul_le_mul haz.le (hCv _ _ hfz)
        (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg ν)
        dsimp [D]
        linarith [show 0 ≤ (‖a x‖ + 1) * C * L * (1 + |Real.log L|) by positivity,
          show 0 ≤ C * (Ka : ℝ) by positivity]
  · intro ν z w hz hw
    obtain ⟨_, hzf, hza, hfz, haz⟩ := hball z (hsub hz)
    obtain ⟨_, hwf, hwa, hfw, _⟩ := hball w (hsub hw)
    by_cases he : z = w
    · simp [he, logModulus]
    have hdist := hLf.dist_le_mul z hzf w hwf
    have hdist' := hLa.dist_le_mul z hza w hwa
    have hs' : L * dist z w ≤ 1 := by
      have hz := mem_ball.mp hz
      have hw := mem_ball.mp hw
      have hzw : dist z w ≤ 2 * (1 / (2 * L)) := by
        have ht' : t ≤ 1 / (2 * L) := min_le_right .. 
        linarith [dist_triangle z x w, dist_comm x w]
      calc
        _ ≤ L * (2 * (1 / (2 * L))) := mul_le_mul_of_nonneg_left hzw hL.le
        _ = _ := by field_simp
    have hm := logModulus_scale hL (dist_pos.mpr he) dist_nonneg
      (hdist.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) dist_nonneg)) hs'
    have hbase : dist z w ≤ logModulus (dist z w) := by
      unfold logModulus
      exact le_mul_of_one_le_right dist_nonneg (by linarith [abs_nonneg (Real.log (dist z w))])
    rw [show a z * v ν (f z) - a w * v ν (f w) =
      a z * (v ν (f z) - v ν (f w)) + (a z - a w) * v ν (f w) by ring]
    calc
      _ ≤ ‖a z * (v ν (f z) - v ν (f w))‖ + ‖(a z - a w) * v ν (f w)‖ := norm_add_le _ _
      _ ≤ (‖a x‖ + 1) * (C * ‖ν‖ * (L * (1 + |Real.log L|) * logModulus (dist z w))) +
          ((Ka : ℝ) * logModulus (dist z w)) * (C * ‖ν‖) := by
        rw [norm_mul, norm_mul]
        apply add_le_add
        · exact mul_le_mul haz.le
            ((hCd _ _ _ hfz hfw).trans (mul_le_mul_of_nonneg_left hm (by positivity)))
            (norm_nonneg _) (by positivity)
        · exact mul_le_mul (by
              rw [← dist_eq_norm]
              exact hdist'.trans (mul_le_mul_of_nonneg_left hbase (by positivity)))
            (hCv _ _ hfw) (norm_nonneg _) (by unfold logModulus; positivity)
      _ ≤ _ := by
        have heq :
            D * ‖ν‖ * logModulus (dist z w) -
              ((‖a x‖ + 1) * (C * ‖ν‖ * (L * (1 + |Real.log L|) * logModulus (dist z w))) +
                ((Ka : ℝ) * logModulus (dist z w)) * (C * ‖ν‖)) =
            (‖a x‖ + 1) * C * ‖ν‖ * logModulus (dist z w) := by dsimp [D]; ring
        exact sub_nonneg.mp (heq.symm ▸ by unfold logModulus; positivity)


private theorem norm_inverted_transform_le (ν : BoundedBeltrami) (c : SphereCoordinate)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖invertDecaying (transform (localData ν c)) z‖ ≤ 8 * ‖ν‖ := by
  by_cases he : z = 0
  · simp [he, invertDecaying]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr he
  rw [invertDecaying, norm_mul, norm_neg, norm_pow]
  calc
    _ ≤ ‖z‖ ^ 2 * (2 * (‖z⁻¹‖ + 3) * ‖ν‖) := by
      gcongr
      exact transform_norm_bound (data_supported c ν)
        (norm_nonneg ν) (data_bound ν c) _
    _ = 2 * (‖z‖ + 3 * ‖z‖ ^ 2) * ‖ν‖ := by rw [norm_inv]; field_simp
    _ ≤ _ := by
      gcongr
      nlinarith [sq_nonneg (1 - ‖z‖), mul_nonneg hp.le (sub_nonneg.mpr hz)]

private theorem inverted_transform_deriv_bound (ν : BoundedBeltrami) (c : SphereCoordinate)
    {z : ℂ} (hz : z ∈ ball 0 (1 / 32)) :
    ‖deriv (invertDecaying (transform (localData ν c))) z‖ ≤ 256 * ‖ν‖ := by
  have hR : (0 : ℝ) < 1 / 32 := by norm_num
  have hDiff : DiffContOnCl ℂ (invertDecaying (transform (localData ν c))) (ball z (1 / 32)) :=
    ⟨(invert_transform_holomorphic_near_zero ν c).mono (by
        intro w hw
        have hw := mem_ball.mp hw
        have hz := mem_ball.mp hz
        apply mem_ball.mpr
        linarith [dist_triangle w z 0]),
      (invert_transform_continuous ν c).continuousOn⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hDiff
    (C := 8 * ‖ν‖) (fun w hw => norm_inverted_transform_le ν c (by
      have hw := mem_sphere.mp hw
      have hz := mem_ball.mp hz
      rw [← dist_zero_right]
      linarith [dist_triangle w z 0]))
  convert h using 1
  ring

private theorem invert_local (c : SphereCoordinate) :
    LocallyControlled univ (fun ν => invertDecaying (transform (localData ν c))) := by
  intro x _
  by_cases hx : x = 0
  · subst x
    refine ⟨1 / 32, by norm_num, 256, by norm_num, subset_univ _, ?_, ?_⟩
    · intro ν z hz
      exact (norm_inverted_transform_le ν c (by
        have h := mem_ball_zero_iff.mp hz
        linarith)).trans (by gcongr; norm_num)
    · intro ν z w hz hw
      have hd (p : ℂ) (hp : p ∈ ball (0 : ℂ) (1 / 32)) :
          DifferentiableAt ℂ (invertDecaying (transform (localData ν c))) p :=
        (invert_transform_holomorphic_near_zero ν c).differentiableAt
          (isOpen_ball.mem_nhds (by
            have hp := mem_ball.mp hp
            exact mem_ball.mpr (by linarith)))
      have h := (convex_ball (0 : ℂ) (1 / 32)).norm_image_sub_le_of_norm_deriv_le
        hd (fun _ h => inverted_transform_deriv_bound ν c h) hw hz
      change ‖_‖ ≤ _
      refine h.trans ?_
      rw [← dist_eq_norm]
      unfold logModulus
      nlinarith [mul_nonneg (mul_nonneg (norm_nonneg ν) (dist_nonneg (x := z) (y := w)))
        (abs_nonneg (Real.log (dist z w)))]
  · obtain ⟨r, hr, C, hC, _, hN, hD⟩ := local_mul_comp (U := {0}ᶜ)
      (f := fun z : ℂ => z⁻¹) (a := fun z => -(z ^ 2)) (transform_local c)
      isClosed_singleton.isOpen_compl
      (fun z hz => contDiffAt_inv (𝕜 := ℂ) (show z ≠ 0 from hz))
      (fun z _ => (contDiffAt_id.pow 2).neg) x hx
    exact ⟨r, hr, C, hC, subset_univ _, hN, hD⟩

private theorem solution_local (c : SphereCoordinate) :
    LocallyControlled univ (fun ν => sphereVectorIn c (solution ν)) := by
  cases c with
  | finite => exact local_add (transform_local .finite) (invert_local .reciprocal)
  | reciprocal =>
    simp only [reciprocal_solution]
    exact local_add (transform_local .reciprocal) (invert_local .finite)

theorem solution_standard_modulus (c : SphereCoordinate) :
    LogLipschitzBound univ (fun ν => sphereVectorIn c (solution ν)) :=
  locallyControlled_logLipschitz (solution_local c)


open private homeChart_equiv holomorphic_id transition_deriv_ne_zero
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private def chartOverlap (e : OpenPartialHomeomorph S ℂ) (c : SphereCoordinate) :=
  e.target ∩ e.symm ⁻¹' (standardChart c).source

private theorem overlap_open (e : OpenPartialHomeomorph S ℂ) (c : SphereCoordinate) :
    IsOpen (chartOverlap e c) := e.isOpen_inter_preimage_symm (standardChart c).open_source

private theorem transition_germ (e : OpenPartialHomeomorph S ℂ)
    (he : ∀ p ∈ e.source, GermSpec.ConformalChartAt (M := .sphere) e p)
    (c : SphereCoordinate) {z : ℂ} (hz : z ∈ chartOverlap e c) :
    D12Complex.HolomorphicGermAt (standardChart c ∘ e.symm) z ∧
      deriv (standardChart c ∘ e.symm) z ≠ 0 := by
  let p := e.symm z
  have hp : p ∈ e.source := e.map_target hz.1
  have hc : p ∈ (standardChart c).source := hz.2
  have hc' := standard_conformal (M := .sphere) c hc
  have hAB := (Germs.conformal_chart_change (M := .sphere) (N := .sphere)
    e (standardChart c) holomorphic_id (mem_univ p) (he p hp) hc').1
  have hBA := (Germs.conformal_chart_change (M := .sphere) (N := .sphere)
    (standardChart c) e holomorphic_id (mem_univ p) hc' (he p hp)).1
  have hne := transition_deriv_ne_zero hp hc hAB hBA
  have hpz : e p = z := e.right_inv hz.1
  exact ⟨hpz ▸ hAB, hpz ▸ hne⟩

private theorem finite_standard_source (p : S) :
    p ∈ (standardChart .finite).source ↔ p ≠ sphereInfty := Iff.rfl

private theorem reciprocal_eq_inv_finite {p : S} (hp : p ∈ (standardChart .finite).source) :
    standardChart .reciprocal p = (standardChart .finite p)⁻¹ := by
  have h := (standardChart .finite).left_inv hp
  change sphereFinite (standardChart .finite p) = p at h
  conv_lhs => rw [← h]
  rfl

private theorem vector_pull_standard_agrees (e : OpenPartialHomeomorph S ℂ)
    (he : ∀ p ∈ e.source, GermSpec.ConformalChartAt (M := .sphere) e p)
    (c : SphereCoordinate) {z : ℂ} (hz : z ∈ chartOverlap e c) (X : SphereVectorField) :
    vectorInChart e X z = planeVectorPull (standardChart c ∘ e.symm) (sphereVectorIn c X) z := by
  let p := e.symm z
  have hchosen (d : SphereCoordinate) (hd : GermSpec.chosenChart .sphere p = d) :
      vectorInChart e X z =
        planeVectorPull (standardChart d ∘ e.symm) (sphereVectorIn d X) z := by
    unfold vectorInChart
    change planeVectorPull (GermSpec.chart (GermSpec.chosenChart .sphere p) ∘ e.symm)
      (sphereVectorIn (GermSpec.chosenChart .sphere p) X) z = _
    rw [hd, ← homeChart_equiv (M := .sphere) d]
    rfl
  cases c with
  | finite =>
    apply hchosen
    have hn := (finite_standard_source p).mp hz.2
    simp [GermSpec.chosenChart, DegreeDefsSpec.degreeCoordinate, hn]
  | reciprocal =>
    by_cases hp : p = sphereInfty
    · apply hchosen
      simp [GermSpec.chosenChart, DegreeDefsSpec.degreeCoordinate, hp]
    have hp' := (finite_standard_source p).mpr hp
    have hpz : z ∈ chartOverlap e .finite := ⟨hz.1, hp'⟩
    let F : ℂ → ℂ := standardChart .finite ∘ e.symm
    let G : ℂ → ℂ := standardChart .reciprocal ∘ e.symm
    have heq : G =ᶠ[𝓝 z] fun w => (F w)⁻¹ := by
      filter_upwards [(overlap_open e .finite).mem_nhds hpz] with w hw
      exact reciprocal_eq_inv_finite hw.2
    have hG : G z = (F z)⁻¹ := heq.eq_of_nhds
    have hG0 : G z ≠ 0 := by
      intro h0
      have hi := (standardChart .reciprocal).left_inv hz.2
      change D12Complex.infinityParametrization (G z) = p at hi
      rw [h0, D12Complex.infinityParametrization_zero] at hi
      exact hp hi.symm
    have hF0 : F z ≠ 0 := by intro h; exact hG0 (by simp [hG, h])
    have hderiv := heq.deriv_eq
    rw [deriv_fun_inv'' (show DifferentiableAt ℂ F z from (transition_germ e he .finite hpz).1.differentiableAt) hF0] at hderiv
    rw [hchosen .finite (by simp [GermSpec.chosenChart, DegreeDefsSpec.degreeCoordinate, hp])]
    change X.finite (F z) / deriv F z =
      (if G z = 0 then X.atInfinity else -(G z ^ 2) * X.finite (G z)⁻¹) / deriv G z
    rw [ite_eq_right hG0, hG, inv_inv, hderiv, inv_pow]
    field_simp

theorem solution_chart_modulus (e : OpenPartialHomeomorph S ℂ)
    (he : ∀ p ∈ e.source, GermSpec.ConformalChartAt (M := .sphere) e p) :
    LogLipschitzBound e.target (fun ν => vectorInChart e (solution ν)) := by
  apply locallyControlled_logLipschitz
  intro z hz
  let c := GermSpec.chosenChart .sphere (e.symm z)
  have hc : z ∈ chartOverlap e c := by
    refine ⟨hz, ?_⟩
    rw [show (standardChart c).source = (GermSpec.chart c).source from
      congrArg PartialEquiv.source (homeChart_equiv (M := .sphere) c)]
    exact Germs.chart_valid .sphere _
  let f : ℂ → ℂ := standardChart c ∘ e.symm
  let a : ℂ → ℂ := fun w => (deriv f w)⁻¹
  have hdiff (w : ℂ) (hw : w ∈ chartOverlap e c) : ContDiffAt ℂ ∞ f w :=
    by
      obtain ⟨W, hwW, hW⟩ := (transition_germ e he c hw).1
      have hDiff : DifferentiableOn ℂ f W := fun w hw => (hW.2 w hw).differentiableWithinAt
      exact (hDiff.analyticAt (hW.1.mem_nhds hwW)).contDiffAt
  have ha (w : ℂ) (hw : w ∈ chartOverlap e c) : ContDiffAt ℂ 1 a w := by
    have h' : ContDiffAt ℂ 1 (deriv f) w := by
      simpa using (hdiff w hw).derivWithin (m := 1) (by simp)
    exact (contDiffAt_inv ℂ (transition_germ e he c hw).2).comp w h'
  obtain ⟨r, hr, C, hC, hsub, hN, hD⟩ := local_mul_comp (f := f) (a := a)
    (solution_local c) (overlap_open e c) (fun w hw => (hdiff w hw).of_le (by simp)) ha z hc
  have eq (ν : BoundedBeltrami) (w : ℂ) (hw : w ∈ ball z r) :
      vectorInChart e (solution ν) w = a w * sphereVectorIn c (solution ν) (f w) := by
    rw [vector_pull_standard_agrees e he c (hsub hw)]
    change _ / deriv f w = _
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨r, hr, C, hC, fun w hw => (hsub hw).1, ?_, ?_⟩
  · intro ν w hw
    dsimp only
    rw [eq ν w hw]
    exact hN ν w hw
  · intro ν w y hw hy
    dsimp only
    rw [eq ν w hw, eq ν y hy]
    exact hD ν w y hw hy


open TopologicalSpace (Opens)
open private pairing_eq_global partial_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open private smooth_test_identity locallyIntegrable_of_l2 from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private theorem dbar_support (f : ℂ → ℂ) : tsupport (planeDbar f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  simp [planeDbar, planePartial, wirtingerBar, fderiv_of_notMem_tsupport ℝ h]

private theorem dbar_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeDbar f) :=
  ((partial_smooth hf 1).add ((contDiff_const (c := Complex.I)).mul
    (partial_smooth hf Complex.I))).div_const 2

private theorem partial_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (e : ℂ) :
    planePartial e (f + g) z = planePartial e f z + planePartial e g z := by
  simp [planePartial, fderiv_add hf hg]

private theorem dbar_add {f g : ℂ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    planeDbar (f + g) = planeDbar f + planeDbar g := by
  funext z
  simp [planeDbar, wirtingerBar, partial_add (hf z) (hg z), Pi.add_apply]
  ring

private theorem weakDbar_restrict {U V : Set ℂ} {f g : ℂ → ℂ} (h : HasWeakDbar V f g)
    (hU : IsOpen U) (hUV : U ⊆ V) : HasWeakDbar U f g := by
  refine ⟨hU, h.2.1.mono_set hUV, h.2.2.1.mono_set hUV, ?_⟩
  intro φ hφ
  have hφ' := (subset_tsupport _).trans hφ
  have hdφ := (subset_tsupport _).trans ((dbar_support φ).trans hφ)
  rw [pairing_eq_global hU.measurableSet hφ', pairing_eq_global hU.measurableSet hdφ,
    ← pairing_eq_global h.1.measurableSet (hφ'.trans hUV),
    ← pairing_eq_global h.1.measurableSet (hdφ.trans hUV)]
  exact h.2.2.2 φ (hφ.trans hUV)

-- Transfer the weak identities across inversion on the punctured plane.
private def inversionChart : OpenPartialHomeomorph ℂ ℂ where
  toFun := fun z => z⁻¹
  invFun := fun z => z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' _ h := inv_ne_zero h
  map_target' _ h := inv_ne_zero h
  left_inv' _ _ := inv_inv _
  right_inv' _ _ := inv_inv _
  open_source := isClosed_singleton.isOpen_compl
  open_target := isClosed_singleton.isOpen_compl
  continuousOn_toFun := fun _ hz => (continuousAt_inv₀ hz).continuousWithinAt
  continuousOn_invFun := fun _ hz => (continuousAt_inv₀ hz).continuousWithinAt

private theorem inversion_conformal : QcweakSpec.ConformalPlaneCoordinate inversionChart :=
  ⟨fun _ hz => (differentiableAt_inv hz).differentiableWithinAt,
   fun _ hz => (differentiableAt_inv hz).differentiableWithinAt⟩

private def inverseData (ν : BoundedBeltrami) (c : SphereCoordinate) :=
  planeBeltramiPull (fun z : ℂ => z⁻¹) (localData ν c)

private theorem inverseData_zero_near_origin (ν : BoundedBeltrami) (c : SphereCoordinate) {z : ℂ}
    (hz : z ∈ ball 0 (1 / 8)) : inverseData ν c z = 0 := by
  by_cases h0 : z = 0
  · simp [h0, inverseData, planeBeltramiPull, beltramiPullValue, deriv_inv]
  · have hp := norm_pos_iff.mpr h0
    have hs : z⁻¹ ∉ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff, norm_inv, not_le, lt_inv_comm₀ (by norm_num) hp]
      have hh := mem_ball_zero_iff.mp hz
      norm_num at hh ⊢
      linarith
    simp [inverseData, planeBeltramiPull, beltramiPullValue,
      notMem_support.mp (fun h => hs (data_supported c ν h))]

private theorem inversion_weak_dbar_punctured (ν : BoundedBeltrami) (c : SphereCoordinate) :
    HasWeakDbar ({0}ᶜ : Set ℂ) (invertDecaying (transform (localData ν c))) (inverseData ν c) := by
  have hweak := weakDbar_restrict (data_transform_weak ν c).1
    (U := ({0}ᶜ : Set ℂ)) isClosed_singleton.isOpen_compl (subset_univ _)
  have h := Qcweak.vector_dbar inversionChart inversion_conformal hweak
  have he : planeVectorPull (inversionChart : ℂ → ℂ) (transform (localData ν c)) =
      invertDecaying (transform (localData ν c)) := by
    funext z
    change transform (localData ν c) z⁻¹ / deriv (fun z : ℂ => z⁻¹) z = _
    simp [deriv_inv, div_eq_mul_inv, invertDecaying, mul_comm]
  rw [he] at h
  exact h


private theorem punctured_restrict :
    planeArea.restrict ({0}ᶜ : Set ℂ) = planeArea := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_nonzero

private theorem inverseData_locallyIntegrable (ν : BoundedBeltrami) (c : SphereCoordinate) :
    LocallyIntegrable (inverseData ν c) planeArea := by
  intro z
  by_cases hz : z = 0
  · subst z
    refine ⟨ball 0 (1 / 8), ball_mem_nhds _ (by norm_num), ?_⟩
    apply (integrableOn_zero : IntegrableOn (0 : ℂ → ℂ) _ planeArea).congr_fun
      (fun _ hw => (inverseData_zero_near_origin ν c hw).symm) measurableSet_ball
  · have h := (inversion_weak_dbar_punctured ν c).2.2.1 z hz
    rwa [isClosed_singleton.isOpen_compl.nhdsWithin_eq hz] at h

private theorem integral_mul_test {f g : ℂ → ℂ} (hf : LocallyIntegrable f planeArea)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun z => f z * g z) planeArea :=
  hf.integrable_smul_right_of_hasCompactSupport hg hgc

private def weakTestSplitBump : ContDiffBump (0 : ℂ) where
  rIn := 1 / 32
  rOut := 1 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def weakTestSplit (φ : PlaneTest (⊤ : Opens ℂ) ℂ) : PlaneTest (⊤ : Opens ℂ) ℂ where
  toFun z := (weakTestSplitBump z : ℂ) * φ z
  contDiff' := (Complex.ofRealCLM.contDiff.comp weakTestSplitBump.contDiff).mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
    tsupport_mul_subset_right
  tsupport_subset' := subset_univ _

private theorem weakTestSplit_near (φ : PlaneTest (⊤ : Opens ℂ) ℂ) :
    tsupport (weakTestSplit φ : ℂ → ℂ) ⊆ ball 0 (1 / 8) := by
  apply tsupport_mul_subset_left.trans
  refine (closure_minimal ?_ (isClosed_closedBall (x := (0 : ℂ)) (ε := weakTestSplitBump.rOut))).trans ?_
  · intro x hx
    have h : x ∈ support (weakTestSplitBump : ℂ → ℝ) := by
      intro h
      exact hx (by simp [h])
    simpa [weakTestSplitBump.support_eq] using ball_subset_closedBall
      (show x ∈ ball 0 weakTestSplitBump.rOut from weakTestSplitBump.support_eq ▸ h)
  · exact closedBall_subset_ball (by norm_num [weakTestSplitBump] : weakTestSplitBump.rOut < (1 / 8 : ℝ))

private theorem weakTestSplit_far (φ : PlaneTest (⊤ : Opens ℂ) ℂ) :
    tsupport ((φ - weakTestSplit φ : PlaneTest (⊤ : Opens ℂ) ℂ) : ℂ → ℂ) ⊆ {0}ᶜ := by
  intro x hx h0
  have hx0 : x = 0 := h0
  subst x
  have he : ball (0 : ℂ) weakTestSplitBump.rIn ⊆
      (support ((φ - weakTestSplit φ : PlaneTest (⊤ : Opens ℂ) ℂ) : ℂ → ℂ))ᶜ := by
    intro x hx
    have h1 := weakTestSplitBump.one_of_mem_closedBall (ball_subset_closedBall hx)
    show ¬ _
    intro hs
    exact hs (by
      change φ x - (weakTestSplitBump x : ℂ) * φ x = 0
      simp [h1])
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.mp hx _ (ball_mem_nhds _ weakTestSplitBump.rIn_pos)
  exact he hz1 hz2


private theorem dbar_holomorphic {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℂ v z) :
    planeDbar v z = 0 := by
  rw [planeDbar, wirtingerBar, planePartial, planePartial,
    hv.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
  change (1 * deriv v z + Complex.I * (Complex.I * deriv v z)) / 2 = 0
  linear_combination (deriv v z / 2) * Complex.I_sq

private theorem local_holomorphic_dbar_test {v : ℂ → ℂ} (hv : Continuous v)
    (h : DifferentiableOn ℂ v (ball 0 (1 / 8))) (φ : PlaneTest (⊤ : Opens ℂ) ℂ)
    (hφ : tsupport (φ : ℂ → ℂ) ⊆ ball 0 (1 / 8)) :
    (∫ z, v z * planeDbar φ z ∂planeArea) = 0 := by
  let K := tsupport (φ : ℂ → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  have hs (z : ℂ) (hz : z ∈ K) : ContDiffAt ℝ 1 v z :=
    (show AnalyticAt ℝ v z from (h.analyticAt (isOpen_ball.mem_nhds (hφ hz))).restrictScalars).contDiffAt
  have hp (e : ℂ) := smooth_test_identity φ (K := K) rfl hs e
  have hdi (e : ℂ) : IntegrableOn (fun z => v z * planePartial e φ z) K planeArea :=
    (integral_mul_test hv.locallyIntegrable (partial_smooth φ.contDiff e).continuous
      (φ.hasCompactSupport.fderiv_apply ℝ e)).integrableOn
  have hli (e : ℂ) : IntegrableOn (fun z => planePartial e v z * φ z) K planeArea := by
    have hc : ContinuousOn (planePartial e v) K := fun z hz =>
      ((hs z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const |>.continuousWithinAt
    exact (hc.mul φ.continuous.continuousOn).integrableOn_compact hK
  have hleft :
      (∫ z in K, planeDbar v z * φ z ∂planeArea) =
        ((∫ z in K, planePartial 1 v z * φ z ∂planeArea) +
         Complex.I * ∫ z in K, planePartial Complex.I v z * φ z ∂planeArea) / 2 := by
    simp only [planeDbar, wirtingerBar]
    have he : (fun z => ((planePartial 1 v z + Complex.I * planePartial Complex.I v z) / 2) * φ z) =
        fun z => (planePartial 1 v z * φ z + Complex.I * (planePartial Complex.I v z * φ z)) / 2 := by
      funext z
      ring
    rw [he, integral_div, integral_add (hli 1) ((hli Complex.I).const_mul _), integral_const_mul]
  have hright :
      (∫ z in K, v z * planeDbar φ z ∂planeArea) =
        ((∫ z in K, v z * planePartial 1 φ z ∂planeArea) +
         Complex.I * ∫ z in K, v z * planePartial Complex.I φ z ∂planeArea) / 2 := by
    simp only [planeDbar, wirtingerBar]
    have he : (fun z => v z * ((planePartial 1 φ z + Complex.I * planePartial Complex.I φ z) / 2)) =
        fun z => (v z * planePartial 1 φ z + Complex.I * (v z * planePartial Complex.I φ z)) / 2 := by
      funext z
      ring
    rw [he, integral_div, integral_add (hdi 1) ((hdi Complex.I).const_mul _), integral_const_mul]
  have hz : (∫ z in K, planeDbar v z * φ z ∂planeArea) = 0 := by
    rw [setIntegral_congr_fun hK.measurableSet (g := fun _ => (0 : ℂ)) (by
      intro z hz
      dsimp only
      rw [dbar_holomorphic (h.differentiableAt (isOpen_ball.mem_nhds (hφ hz))), zero_mul])]
    simp
  have heq : (∫ z in K, v z * planeDbar φ z ∂planeArea) =
      (∫ z, v z * planeDbar φ z ∂planeArea) :=
    pairing_eq_global hK.measurableSet ((subset_tsupport _).trans (dbar_support φ))
  rw [← heq, hright]
  rw [hleft, hp 1, hp Complex.I] at hz
  linear_combination -hz

-- Split a test with a fixed bump between the holomorphic disk and the punctured plane.
private theorem glue_test_identities {f g : ℂ → ℂ} (hf : LocallyIntegrable f planeArea)
    (hg : LocallyIntegrable g planeArea) {D : (ℂ → ℂ) → ℂ → ℂ}
    (hD : ∀ φ : PlaneTest (⊤ : Opens ℂ) ℂ, Continuous (D φ) ∧ HasCompactSupport (D φ))
    (hadd : ∀ φ ψ : PlaneTest (⊤ : Opens ℂ) ℂ, D (φ + ψ : PlaneTest (⊤ : Opens ℂ) ℂ) =
      D φ + D ψ)
    (hnear : ∀ φ : PlaneTest (⊤ : Opens ℂ) ℂ, tsupport (φ : ℂ → ℂ) ⊆ ball 0 (1 / 8) →
      (∫ z, g z * φ z ∂planeArea) = -(∫ z, f z * D φ z ∂planeArea))
    (hfar : ∀ φ : PlaneTest (⊤ : Opens ℂ) ℂ, tsupport (φ : ℂ → ℂ) ⊆ {0}ᶜ →
      (∫ z, g z * φ z ∂planeArea) = -(∫ z, f z * D φ z ∂planeArea))
    (φ : PlaneTest (⊤ : Opens ℂ) ℂ) :
    (∫ z, g z * φ z ∂planeArea) = -(∫ z, f z * D φ z ∂planeArea) := by
  let ψ := weakTestSplit φ
  let χ := φ - ψ
  have hs : ψ + χ = φ := add_sub_cancel _ _
  have h1 := hnear ψ (weakTestSplit_near φ)
  have h2 := hfar χ (weakTestSplit_far φ)
  conv_lhs => rw [← hs]
  conv_rhs => rw [← hs, hadd]
  change (∫ z, g z * (ψ z + χ z) ∂planeArea) = -(∫ z, f z * (D ψ z + D χ z) ∂planeArea)
  simp_rw [mul_add]
  rw [integral_add (integral_mul_test hg ψ.continuous ψ.hasCompactSupport)
    (integral_mul_test hg χ.continuous χ.hasCompactSupport),
    integral_add (integral_mul_test hf (hD ψ).1 (hD ψ).2)
      (integral_mul_test hf (hD χ).1 (hD χ).2), h1, h2]
  ring

private theorem inversion_weak_dbar (ν : BoundedBeltrami) (c : SphereCoordinate) :
    HasWeakDbar univ (invertDecaying (transform (localData ν c))) (inverseData ν c) := by
  have hv := invert_transform_continuous ν c
  have hg := inverseData_locallyIntegrable ν c
  refine ⟨isOpen_univ, hv.locallyIntegrable.locallyIntegrableOn _, hg.locallyIntegrableOn _, ?_⟩
  intro φ _
  simp only [planeTestPairing, Measure.restrict_univ]
  apply glue_test_identities hv.locallyIntegrable hg
    (D := planeDbar) (fun ψ => ⟨(dbar_smooth ψ.contDiff).continuous,
      ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (dbar_support ψ)⟩)
    (fun ψ χ => dbar_add (ψ.contDiff.differentiable (by simp)) (χ.contDiff.differentiable (by simp)))
  · intro ψ hψ
    rw [local_holomorphic_dbar_test hv (invert_transform_holomorphic_near_zero ν c) ψ hψ, neg_zero]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hz : z ∈ ball 0 (1 / 8)
    · simp [inverseData_zero_near_origin ν c hz]
    · rw [notMem_support.mp (fun h => hz (hψ (subset_tsupport _ h))), mul_zero]
      rfl
  · intro ψ hψ
    have h := (inversion_weak_dbar_punctured ν c).2.2.2 ψ hψ
    simpa only [planeTestPairing, punctured_restrict] using h


private theorem weakDbar_add_fields {f g a b : ℂ → ℂ}
    (hf : HasWeakDbar univ f a) (hg : HasWeakDbar univ g b) :
    HasWeakDbar univ (f + g) (a + b) := by
  refine ⟨isOpen_univ, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, ?_⟩
  intro φ hφ
  have hA := hf.2.2.2 φ hφ
  have hB := hg.2.2.2 φ hφ
  simp only [planeTestPairing, Measure.restrict_univ] at hA hB ⊢
  have h₁ {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
    integral_mul_test (locallyIntegrableOn_univ.mp hv) φ.continuous φ.hasCompactSupport
  have h₂ {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
    integral_mul_test (locallyIntegrableOn_univ.mp hv) (dbar_smooth φ.contDiff).continuous
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (dbar_support φ))
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (h₁ hf.2.2.1) (h₁ hg.2.2.1),
    integral_add (h₂ hf.2.1) (h₂ hg.2.1), hA, hB]
  ring

private theorem weakDbar_congr_rhs {f a b : ℂ → ℂ} (h : HasWeakDbar univ f a)
    (he : a =ᵐ[planeArea] b) : HasWeakDbar univ f b := by
  refine ⟨isOpen_univ, h.2.1, ?_, fun φ hφ => ?_⟩
  · intro z hz
    exact (h.2.2.1 z hz).congr he
  · rw [← h.2.2.2 φ hφ]
    simp only [planeTestPairing, Measure.restrict_univ]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]

private theorem split_equation_finite (ν : BoundedBeltrami) :
    localData ν .finite + inverseData ν .reciprocal =ᵐ[planeArea]
      sphereCoefficientIn .finite ν := by
  filter_upwards [ae_nonzero] with z hz
  have hz' : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hphase :
      (star (-(z⁻¹ ^ 2)⁻¹ : ℂ) / (-(z⁻¹ ^ 2)⁻¹)) *
        (star (-(z ^ 2)⁻¹ : ℂ) / (-(z ^ 2)⁻¹)) = 1 := by
    rw [inv_pow, inv_inv]
    simp only [star_neg, star_inv₀, star_pow]
    field_simp
    exact div_self (star_ne_zero.mpr hz)
  simp only [localData, inverseData, planeBeltramiPull, deriv_inv, beltramiPullValue,
    sphereCoefficientIn, Pi.add_apply, comp_apply, reciprocalCutoff, ite_eq_right hz', inv_inv]
  rw [mul_assoc (1 - cutoff z), mul_assoc (ν (sphereFinite z)), hphase, mul_one]
  ring

private theorem split_equation_reciprocal (ν : BoundedBeltrami) :
    localData ν .reciprocal + inverseData ν .finite =ᵐ[planeArea]
      sphereCoefficientIn .reciprocal ν := by
  filter_upwards [ae_nonzero] with z hz
  simp only [localData, inverseData, planeBeltramiPull, deriv_inv, beltramiPullValue,
    sphereCoefficientIn, Pi.add_apply, comp_apply, reciprocalCutoff, ite_eq_right hz]
  ring

private theorem sourceCoordinateDomain_univ (c : SphereCoordinate) :
    sourceCoordinateDomain univ c = univ := by
  simp only [sourceCoordinateDomain, preimage_univ, inter_univ]
  cases c <;> rfl

theorem solution_dbar (ν : BoundedBeltrami) : HasSphereVectorDbar univ (solution ν) ν.1 := by
  refine ⟨isOpen_univ, fun c => ?_⟩
  rw [sourceCoordinateDomain_univ]
  cases c with
  | finite =>
    exact weakDbar_congr_rhs (weakDbar_add_fields (data_transform_weak ν .finite).1
      (inversion_weak_dbar ν .reciprocal)) (split_equation_finite ν)
  | reciprocal =>
    rw [reciprocal_solution]
    exact weakDbar_congr_rhs (weakDbar_add_fields (data_transform_weak ν .reciprocal).1
      (inversion_weak_dbar ν .finite)) (split_equation_reciprocal ν)


private theorem continuousOn_locallyL2 {U : Set ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f U) : PlaneLocallyL2 U f := by
  intro K hK hKU
  let : IsFiniteMeasure (planeArea.restrict K) :=
    isFiniteMeasure_restrict.mpr (hK.measure_lt_top (μ := (volume : Measure ℂ))).ne
  have h := hf.mono hKU
  obtain ⟨M, hM⟩ := hK.bddAbove_image h.norm
  exact MemLp.of_bound (h.aestronglyMeasurable_of_isCompact hK hK.measurableSet) M
    ((ae_restrict_mem hK.measurableSet).mono fun z hz => hM (mem_image_of_mem _ hz))

private theorem locallyL2_mul_smooth {U : Set ℂ} {f a : ℂ → ℂ}
    (hf : PlaneLocallyL2 U f) (ha : ContinuousOn a U) :
    PlaneLocallyL2 U (fun z => a z * f z) := by
  intro K hK hKU
  have ha' := ha.mono hKU
  obtain ⟨M, hM⟩ := hK.bddAbove_image ha'.norm
  have hm := hf K hK hKU
  apply hm.of_le_mul (c := M) ((ha'.aestronglyMeasurable_of_isCompact hK hK.measurableSet).mul hm.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ hz)) (norm_nonneg _)

private theorem integral_mul_local_test {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : LocallyIntegrableOn f U planeArea) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ U) :
    Integrable (fun z => f z * g z) planeArea := by
  let W : Opens ℂ := ⟨U, hU⟩
  let ψ : PlaneTest W ℂ := ⟨g, hg, hgc, hgs⟩
  have h := ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℂ) hf
  change Integrable (fun z => g z * f z) planeArea at h
  simpa only [mul_comm] using h

private theorem weakPartial_restrict {U V : Set ℂ} {e : ℂ} {f g : ℂ → ℂ}
    (h : HasWeakPartial V e f g) (hU : IsOpen U) (hUV : U ⊆ V) :
    HasWeakPartial U e f g := by
  refine ⟨hU, h.2.1.mono_set hUV, h.2.2.1.mono_set hUV, ?_⟩
  intro φ hφ
  have hφ' := (subset_tsupport _).trans hφ
  have hdφ : support (planePartial e (φ : ℂ → ℂ)) ⊆ U :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ e).trans hφ)
  rw [pairing_eq_global hU.measurableSet hφ', pairing_eq_global hU.measurableSet hdφ,
    ← pairing_eq_global h.1.measurableSet (hφ'.trans hUV),
    ← pairing_eq_global h.1.measurableSet (hdφ.trans hUV)]
  exact h.2.2.2 φ (hφ.trans hUV)

private theorem weakPartial_mul_smooth {U : Set ℂ} {e : ℂ} {f g a : ℂ → ℂ}
    (h : HasWeakPartial U e f g) (ha : ContDiff ℝ ∞ a) :
    HasWeakPartial U e (fun z => a z * f z)
      (fun z => a z * g z + planePartial e a z * f z) := by
  have hUa : ContinuousOn a U := ha.continuous.continuousOn
  have hda := partial_smooth ha e
  have hclosed := h.1.isLocallyClosed
  refine ⟨h.1, h.2.1.continuousOn_mul hUa hclosed,
    (h.2.2.1.continuousOn_mul hUa hclosed).add
      (h.2.1.continuousOn_mul hda.continuous.continuousOn hclosed), ?_⟩
  intro φ hφ
  let ψ : PlaneTest (⊤ : Opens ℂ) ℂ :=
    ⟨fun z => a z * φ z, ha.mul φ.contDiff,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right,
      subset_univ _⟩
  have hm := h.2.2.2 ψ (tsupport_mul_subset_right.trans hφ)
  have hId : planePartial e ψ = fun z => planePartial e a z * φ z + a z * planePartial e φ z := by
    funext z
    change fderiv ℝ (a * (φ : ℂ → ℂ)) z e = _
    rw [fderiv_mul (ha.differentiable (by simp) z) (φ.contDiff.differentiable (by simp) z)]
    simp [planePartial]
    ring
  have h1 (v b : ℂ → ℂ) (hv : LocallyIntegrableOn v U planeArea) (hb : ContDiff ℝ ∞ b) :=
    integral_mul_local_test h.1 hv (hb.mul φ.contDiff)
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
      (tsupport_mul_subset_right.trans hφ)
  have h2 := integral_mul_local_test h.1 h.2.1 (ha.mul (partial_smooth φ.contDiff e))
    ((φ.hasCompactSupport.fderiv_apply ℝ e).of_isClosed_subset
      (isClosed_tsupport _) tsupport_mul_subset_right)
    (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ e).trans hφ))
  have hψ : tsupport (ψ : ℂ → ℂ) ⊆ U := tsupport_mul_subset_right.trans hφ
  have hg := pairing_eq_global (u := g) (φ := ψ) h.1.measurableSet
    ((subset_tsupport _).trans hψ)
  have hf := pairing_eq_global (u := f) (φ := planePartial e ψ) h.1.measurableSet
    ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ e).trans
      hψ))
  rw [hg, hf, hId] at hm
  have hprod : (∫ z, f z * (planePartial e a z * φ z + a z * planePartial e φ z) ∂planeArea) =
      (∫ z, f z * (planePartial e a z * φ z) ∂planeArea) +
        ∫ z, f z * (a z * planePartial e φ z) ∂planeArea := by
    simp_rw [mul_add]
    exact integral_add (h1 f _ h.2.1 hda) h2
  rw [hprod] at hm
  rw [pairing_eq_global (φ := φ) h.1.measurableSet ((subset_tsupport _).trans hφ),
    pairing_eq_global (φ := planePartial e φ) h.1.measurableSet ((subset_tsupport _).trans
      ((tsupport_fderiv_apply_subset ℝ e).trans hφ))]
  have he1 : (fun z => (a z * g z + planePartial e a z * f z) * φ z) =
      fun z => g z * (a z * φ z) + f z * (planePartial e a z * φ z) := by
    funext; ring
  have he2 : (fun z => (a z * f z) * planePartial e φ z) =
      fun z => f z * (a z * planePartial e φ z) := by
    funext; ring
  rw [he1, he2, integral_add (h1 g _ h.2.2.1 ha) (h1 f _ h.2.1 hda)]
  change (∫ z, g z * (a z * φ z) ∂planeArea) = _ at hm
  linear_combination hm

private theorem w12_mul_smooth {U : Set ℂ} {f a : ℂ → ℂ}
    (h : W12Loc (𝕜 := ℂ) U f) (ha : ContDiff ℝ ∞ a) :
    W12Loc (𝕜 := ℂ) U (fun z => a z * f z) := by
  obtain ⟨dx, dy, hu, hx, hy, hX, hY⟩ := h
  refine ⟨_, _, locallyL2_mul_smooth hu ha.continuous.continuousOn, ?_, ?_,
    weakPartial_mul_smooth hX ha, weakPartial_mul_smooth hY ha⟩
  · intro K hK hKU
    exact (locallyL2_mul_smooth hx ha.continuous.continuousOn K hK hKU).add
      (locallyL2_mul_smooth hu (partial_smooth ha 1).continuous.continuousOn K hK hKU)
  · intro K hK hKU
    exact (locallyL2_mul_smooth hy ha.continuous.continuousOn K hK hKU).add
      (locallyL2_mul_smooth hu (partial_smooth ha Complex.I).continuous.continuousOn K hK hKU)

open private conformal_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak

private theorem inversion_w12_punctured (ν : BoundedBeltrami) (c : SphereCoordinate) :
    W12Loc (𝕜 := ℂ) ({0}ᶜ : Set ℂ) (invertDecaying (transform (localData ν c))) := by
  obtain ⟨dx, dy, hu, hx, hy, hX, hY⟩ := (data_transform_weak ν c).2
  have hs : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hr : HasW12Derivatives inversionChart.source (transform (localData ν c)) dx dy :=
    ⟨fun K hK _ => hu K hK (subset_univ _), fun K hK _ => hx K hK (subset_univ _),
      fun K hK _ => hy K hK (subset_univ _), weakPartial_restrict hX hs (subset_univ _),
      weakPartial_restrict hY hs (subset_univ _)⟩
  have h := Qcweak.source_chain_rule inversionChart (conformal_smooth inversion_conformal) hr
  exact w12_mul_smooth ⟨_, _, h⟩ ((contDiff_id.pow 2).neg : ContDiff ℝ ∞ (fun z : ℂ => -(z ^ 2)))


private theorem smooth_partial_on {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ 1 f z) (e : ℂ) :
    HasWeakPartial U e f (planePartial e f) := by
  have hc : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (planePartial e f) U := fun z hz =>
    ((hf z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const |>.continuousWithinAt
  refine ⟨hU, hc.locallyIntegrableOn hU.measurableSet, hd.locallyIntegrableOn hU.measurableSet,
    fun φ hφ => ?_⟩
  have h1 : support (φ : ℂ → ℂ) ⊆ tsupport (φ : ℂ → ℂ) := subset_tsupport _
  have h2 : support (planePartial e (φ : ℂ → ℂ)) ⊆ tsupport (φ : ℂ → ℂ) :=
    (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ e)
  rw [pairing_eq_global hU.measurableSet (h1.trans hφ),
    pairing_eq_global hU.measurableSet (h2.trans hφ),
    ← pairing_eq_global φ.hasCompactSupport.measurableSet h1,
    ← pairing_eq_global φ.hasCompactSupport.measurableSet h2]
  exact smooth_test_identity φ rfl (fun z hz => hf z (hφ hz)) e

-- Use classical regularity on the inner compact set and weak regularity away from zero.
private theorem locallyL2_fill_origin {g g' : ℂ → ℂ}
    (hg : PlaneLocallyL2 ({0}ᶜ : Set ℂ) g)
    (hg' : ContinuousOn g' (ball 0 (1 / 8)))
    (he : g =ᵐ[planeArea.restrict (ball (0 : ℂ) (1 / 8))] g') :
    PlaneLocallyL2 univ g := by
  intro K hK _
  let a : ℝ := 1 / 16
  let A := K ∩ closedBall 0 a
  let B := K \ ball 0 a
  have hA : IsCompact A := hK.inter_right isClosed_closedBall
  have hB : IsCompact B := hK.diff isOpen_ball
  have hAsub : A ⊆ ball 0 (1 / 8) := inter_subset_right.trans (closedBall_subset_ball (by norm_num [a]))
  have hBsub : B ⊆ ({0}ᶜ : Set ℂ) := by
    intro z hz he
    have hzero : z = 0 := he
    exact hz.2 (hzero ▸ mem_ball_self (by norm_num [a]))
  have hCover : A ∪ B = K := by
    apply Subset.antisymm (union_subset inter_subset_left sdiff_subset)
    intro z hz
    by_cases hz' : z ∈ ball 0 a
    · exact Or.inl ⟨hz, ball_subset_closedBall hz'⟩
    · exact Or.inr ⟨hz, hz'⟩
  have hAe : g =ᵐ[planeArea.restrict A] g' :=
    ae_mono (Measure.restrict_mono hAsub le_rfl) he
  rw [← hCover]
  exact ((memLp_congr_ae hAe).mpr (continuousOn_locallyL2 hg' A hA hAsub)
    |>.add_measure (hg B hB hBsub)).mono_measure (Measure.restrict_union_le _ _)

private theorem weakPartial_fill_origin {f g : ℂ → ℂ} {e : ℂ}
    (hf : Continuous f) (h : HasWeakPartial ({0}ᶜ : Set ℂ) e f g)
    (hL2 : PlaneLocallyL2 ({0}ᶜ : Set ℂ) g)
    (hs : ∀ z ∈ ball (0 : ℂ) (1 / 8), ContDiffAt ℝ 1 f z) :
    PlaneLocallyL2 univ g ∧ HasWeakPartial univ e f g := by
  let U := ball (0 : ℂ) (1 / 8)
  let V := U ∩ ({0}ᶜ : Set ℂ)
  have hU : IsOpen U := isOpen_ball
  have hV : IsOpen V := hU.inter h.1
  have hn := smooth_partial_on hU hs e
  have hp := weakPartial_restrict h hV inter_subset_right
  have hp' := weakPartial_restrict hn hV inter_subset_left
  have he : g =ᵐ[planeArea.restrict V] planePartial e f :=
    Mollify.ae_eq_of_tests hV hp.2.2.1 hp'.2.2.1 (fun φ hφ =>
      (hp.2.2.2 φ hφ).trans (hp'.2.2.2 φ hφ).symm)
  have he' : g =ᵐ[planeArea.restrict U] planePartial e f := by
    rw [← punctured_restrict, Measure.restrict_restrict hU.measurableSet]
    exact he
  have hc : ContinuousOn (planePartial e f) U := fun z hz =>
    ((hs z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const |>.continuousWithinAt
  have hL := locallyL2_fill_origin hL2 hc he'
  have hg := locallyIntegrable_of_l2 isOpen_univ hL
  refine ⟨hL, isOpen_univ, hf.locallyIntegrable.locallyIntegrableOn _, hg, fun φ _ => ?_⟩
  simp only [planeTestPairing, Measure.restrict_univ]
  apply glue_test_identities hf.locallyIntegrable (locallyIntegrableOn_univ.mp hg) (D := planePartial e)
    (fun ψ => ⟨(partial_smooth ψ.contDiff e).continuous, ψ.hasCompactSupport.fderiv_apply ℝ e⟩)
    (fun ψ χ => funext fun z => partial_add
      (ψ.contDiff.differentiable (by simp) z) (χ.contDiff.differentiable (by simp) z) e)
  · intro ψ hψ
    have hnear := hn.2.2.2 ψ hψ
    have hψ' : support (ψ : ℂ → ℂ) ⊆ U := (subset_tsupport _).trans hψ
    have hdψ : support (planePartial e (ψ : ℂ → ℂ)) ⊆ U :=
      (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ e).trans hψ)
    rw [← pairing_eq_global hU.measurableSet hψ', ← pairing_eq_global hU.measurableSet hdψ, ← hnear]
    apply integral_congr_ae
    filter_upwards [he'] with z hz
    rw [hz]
  · intro ψ hψ
    have hh := h.2.2.2 ψ hψ
    simpa only [planeTestPairing, punctured_restrict] using hh

private theorem inversion_w12 (ν : BoundedBeltrami) (c : SphereCoordinate) :
    W12Loc (𝕜 := ℂ) univ (invertDecaying (transform (localData ν c))) := by
  obtain ⟨dx, dy, _, hx, hy, hX, hY⟩ := inversion_w12_punctured ν c
  have hcont := invert_transform_continuous ν c
  have hs (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 8)) :
      ContDiffAt ℝ 1 (invertDecaying (transform (localData ν c))) z :=
    (show AnalyticAt ℝ _ z from
      ((invert_transform_holomorphic_near_zero ν c).analyticAt (isOpen_ball.mem_nhds hz)).restrictScalars).contDiffAt
  have hx' := weakPartial_fill_origin hcont hX hx hs
  have hy' := weakPartial_fill_origin hcont hY hy hs
  exact ⟨dx, dy, continuousOn_locallyL2 hcont.continuousOn, hx'.1, hy'.1, hx'.2, hy'.2⟩

private theorem weakPartial_add_fields {e : ℂ} {f g a b : ℂ → ℂ}
    (hf : HasWeakPartial univ e f a) (hg : HasWeakPartial univ e g b) :
    HasWeakPartial univ e (f + g) (a + b) := by
  refine ⟨isOpen_univ, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, ?_⟩
  intro φ hφ
  have hA := hf.2.2.2 φ hφ
  have hB := hg.2.2.2 φ hφ
  simp only [planeTestPairing, Measure.restrict_univ] at hA hB ⊢
  have h₁ {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
    integral_mul_test (locallyIntegrableOn_univ.mp hv) φ.continuous φ.hasCompactSupport
  have h₂ {v : ℂ → ℂ} (hv : LocallyIntegrableOn v univ planeArea) :=
    integral_mul_test (locallyIntegrableOn_univ.mp hv) (partial_smooth φ.contDiff e).continuous
      (φ.hasCompactSupport.fderiv_apply ℝ e)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add (h₁ hf.2.2.1) (h₁ hg.2.2.1),
    integral_add (h₂ hf.2.1) (h₂ hg.2.1), hA, hB]
  ring

private theorem w12_add {f g : ℂ → ℂ} (hf : W12Loc (𝕜 := ℂ) univ f)
    (hg : W12Loc (𝕜 := ℂ) univ g) : W12Loc (𝕜 := ℂ) univ (f + g) := by
  obtain ⟨ax, ay, hfu, hax, hay, hXa, hYa⟩ := hf
  obtain ⟨bx, by', hgu, hbx, hby, hXb, hYb⟩ := hg
  exact ⟨ax + bx, ay + by', fun K hK hKU => (hfu K hK hKU).add (hgu K hK hKU),
    fun K hK hKU => (hax K hK hKU).add (hbx K hK hKU),
    fun K hK hKU => (hay K hK hKU).add (hby K hK hKU),
    weakPartial_add_fields hXa hXb, weakPartial_add_fields hYa hYb⟩

theorem solution_w12 (ν : BoundedBeltrami) : SphereVectorW12Loc univ (solution ν) := by
  refine ⟨isOpen_univ, fun c => ?_⟩
  rw [sourceCoordinateDomain_univ]
  cases c with
  | finite => exact w12_add (data_transform_weak ν .finite).2 (inversion_w12 ν .reciprocal)
  | reciprocal =>
    rw [reciprocal_solution]
    exact w12_add (data_transform_weak ν .reciprocal).2 (inversion_w12 ν .finite)

theorem right_inverse : right_inverse_type :=
  ⟨⟨solutionLinear, solutionLinear_apply⟩,
    fun ν => ⟨solution_continuous ν, solution_w12 ν, solution_dbar ν⟩,
    solution_chart_modulus⟩

end YeChenII.Qcvariation

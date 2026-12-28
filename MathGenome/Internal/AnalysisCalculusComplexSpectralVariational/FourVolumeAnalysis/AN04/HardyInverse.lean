import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyInverse
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D01_04
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

noncomputable section
open MeasureTheory ExpandedFA.PartIV.PositiveHarmonic Filter
open scoped ENNReal Topology ComplexConjugate NNReal
namespace FourVolumeAnalysis.AN04.HardyInverse
open HardyInverseSpec CircleMeasure

local instance : IsProbabilityMeasure circleHaar := probability

variable {h : Circle → ℂ} {z : ℂ}

private lemma geom (hh : Integrable h circleHaar) (hz : ‖z‖ < 1)
    (a : Circle → ℂ) (ha : Continuous a) (hn : ∀ x, ‖a x‖ = 1) :
    HasSum (fun n : ℕ => (∫ x, a x ^ n * h x ∂circleHaar) * z ^ n)
      (∫ x, (1 - a x * z)⁻¹ * h x ∂circleHaar) := by
  let F := fun (n : ℕ) (x : Circle) => (a x * z)^n * h x
  have hi (n : ℕ) : Integrable (F n) circleHaar :=
    hh.bdd_mul (c := ‖z‖^n) (by fun_prop) (Eventually.of_forall fun x => by
      simp [norm_pow, hn])
  have hs : Summable fun n => ∫ x, ‖F n x‖ ∂circleHaar := by
    simp only [F, norm_mul, norm_pow, hn, one_mul, integral_const_mul]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right _
  have H := hasSum_integral_of_summable_integral_norm hi hs
  have e (x : Circle) : (∑' n, F n x) = (1 - a x * z)⁻¹ * h x :=
    ((hasSum_geometric_of_norm_lt_one (show ‖a x * z‖ < 1 by
      simpa [norm_mul, hn] using hz)).mul_right (h x)).tsum_eq
  simp_rw [e] at H
  convert H using 1
  funext n
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp [F]; rw [mul_pow]; ring

private lemma kernel (hz : ‖z‖ < 1) (x : Circle) :
    (1 - (x : ℂ)⁻¹ * z)⁻¹ + (1 - (x : ℂ) * conj z)⁻¹ = (P z x : ℂ) + 1 := by
  let w := (1 - (x : ℂ)⁻¹ * z)⁻¹
  have hw : circleHerglotzKernel z x = 2*w - 1 := by
    have hx := Circle.coe_ne_zero x
    have hd := circle_sub_ne_zero hz x
    have he : 1 - (x : ℂ)⁻¹ * z = (x - z) / (x : ℂ) := by field_simp
    simp only [circleHerglotzKernel, herglotzRieszKernel, sub_zero, w, he, inv_div]
    field_simp
    ring
  have hc : conj w = (1 - (x : ℂ) * conj z)⁻¹ := by
    simp [w, ← Circle.coe_inv_eq_conj]
  change w + _ = (circlePoissonKernel z x : ℂ) + 1
  rw [← hc, Complex.add_conj, ← circleHerglotzKernel_re, hw]
  simp [Complex.mul_re]

private lemma weight {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} (hg : Integrable g μ) {a : X → ℝ} (ha : Continuous a) :
    Integrable (fun x => a x • g x) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  exact hg.bdd_smul C ha.aestronglyMeasurable (Eventually.of_forall fun x => hC x trivial)

private lemma expansion (hh : Integrable h circleHaar)
    (hv : ∀ k : ℤ, k < 0 → coeff h k = 0) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => coeff h n * z ^ n) (extension h z) := by
  have hz' : ‖conj z‖ < 1 := by simpa
  have H := geom hh hz' (fun x => (x : ℂ)) (by fun_prop) (by simp)
  have he := H.unique (hasSum_single 0 (by
    intro n hn
    have hv' := hv (-(n : ℤ)) (by omega)
    simp only [coeff, neg_neg, zpow_natCast] at hv'
    rw [hv', zero_mul]))
  simp only [pow_zero, one_mul, mul_one] at he
  have hc : Continuous (fun x : Circle => (1 - (x : ℂ) * conj z)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro x
    apply sub_ne_zero.mpr
    intro hx
    have := congrArg norm hx
    simp at this
    linarith
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi := hh.bdd_mul (c := C) hc.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x trivial)
  have hP : Integrable (fun x => P z x • h x) circleHaar :=
    weight hh (continuous_circlePoissonKernel hz)
  have heq : extension h z = ∫ x : Circle, (1 - (x : ℂ)⁻¹ * z)⁻¹ * h x ∂circleHaar := by
    calc
      _ = (∫ x, P z x • h x + h x ∂circleHaar) -
          (∫ x : Circle, (1 - (x : ℂ) * conj z)⁻¹ * h x ∂circleHaar) := by
        rw [integral_add hP hh, he, add_sub_cancel_right]
        rfl
      _ = _ := by
        have hadd : Integrable (fun x => P z x • h x + h x) circleHaar := hP.add hh
        rw [← integral_sub hadd hi]
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        change (P z x : ℂ) * h x + h x - (1 - (x : ℂ) * conj z)⁻¹ * h x = _
        linear_combination -h x * kernel hz x
  rw [heq]
  have G := geom hh hz (fun x => (x : ℂ)⁻¹)
    (Continuous.inv₀ (by fun_prop) Circle.coe_ne_zero) (by simp)
  simpa only [coeff, zpow_neg, zpow_natCast, inv_pow] using G

private lemma bound (n : ℕ) :
    ‖coeff h n‖ ≤ ∫ x, ‖h x‖ ∂circleHaar := by
  unfold coeff
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

private lemma analytic (hh : Integrable h circleHaar)
    (hv : ∀ k : ℤ, k < 0 → coeff h k = 0) :
    DifferentiableOn ℂ (extension h) HardySpec.disk := by
  let a := fun n : ℕ => coeff h n
  let s := FormalMultilinearSeries.ofScalars ℂ a
  have hr : (1 : ℝ≥0∞) ≤ s.radius := by
    simpa only [ENNReal.coe_one] using
      s.le_radius_of_bound (∫ x, ‖h x‖ ∂circleHaar) (r := (1 : ℝ≥0)) (by
        intro n
        simpa [s, a, FormalMultilinearSeries.ofScalars_norm] using bound (h := h) n)
  have hs := ((s.hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num) hr)).mono (by norm_num) hr).analyticOnNhd
  rw [← ENNReal.coe_one, Metric.eball_coe] at hs
  apply hs.differentiableOn.congr
  intro x hx
  rw [show s.sum x = _ from FormalMultilinearSeries.ofScalars_sum_eq a x]
  exact (expansion hh hv (by simpa using hx)).tsum_eq.symm

private lemma jensen (hz : ‖z‖ < 1) {q : ℝ} (hq : 1 ≤ q)
    (hh : Integrable h circleHaar) (hi : Integrable (fun x => ‖h x‖ ^ q) circleHaar) :
    ‖extension h z‖ ^ q ≤ ∫ x, P z x * ‖h x‖ ^ q ∂circleHaar := by
  have hc : Continuous (P z) := continuous_circlePoissonKernel hz
  let a : Circle → ℝ≥0 := fun x => ⟨P z x, (P_pos hz x).le⟩
  have ha : Measurable a := (hc.subtype_mk _).measurable
  let μ := circleHaar.withDensity (fun x => (a x : ℝ≥0∞))
  have : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have he (x : Circle) : (a x : ℝ≥0∞) = ENNReal.ofReal (P z x) :=
      ENNReal.ofReal_coe_nnreal.symm
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (P z) circleHaar from integrable_circlePoissonKernel _ hz)
      (Eventually.of_forall fun x => (P_pos hz x).le), integral_P hz, ENNReal.ofReal_one]
  have h1 : Integrable (fun x => ‖h x‖) μ :=
    (integrable_withDensity_iff_integrable_smul ha).2 (weight hh.norm hc)
  have h2 : Integrable (fun x => ‖h x‖ ^ q) μ :=
    (integrable_withDensity_iff_integrable_smul ha).2 (weight hi hc)
  have hq0 : 0 ≤ q := by linarith
  have hj := (convexOn_rpow hq).map_integral_le
    (continuous_id.rpow_const (fun _ => Or.inr hq0)).continuousOn isClosed_Ici
    (Eventually.of_forall fun x => norm_nonneg (h x)) h1 h2
  have he : extension h z = ∫ x, h x ∂μ :=
    (integral_withDensity_eq_integral_smul ha h).symm
  rw [he]
  refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) hq0).trans
    (hj.trans_eq ?_)
  exact integral_withDensity_eq_integral_smul ha (fun x => ‖h x‖ ^ q)

private lemma radialBound {q : ℝ} (hq : 1 ≤ q)
    (hh : Integrable h circleHaar) (hi : Integrable (fun x => ‖h x‖ ^ q) circleHaar)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x : Circle, ‖extension h (r * (x : ℂ))‖ ^ q ∂circleHaar) ≤
    ∫ x, ‖h x‖ ^ q ∂circleHaar := by
  have hc : Continuous (fun p : Circle × Circle => P (r * (p.1 : ℂ)) p.2) :=
    continuous_radialPoissonKernel (by rw [abs_of_pos hr.1]; exact hr.2)
  have H : Integrable (fun p : Circle × Circle =>
      P (r * (p.1 : ℂ)) p.2 * ‖h p.2‖ ^ q) (circleHaar.prod circleHaar) :=
    weight (hi.comp_snd circleHaar) hc
  let G := fun x y : Circle => P (r * (x : ℂ)) y * ‖h y‖ ^ q
  have hG : Integrable (fun x => ∫ y, G x y ∂circleHaar) circleHaar := H.integral_prod_left
  calc
    _ ≤ ∫ x, (∫ y, G x y ∂circleHaar) ∂circleHaar := by
      refine integral_mono_of_nonneg ?_ hG ?_
      · exact Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _
      · refine Eventually.of_forall fun x => ?_
        have hz : ‖(r : ℂ) * x‖ < 1 := by simpa [norm_mul, abs_of_pos hr.1] using hr.2
        exact jensen hz hq hh hi
    _ = ∫ y, (∫ x, G x y ∂circleHaar) ∂circleHaar := integral_integral_swap (f := G) H
    _ = _ := by
      unfold G
      simp_rw [integral_mul_const, integral_P_radial hr.1.le hr.2, one_mul]

private lemma infBound (hh : MemLp h ∞ circleHaar) (hz : ‖z‖ < 1) :
    ‖extension h z‖ ≤ (eLpNorm h ∞ circleHaar).toReal := by
  let C := (eLpNorm h ∞ circleHaar).toReal
  have ha : ∀ᵐ x ∂circleHaar, ‖h x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := circleHaar)] with x hx
    have H : ‖h x‖ₑ ≤ eLpNorm h ∞ circleHaar := by
      rwa [eLpNorm_exponent_top hh.aestronglyMeasurable]
    simpa [C] using ENNReal.toReal_mono hh.eLpNorm_ne_top H
  have hi : Integrable (P z) circleHaar := integrable_circlePoissonKernel _ hz
  change ‖∫ x, P z x • h x ∂circleHaar‖ ≤ C
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
      (hi.mul_const C) ?_).trans_eq ?_)
  · filter_upwards [ha] with x hx
    simp only [norm_smul, Real.norm_of_nonneg (P_pos hz x).le]
    exact mul_le_mul_of_nonneg_left hx (P_pos hz x).le
  · rw [integral_mul_const, integral_P hz, one_mul]

private lemma extend_eq (hz : z ∈ HardySpec.disk) :
    HardySpec.extend (fun x => extension h x) z = extension h z := by
  simp [HardySpec.extend, ExpandedFA.PartIV.HardyDiskSpec.zeroExtend, hz]

theorem inverse :
  ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {h : Circle → ℂ}, MemLp h p circleHaar →
    (∀ k : ℤ, k < 0 → coeff h k = 0) →
    let f : HardySpec.Disk → ℂ := fun z => extension h z
    HardySpec.holomorphic f ∧
    (∀ R : ℝ, 0 ≤ R → R < 1 →
      TendstoUniformlyOn (fun N : ℕ => fun z : ℂ =>
        ∑ n ∈ Finset.range N, coeff h n * z ^ n)
        (extension h) atTop (Metric.closedBall 0 R)) ∧
    (p ≠ ∞ → ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HardySpec.Mp p.toReal f r ≤ (eLpNorm h p circleHaar).toReal) ∧
    (p = ∞ → ∀ z : HardySpec.Disk, ‖f z‖ ≤ (eLpNorm h p circleHaar).toReal) ∧
    (∀ᵐ ζ ∂circleHaar, HardySpec.NTLimit f (circleEquiv.symm ζ) (h ζ)) := by
  intro p hp h hh hv f
  have hi := hh.integrable hp
  refine ⟨(analytic hi hv).congr (fun _ hx => extend_eq hx), ?_, ?_, ?_, ?_⟩
  · intro R hR hR'
    have hu := (summable_geometric_of_lt_one hR hR').mul_left (∫ x, ‖h x‖ ∂circleHaar)
    refine (tendstoUniformlyOn_tsum_nat (f := fun n z => coeff h n * z ^ n)
      (s := Metric.closedBall (0 : ℂ) R) hu ?_).congr_right ?_
    · intro n z hz
      rw [norm_mul, norm_pow]
      exact mul_le_mul (bound n) (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hz) n)
        (by positivity) (integral_nonneg fun x => norm_nonneg _)
    · intro z hz
      exact (expansion hi hv (lt_of_le_of_lt (by simpa using hz) hR')).tsum_eq
  · intro ht r hr
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 ht hh.aestronglyMeasurable,
      HardySpec.Mp, one_div]
    apply Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      _ (by positivity)
    refine le_trans (le_of_eq ?_) (radialBound hq hi (hh.integrable_norm_rpow hp0 ht) hr)
    rw [← CircleMeasure.integral_comp]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    have hz : (r : ℂ) * circleEquiv t ∈ HardySpec.disk := by
      change _ ∈ Metric.ball (0 : ℂ) 1
      simpa [norm_mul, abs_of_pos hr.1] using hr.2
    change ‖HardySpec.extend (fun x => extension h x) (r * Hardy.η t)‖ ^ p.toReal = _
    rw [← coe_circleEquiv, extend_eq hz]
  · rintro rfl z
    exact infBound hh (by simpa [HardySpec.disk, ExpandedFA.PartIV.HardyDiskSpec.disk] using z.property)
  · obtain ⟨hc,ha⟩ := Poisson.convergence hi
    filter_upwards [ha] with ζ hζ
    intro A hA
    change Tendsto (HardySpec.extend f) (𝓝[Hardy.cone A (circleEquiv.symm ζ)]
      (Hardy.η (circleEquiv.symm ζ))) (𝓝 (h ζ))
    rw [← coe_circleEquiv, Homeomorph.apply_symm_apply]
    apply (hc ζ hζ A hA).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (extend_eq (h := h) hx.1).symm

end FourVolumeAnalysis.AN04.HardyInverse

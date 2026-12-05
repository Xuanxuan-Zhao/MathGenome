import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerKernel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusNormalization
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FejerRecovery

/-! Uniform and finite-`Lᵖ` convergence of the product Fejér means. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

section UnitPeriod

variable (d : ℕ)

private def translateContinuous (f : C(Torus 1 d, ℂ)) (y : Torus 1 d) : C(Torus 1 d, ℂ) :=
  ⟨fun x => f (x - y), f.continuous.comp (continuous_id.sub continuous_const)⟩

private theorem continuous_translateContinuous (f : C(Torus 1 d, ℂ)) :
    Continuous (translateContinuous d f) :=
  ContinuousMap.continuous_of_continuous_uncurry (translateContinuous d f)
    (f.continuous.comp (continuous_snd.sub continuous_fst))

private theorem fejerProduct_norm (N : ℕ) (y : Torus 1 d) :
    ‖fejerProduct d N y‖ = (fejerProduct d N y).re := by
  obtain ⟨hi, hr⟩ := fejerProduct_nonnegative d N y
  have he : (↑(fejerProduct d N y).re : ℂ) = fejerProduct d N y :=
    Complex.ext (by simp) (by simp [hi])
  conv_lhs => rw [← he]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem fejer_error_bound (N : ℕ) (f : C(Torus 1 d, ℂ)) (U : Set (Torus 1 d))
    (hU : MeasurableSet U) (a : ℝ) (ha : 0 ≤ a)
    (hsmall : ∀ y ∈ U, ∀ x, ‖f (x - y) - f x‖ ≤ a) (x : Torus 1 d) :
    ‖convolution 1 d f (fejerProduct d N) x - f x‖ ≤
      a + (2 * ‖f‖) * (∫ y in Uᶜ, (fejerProduct d N y).re ∂haar 1 d) := by
  let k : Torus 1 d → ℝ := fun y => (fejerProduct d N y).re
  let err : Torus 1 d → ℂ := fun y => (f (x - y) - f x) * fejerProduct d N y
  have hk : Integrable k (haar 1 d) :=
    (Complex.continuous_re.comp (fejerProduct_continuous d N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpos (y) : 0 ≤ k y := (fejerProduct_nonnegative d N y).2
  have hmass : (∫ y, k y ∂haar 1 d) = 1 := fejerProduct_re_mass d N
  have herr : Integrable err (haar 1 d) :=
    (((f.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
      (fejerProduct_continuous d N)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hb (y : Torus 1 d) : ‖f (x - y) - f x‖ ≤ 2 * ‖f‖ := by
    calc
      _ ≤ ‖f (x - y)‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      _ = _ := (two_mul _).symm
  have hf : Integrable (f : Torus 1 d → ℂ) (haar 1 d) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : (∫ y, err y ∂haar 1 d) =
      convolution 1 d f (fejerProduct d N) x - f x := by
    simp only [err, sub_mul]
    have hfk := (fejerConvolution_polynomial d N f hf).1 x
    have hki := (fejerProduct_continuous d N).integrable_of_hasCompactSupport
      (μ := haar 1 d) (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hfk (hki.const_mul _), integral_const_mul, fejerProduct_mass, mul_one]
    rfl
  have hnear : (∫ y in U, ‖err y‖ ∂haar 1 d) ≤ a := by
    calc
      _ ≤ ∫ y in U, a * k y ∂haar 1 d := by
        apply setIntegral_mono_on herr.norm.integrableOn (hk.const_mul a).integrableOn hU
        intro y hy
        rw [show ‖err y‖ = ‖f (x - y) - f x‖ * k y by
          simp only [err, k, norm_mul, fejerProduct_norm]]
        exact mul_le_mul_of_nonneg_right (hsmall y hy x) (hpos y)
      _ = a * (∫ y in U, k y ∂haar 1 d) := integral_const_mul _ _
      _ ≤ a := by
        have hle : (∫ y in U, k y ∂haar 1 d) ≤ 1 := by
          exact (setIntegral_le_integral hk (ae_of_all _ hpos)).trans_eq hmass
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle ha
  have hfar : (∫ y in Uᶜ, ‖err y‖ ∂haar 1 d) ≤
      (2 * ‖f‖) * (∫ y in Uᶜ, k y ∂haar 1 d) := by
    rw [← integral_const_mul]
    apply setIntegral_mono herr.norm.integrableOn (hk.const_mul _).integrableOn
    intro y
    change ‖err y‖ ≤ (2 * ‖f‖) * k y
    rw [show ‖err y‖ = ‖f (x - y) - f x‖ * k y by
      simp only [err, k, norm_mul, fejerProduct_norm]]
    exact mul_le_mul_of_nonneg_right (hb y) (hpos y)
  rw [← heq]
  refine (norm_integral_le_integral_norm err).trans ?_
  rw [← integral_add_compl hU herr.norm]
  exact add_le_add hnear hfar

theorem fejer_uniform (f : C(Torus 1 d, ℂ)) :
    TendstoUniformly (fun N => convolution 1 d f (fejerProduct d N)) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let U : Set (Torus 1 d) := {y | ‖translateContinuous d f y - f‖ < ε / 2}
  have hU : IsOpen U :=
    isOpen_lt ((continuous_translateContinuous d f).sub continuous_const).norm continuous_const
  have h0 : translateContinuous d f 0 = f := by ext x; simp [translateContinuous]
  have hzero : 0 ∈ U := by
    change ‖translateContinuous d f 0 - f‖ < ε / 2
    rw [h0, sub_self, norm_zero]
    positivity
  have htail := (fejerProduct_concentration d U (hU.mem_nhds hzero)).const_mul (2 * ‖f‖)
  rw [mul_zero] at htail
  filter_upwards [(tendsto_order.mp htail).2 (ε / 2) (by positivity)] with N hN x
  have hsmall : ∀ y ∈ U, ∀ x, ‖f (x - y) - f x‖ ≤ ε / 2 := by
    intro y hy x
    exact ((translateContinuous d f y - f).norm_coe_le_norm x).trans (le_of_lt hy)
  rw [dist_eq_norm, norm_sub_rev]
  exact (fejer_error_bound d N f U hU.measurableSet _ (by positivity) hsmall x).trans_lt
    (by linarith)

private abbrev fejerMean (N : ℕ) (f : Torus 1 d → ℂ) : Torus 1 d → ℂ :=
  convolution 1 d f (fejerProduct d N)

private theorem fejerMean_memLp (p : ℝ≥0∞) (hp : 1 ≤ p) (N : ℕ) (f : Torus 1 d → ℂ)
    (hf : Integrable f (haar 1 d)) : MemLp (fejerMean d N f) p (haar 1 d) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨_, P, _, hP⟩ := fejerConvolution_polynomial d N f hf
  rw [← show (P : Torus 1 d → ℂ) = fejerMean d N f from funext hP]
  exact P.memLp (haar 1 d) ℂ

private def fejerMeasure (N : ℕ) : Measure (Torus 1 d) :=
  (haar 1 d).withDensity (fun y => ENNReal.ofReal (fejerProduct d N y).re)

private theorem fejerMeasure_probability (N : ℕ) :
    IsProbabilityMeasure (fejerMeasure d N) := by
  constructor
  have hk : Integrable (fun y => (fejerProduct d N y).re) (haar 1 d) :=
    (Complex.continuous_re.comp (fejerProduct_continuous d N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [fejerMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hk
      (ae_of_all _ fun y => (fejerProduct_nonnegative d N y).2),
    fejerProduct_re_mass, ENNReal.ofReal_one]

private theorem fejerMean_eq_integral (N : ℕ) (f : Torus 1 d → ℂ) (x : Torus 1 d) :
    fejerMean d N f x = ∫ y, f (x - y) ∂fejerMeasure d N := by
  have hm : Measurable (fun y => ENNReal.ofReal (fejerProduct d N y).re) :=
    (Complex.continuous_re.comp (fejerProduct_continuous d N)).measurable.ennreal_ofReal
  rw [fejerMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change (∫ y, f (x - y) * fejerProduct d N y ∂haar 1 d) = _
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [ENNReal.toReal_ofReal (fejerProduct_nonnegative d N y).2, Complex.real_smul]
  rw [mul_comm]
  congr 1
  exact Complex.ext (by simp) (by simp [(fejerProduct_nonnegative d N y).1])

private theorem fejerMean_contraction (p : ℝ≥0∞) (hp : 1 ≤ p) (hpfin : p ≠ ∞)
    (f : Torus 1 d → ℂ) (hf : MemLp f p (haar 1 d)) (N : ℕ) :
    eLpNorm (fejerMean d N f) p (haar 1 d) ≤ eLpNorm f p (haar 1 d) := by
  let : (haar 1 d).IsNegInvariant :=
    Measure.pi.isNegInvariant (fun _ : Fin d => AddCircle.haarAddCircle (T := 1))
  let := fejerMeasure_probability d N
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hconv := fejerMean_memLp d p hp N f (hf.integrable hp)
  have hpower (x : Torus 1 d) : ‖fejerMean d N f x‖ₑ ^ p.toReal ≤
      ∫⁻ y, ‖f (x - y)‖ₑ ^ p.toReal ∂fejerMeasure d N := by
    rw [fejerMean_eq_integral]
    apply P102.Periodic.enorm_integral_rpow_le _ p hp hpfin
    exact ((hf.integrable hp).comp_sub_left x).aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hjoint : AEMeasurable (fun z : Torus 1 d × Torus 1 d => ‖f (z.1 - z.2)‖ₑ ^ p.toReal)
      ((haar 1 d).prod (fejerMeasure d N)) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant (haar 1 d) (fejerMeasure d N))).enorm.pow_const _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpfin hconv.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpfin hf.aestronglyMeasurable]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f (x - y)‖ₑ ^ p.toReal ∂fejerMeasure d N ∂haar 1 d :=
      lintegral_mono hpower
    _ = ∫⁻ y, ∫⁻ x, ‖f (x - y)‖ₑ ^ p.toReal ∂haar 1 d ∂fejerMeasure d N :=
      lintegral_lintegral_swap hjoint
    _ = _ := by
      simp_rw [lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ p.toReal)]
      simp

private theorem fejerMean_sub (N : ℕ) (f g : Torus 1 d → ℂ)
    (hf : Integrable f (haar 1 d)) (hg : Integrable g (haar 1 d)) :
    fejerMean d N (f - g) = fejerMean d N f - fejerMean d N g := by
  funext x
  simp only [fejerMean, convolution, TorusSpec.convolution, Pi.sub_apply, sub_mul]
  exact integral_sub ((fejerConvolution_polynomial d N f hf).1 x)
    ((fejerConvolution_polynomial d N g hg).1 x)

theorem fejer_lp (p : ℝ≥0∞) (hp : 1 ≤ p) (hpfin : p ≠ ∞)
    (f : Torus 1 d → ℂ) (hf : MemLp f p (haar 1 d)) :
    (∀ N, MemLp (convolution 1 d f (fejerProduct d N)) p (haar 1 d)) ∧
    Tendsto (fun N => eLpNorm
      (fun x => convolution 1 d f (fejerProduct d N) x - f x) p (haar 1 d))
      atTop (𝓝 0) := by
  refine ⟨fun N => fejerMean_memLp d p hp N f (hf.integrable hp), ?_⟩
  change Tendsto (fun N => eLpNorm (fejerMean d N f - f) p (haar 1 d)) atTop (𝓝 0)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (3 : ℝ≥0∞)) (by norm_num) hε.ne'
  obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le hpfin
    (show (δ : ℝ≥0∞) ≠ 0 from (ENNReal.coe_pos.mpr hδ).ne')
  have hu := (Metric.tendstoUniformly_iff.mp (fejer_uniform d g.toContinuousMap))
    (δ : ℝ) (by exact_mod_cast hδ)
  filter_upwards [hu] with N hN
  let a := fejerMean d N (f - (g : Torus 1 d → ℂ))
  let b := fejerMean d N g - (g : Torus 1 d → ℂ)
  let c := (g : Torus 1 d → ℂ) - f
  have herr : fejerMean d N f - f = a + b + c := by
    dsimp only [a, b, c]
    rw [fejerMean_sub d N f g (hf.integrable hp) (hg.integrable hp)]
    abel
  have ha : eLpNorm a p (haar 1 d) ≤ δ :=
    (fejerMean_contraction d p hp hpfin _ (hf.sub hg) N).trans hfg
  have hb : eLpNorm b p (haar 1 d) ≤ δ := by
    have hbm := ((fejerMean_memLp d p hp N g (hg.integrable hp)).sub hg).aestronglyMeasurable
    have hbnd : ∀ x, ‖b x‖ ≤ (δ : ℝ) := by
      intro x
      have hx := hN x
      change dist (g x) (fejerMean d N g x) < (δ : ℝ) at hx
      change ‖fejerMean d N g x - g x‖ ≤ (δ : ℝ)
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hx.le
    simpa only [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_coe_nnreal] using
      eLpNorm_le_of_ae_bound hbm (ae_of_all _ hbnd)
  have hc : eLpNorm c p (haar 1 d) ≤ δ := by
    change eLpNorm ((g : Torus 1 d → ℂ) - f) p (haar 1 d) ≤ δ
    rw [← neg_sub, eLpNorm_neg]
    exact hfg
  rw [herr]
  calc
    _ ≤ (eLpNorm a p (haar 1 d) + eLpNorm b p (haar 1 d)) + eLpNorm c p (haar 1 d) :=
      (eLpNorm_add_le (f := a + b) (g := c) hp).trans
        (add_le_add (eLpNorm_add_le (f := a) (g := b) hp) le_rfl)
    _ ≤ (δ : ℝ≥0∞) + δ + δ := add_le_add (add_le_add ha hb) hc
    _ = (δ : ℝ≥0∞) * 3 := by ring
    _ ≤ ε := hδε.le

end UnitPeriod

section PositivePeriod

variable (T : ℝ) (d : ℕ) [Fact (0 < T)]

/-- The period-one product kernel pulled back by division by the common period. -/
abbrev periodFejerProduct := FejerRecoverySpec.periodFejerProduct T d

private def rescaleToUnit : Torus T d ≃ᵐ Torus 1 d where
  toEquiv := (rescale T 1 d).toEquiv
  measurable_toFun := (continuous_rescale T 1 d).measurable
  measurable_invFun := (continuous_rescale_symm T 1 d).measurable

private theorem rescaleToUnit_measurePreserving :
    MeasurePreserving (rescaleToUnit T d) (haar T d) (haar 1 d) :=
  rescale_measurePreserving T 1 d

theorem periodFejerProduct_mass (N : ℕ) :
    (∫ x, periodFejerProduct T d N x ∂haar T d) = 1 := by
  exact ((rescaleToUnit_measurePreserving T d).integral_comp
    (rescaleToUnit T d).measurableEmbedding (fejerProduct d N)).trans (fejerProduct_mass d N)

private theorem periodFejerMean_eq (N : ℕ) (f : Torus T d → ℂ) (x : Torus T d) :
    convolution T d f (periodFejerProduct T d N) x =
      fejerMean d N (f ∘ (rescaleToUnit T d).symm) (rescaleToUnit T d x) := by
  have hf : (f ∘ (rescaleToUnit T d).symm) ∘ rescale T 1 d = f := by
    funext y
    change f ((rescaleToUnit T d).symm (rescaleToUnit T d y)) = f y
    rw [MeasurableEquiv.symm_apply_apply]
  conv_lhs => rw [← hf]
  exact rescale_convolution T 1 d (f ∘ (rescaleToUnit T d).symm) (fejerProduct d N) x

theorem periodFejerConvolution_polynomial (N : ℕ) (f : Torus T d → ℂ)
    (hf : Integrable f (haar T d)) :
    (∀ x, Integrable (fun y => f (x - y) * periodFejerProduct T d N y) (haar T d)) ∧
    ∃ P : C(Torus T d, ℂ), P ∈ trigPolynomials T d ∧
      ∀ x, P x = convolution T d f (periodFejerProduct T d N) x := by
  let r : C(Torus T d, Torus 1 d) := ⟨rescale T 1 d, continuous_rescale T 1 d⟩
  let e := rescaleToUnit T d
  have hr := rescaleToUnit_measurePreserving T d
  obtain ⟨hi, P, hP, hconv⟩ := fejerConvolution_polynomial d N (f ∘ e.symm)
    ((hr.symm e).integrable_comp_of_integrable hf)
  refine ⟨fun x => ?_, P.comp r, ?_, fun x => ?_⟩
  · have hk := hr.integrable_comp_of_integrable (hi (e x))
    convert hk using 1
    funext y
    change f (x - y) * fejerProduct d N (e y) =
      f (e.symm (e x - e y)) * fejerProduct d N (e y)
    change f (x - y) * fejerProduct d N (e y) =
      f ((rescale T 1 d).symm (rescale T 1 d x - rescale T 1 d y)) * fejerProduct d N (e y)
    rw [← map_sub, AddEquiv.symm_apply_apply]
  · let A : C(Torus 1 d, ℂ) →ₗ[ℂ] C(Torus T d, ℂ) :=
      (ContinuousMap.compCLM ℂ ℂ r).toLinearMap
    have hA : (trigPolynomials 1 d).map A ≤ trigPolynomials T d := by
      change (Submodule.span ℂ (Set.range (mode 1 d))).map A ≤ trigPolynomials T d
      apply (Submodule.map_span_le _ _ _).mpr
      rintro _ ⟨k, rfl⟩
      have heq : A (mode 1 d k) = mode T d k := by
        ext x
        exact rescale_mode T 1 d k x
      rw [heq]
      exact Submodule.subset_span (Set.mem_range_self k)
    exact hA (Submodule.mem_map_of_mem hP)
  · exact (hconv (e x)).trans (periodFejerMean_eq T d N f x).symm

theorem periodFejer_uniform (f : C(Torus T d, ℂ)) :
    TendstoUniformly (fun N => convolution T d f (periodFejerProduct T d N)) f atTop := by
  let e := rescaleToUnit T d
  let g : C(Torus 1 d, ℂ) :=
    f.comp ⟨(rescale T 1 d).symm, continuous_rescale_symm T 1 d⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (fejer_uniform d g) ε hε] with N hN x
  rw [periodFejerMean_eq]
  have hg : g (e x) = f x := congrArg f (e.symm_apply_apply x)
  rw [← hg]
  exact hN (e x)

theorem periodFejer_lp (p : ℝ≥0∞) (hp : 1 ≤ p) (hpfin : p ≠ ∞)
    (f : Torus T d → ℂ) (hf : MemLp f p (haar T d)) :
    (∀ N, MemLp (convolution T d f (periodFejerProduct T d N)) p (haar T d)) ∧
    Tendsto (fun N => eLpNorm
      (fun x => convolution T d f (periodFejerProduct T d N) x - f x) p (haar T d))
      atTop (𝓝 0) := by
  let e := rescaleToUnit T d
  have he := rescaleToUnit_measurePreserving T d
  let g := f ∘ e.symm
  have hg : MemLp g p (haar 1 d) := hf.comp_measurePreserving (he.symm e)
  obtain ⟨hm, hlim⟩ := fejer_lp d p hp hpfin g hg
  have hconv (N : ℕ) :
      convolution T d f (periodFejerProduct T d N) = fejerMean d N g ∘ e :=
    funext (periodFejerMean_eq T d N f)
  refine ⟨fun N => hconv N ▸ (hm N).comp_measurePreserving he, ?_⟩
  have herr (N : ℕ) : (fun x => convolution T d f (periodFejerProduct T d N) x - f x) =
      (fejerMean d N g - g) ∘ e := by
    rw [hconv]
    funext x
    change fejerMean d N g (e x) - f x = fejerMean d N g (e x) - f (e.symm (e x))
    rw [e.symm_apply_apply]
  have hnorm (N : ℕ) : eLpNorm ((fejerMean d N g - g) ∘ e) p (haar T d) =
      eLpNorm (fejerMean d N g - g) p (haar 1 d) :=
    eLpNorm_comp_measurePreserving ((hm N).sub hg).aestronglyMeasurable he
  simp_rw [herr, hnorm]
  exact hlim

end PositivePeriod

end AN06.Fourier

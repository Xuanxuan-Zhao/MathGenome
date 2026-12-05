import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSquareForward
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.ConicalSquareDefinition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicCharacterization
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicSynthesis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Batteries.Tactic.OpenPrivate

/-! The conical square estimate and the large-scale limit on real Hardy spaces. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators Convolution ContDiff

namespace FourierAN06.Hardy.ConicalSquareForward

open RealHardyDefinitions ConicalSquareDefinition AN06.Geometry FourierAN06.Testing
open ExpandedFA.PartIV.HardyFixedMaximalSpec (kernelTest)

abbrev convolveDistribution :=
  @Specs.FourierAN06.Hardy.ConicalSquareForward.convolveDistribution

abbrev squareENorm := @Specs.FourierAN06.Hardy.ConicalSquareForward.squareENorm

open private atom_integral_norm atom_taylor_bound cancellation_exponent_pos
  coefficient_summable volume_ball_scale atom_memLp_two norm_sub_center_le
  cubeVolume_ne_zero cubeVolume_ne_top scaled_radial_lintegral sum_rpow_le
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicSynthesis

private abbrev testConvolution {d : ℕ} (H : Schwartz d) (t : Scale) (v : Schwartz d) :
    Schwartz d :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (kernelTest H t 0) v

@[simp] theorem convolveDistribution_apply {d : ℕ} (H : Schwartz d)
    (f : Tempered d) (t : Scale) (v : Schwartz d) :
    convolveDistribution H f t v = f (testConvolution H t v) := rfl

theorem convolve_ofIntegrable_apply {d : ℕ} (H : Schwartz d)
    {a : Euclidean d → ℂ} (ha : Integrable a volume) (t : Scale) (x : Euclidean d) :
    convolve H (ofIntegrable a ha) t x = ∫ z, kernelTest H t x z * a z :=
  ofIntegrable_apply ha _

private theorem kernelTest_seminorm {d : ℕ} (H : Schwartz d) (k : ℕ) (t : Scale)
    (y : Euclidean d) :
    SchwartzMap.seminorm ℂ 0 k (kernelTest H t y) ≤
      (t.val ^ (d + k))⁻¹ * SchwartzMap.seminorm ℂ 0 k H := by
  have ht := t.property
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity)
  intro z
  simp only [pow_zero, one_mul]
  let u : Euclidean d → ℂ := fun x => H (x + t.val⁻¹ • y)
  have hu : ContDiff ℝ k u := (H.smooth k).comp (contDiff_id.add contDiff_const)
  have hsu : ContDiff ℝ k (fun x : Euclidean d => u ((-t.val⁻¹) • x)) :=
    hu.comp (contDiff_id.const_smul _)
  have he : (kernelTest H t y : Euclidean d → ℂ) =
      fun x => (t.val ^ d)⁻¹ • u ((-t.val⁻¹) • x) := by
    ext x
    rw [kernelTest_apply]
    congr 2
    module
  rw [he, iteratedFDeriv_const_smul_apply' hsu.contDiffAt, iteratedFDeriv_comp_const_smul _ hu]
  change ‖(t.val ^ d)⁻¹ • ((-t.val⁻¹) ^ k •
    iteratedFDeriv ℝ k (fun x => H (x + t.val⁻¹ • y)) ((-t.val⁻¹) • z))‖ ≤ _
  rw [iteratedFDeriv_comp_add_right, norm_smul, norm_smul, norm_pow, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le d)),
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le), pow_add, mul_inv, inv_pow]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ H _ _)
    (by positivity)

private theorem norm_kernelTest {d : ℕ} (H : Schwartz d) (t : Scale) (x z : Euclidean d) :
    ‖kernelTest H t x z‖ ≤ (t.val ^ d)⁻¹ * SchwartzMap.seminorm ℂ 0 0 H :=
  (SchwartzMap.norm_le_seminorm ℂ _ _).trans (by simpa using kernelTest_seminorm H 0 t x)

private theorem measurable_convolve_ofIntegrable {d : ℕ} (H : Schwartz d)
    {a : Euclidean d → ℂ} (ha : Integrable a volume) :
    Measurable (fun z : UpperHalfSpace d => convolve H (ofIntegrable a ha) z.2 z.1) := by
  let b := ha.aestronglyMeasurable.mk a
  have hb : Measurable b := ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he (u : UpperHalfSpace d) :
      convolve H (ofIntegrable a ha) u.2 u.1 =
        ∫ z, kernelTest H u.2 u.1 z * b z := by
    rw [convolve_ofIntegrable_apply]
    exact integral_congr_ae (ha.aestronglyMeasurable.ae_eq_mk.mono fun z hz =>
      congrArg (kernelTest H u.2 u.1 z * ·) hz)
  simp_rw [he]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right (ν := volume)
  have hK : Continuous (fun z : UpperHalfSpace d × Euclidean d =>
      kernelTest H z.1.2 z.1.1 z.2) := by
    simp only [kernelTest_apply]
    have ht : Continuous (fun z : UpperHalfSpace d × Euclidean d => z.1.2.val) := by fun_prop
    have hi := ht.inv₀ (fun z => z.1.2.property.ne')
    have hp := (ht.pow d).inv₀ (fun z => pow_ne_zero _ z.1.2.property.ne')
    exact hp.smul (H.continuous.comp
      (hi.smul ((continuous_fst.comp continuous_fst).sub continuous_snd)))
  exact (hK.measurable.mul (hb.comp measurable_snd)).stronglyMeasurable

/-! ### Large-scale convergence -/

private theorem atom_kernel_decay {d : ℕ} {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {I : Cube d} {a : Euclidean d → ℂ} (ha : IsAtom p 2 (cancellationOrder d p) I a)
    (H : Schwartz d) {t : Scale} (ht : 1 ≤ t.val) (x : Euclidean d) :
    ‖convolve H (ofIntegrable a ha.integrable) t x‖ ≤
      (t.val ^ d)⁻¹ * (SchwartzMap.seminorm ℂ 0 0 H +
        (d : ℝ) ^ (cancellationOrder d p + 1) *
          SchwartzMap.seminorm ℂ 0 (cancellationOrder d p + 1) H) := by
  let k := cancellationOrder d p + 1
  let l : ℝ := I.2
  let v := kernelTest H t x
  have hl : 0 < l := I.2.property
  have hmass := atom_integral_norm ha
  rw [convolve_ofIntegrable_apply]
  change ‖∫ z, v z * a z‖ ≤ _
  by_cases hsmall : l ≤ 1
  · have hpow : l ^ k * l ^ ((d : ℝ) * (1 - p⁻¹)) ≤ 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl]
      exact Real.rpow_le_one hl.le hsmall (by
        linarith [(cancellation_exponent_pos d p).le])
    have hscale : (t.val ^ (d + k))⁻¹ ≤ (t.val ^ d)⁻¹ := by
      apply inv_anti₀ (pow_pos t.property _)
      rw [pow_add, le_mul_iff_one_le_right (pow_pos t.property _)]
      exact one_le_pow₀ ht
    calc
      _ ≤ ((t.val ^ d)⁻¹ * SchwartzMap.seminorm ℂ 0 k H) *
          ((d : ℝ) * l) ^ k * l ^ ((d : ℝ) * (1 - p⁻¹)) := by
        apply (atom_taylor_bound ha v).trans
        gcongr
        exact (kernelTest_seminorm H k t x).trans (by gcongr)
      _ = ((t.val ^ d)⁻¹ * ((d : ℝ) ^ k * SchwartzMap.seminorm ℂ 0 k H)) *
          (l ^ k * l ^ ((d : ℝ) * (1 - p⁻¹))) := by rw [mul_pow]; ring
      _ ≤ (t.val ^ d)⁻¹ * ((d : ℝ) ^ k * SchwartzMap.seminorm ℂ 0 k H) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity :
          0 ≤ (t.val ^ d)⁻¹ * ((d : ℝ) ^ k * SchwartzMap.seminorm ℂ 0 k H))
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (apply_nonneg _ _)
  · have hinv : 1 ≤ p⁻¹ := (one_le_inv₀ hp).mpr hp₁
    have hexp : (d : ℝ) * (1 - p⁻¹) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hmass' : (∫ z, ‖a z‖) ≤ 1 :=
      hmass.trans (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hsmall) hexp)
    let B := (t.val ^ d)⁻¹ * SchwartzMap.seminorm ℂ 0 0 H
    calc
      _ ≤ ∫ z, B * ‖a z‖ := by
        apply norm_integral_le_of_norm_le (ha.integrable.norm.const_mul _)
        filter_upwards with z
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_kernelTest H t x z) (norm_nonneg _)
      _ = B * ∫ z, ‖a z‖ := integral_const_mul _ _
      _ ≤ B := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass' (by positivity :
        0 ≤ B)
      _ ≤ _ := by dsimp [B]; gcongr; exact le_add_of_nonneg_right (by positivity)

/-- For integrable data, transposition gives the ordinary integral pairing
with the pointwise convolution. -/
theorem convolveDistribution_ofIntegrable_apply {d : ℕ} (H : Schwartz d)
    {a : Euclidean d → ℂ} (ha : Integrable a volume) (t : Scale) (v : Schwartz d) :
    convolveDistribution H (ofIntegrable a ha) t v =
      ∫ y, v y * convolve H (ofIntegrable a ha) t y := by
  let K (y z : Euclidean d) := kernelTest H t y z
  have hv := v.integrable (μ := (volume : Measure (Euclidean d)))
  have hK : Continuous (fun yz : Euclidean d × Euclidean d => K yz.1 yz.2) := by
    simp only [K, kernelTest_apply]
    exact (H.continuous.comp ((continuous_fst.sub continuous_snd).const_smul (t.val⁻¹ : ℝ))).const_smul ((t.val ^ d)⁻¹ : ℝ)
  let g (yz : Euclidean d × Euclidean d) := v yz.1 * (K yz.1 yz.2 * a yz.2)
  have hg : Integrable g (volume.prod volume) := by
    let B := (t.val ^ d)⁻¹ * SchwartzMap.seminorm ℂ 0 0 H
    apply ((hv.norm.mul_prod ha.norm).const_mul B).mono'
    · exact (v.continuous.aestronglyMeasurable.comp_fst.mul
        (hK.aestronglyMeasurable.mul ha.aestronglyMeasurable.comp_snd))
    · filter_upwards with yz
      change ‖v yz.1 * (K yz.1 yz.2 * a yz.2)‖ ≤ B * (‖v yz.1‖ * ‖a yz.2‖)
      simp only [norm_mul]
      rw [mul_left_comm B]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_kernelTest H t _ _) (norm_nonneg _)) (norm_nonneg _)
  have htest (z : Euclidean d) : testConvolution H t v z = ∫ y, v y * K y z := by
    rw [testConvolution, SchwartzMap.convolution_apply]
    change (∫ w, kernelTest H t 0 w * v (z - w)) = _
    let W (y : Euclidean d) := v y * K y z
    have he (w : Euclidean d) : kernelTest H t 0 w * v (z - w) = W (z - w) := by
      rw [mul_comm]
      apply congrArg (v (z - w) * ·)
      simp only [K, kernelTest_apply]
      congr 2
      abel_nf
    simp_rw [he]
    exact integral_sub_left_eq_self W volume z
  rw [convolveDistribution_apply, ofIntegrable_apply]
  simp_rw [htest, ← integral_mul_const, convolve_ofIntegrable_apply, ← integral_const_mul]
  simp_rw [mul_assoc]
  exact (integral_integral_swap hg).symm

private theorem atom_cutoff_pairing_bound {d : ℕ} {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {I : Cube d} {a : Euclidean d → ℂ} (ha : IsAtom p 2 (cancellationOrder d p) I a)
    (H : Schwartz d) {t : Scale} (ht : 1 ≤ t.val) (v : Schwartz d) :
    ‖convolveDistribution H (ofIntegrable a ha.integrable) t v‖ ≤
      ((t.val ^ d)⁻¹ * (SchwartzMap.seminorm ℂ 0 0 H +
        (d : ℝ) ^ (cancellationOrder d p + 1) *
          SchwartzMap.seminorm ℂ 0 (cancellationOrder d p + 1) H)) * ∫ z, ‖v z‖ := by
  rw [convolveDistribution_ofIntegrable_apply, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((v.integrable (μ := volume)).norm.const_mul _)
  filter_upwards with z
  rw [norm_mul, mul_comm ‖v z‖]
  exact mul_le_mul_of_nonneg_right (atom_kernel_decay hp hp₁ ha H ht z) (norm_nonneg _)

/-- For a Hardy distribution the large-scale limit holds for every Schwartz cutoff. -/
theorem tendsto_convolveDistribution_atTop {d N : ℕ} {p : ℝ}
    (had : Admissible d p N) (H : Schwartz d) (f : Tempered d) (hf : IsHardy p N f) :
    Tendsto (fun t => convolveDistribution H f t)
      (comap (Subtype.val : Scale → ℝ) atTop) (𝓝 0) := by
  obtain ⟨_, _, _, _, hC⟩ :=
    AtomicCharacterization.atomic_characterization d p N had
  obtain ⟨c, a, hatoms, hc, hsum⟩ := ((hC 2 (Or.inl rfl) f).1.mp hf)
  choose I hI using hatoms
  let b (j : ℕ) := ofIntegrable (a j) (IsAtom.integrable (hI j))
  have hcs := coefficient_summable had.2.1 had.2.2.1 hc
  let k := cancellationOrder d p + 1
  let B := SchwartzMap.seminorm ℂ 0 0 H + (d : ℝ) ^ k * SchwartzMap.seminorm ℂ 0 k H
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro v
  change Tendsto (fun t => convolveDistribution H f t v) _ (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C := (B * ∫ z, ‖v z‖) * ∑' j, ‖c j‖
  have hR : Tendsto (fun t : Scale => t.val)
      (comap (Subtype.val : Scale → ℝ) atTop) atTop := tendsto_comap
  have hlim : Tendsto (fun t : Scale => (t.val ^ d)⁻¹ * C)
      (comap (Subtype.val : Scale → ℝ) atTop) (𝓝 0) := by
    have hi : Tendsto (fun t : Scale => t.val⁻¹) _ (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hR
    simpa only [← inv_pow, zero_pow had.1.ne', zero_mul] using (hi.pow d).mul_const C
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [(tendsto_atTop.1 hR) 1] with t ht
  have hlim' : Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range n, c j * convolveDistribution H (b j) t v)
      atTop (𝓝 (convolveDistribution H f t v)) := by
    simp only [convolveDistribution_apply, b, ofIntegrable_apply]
    exact hsum (testConvolution H t v)
  apply le_of_tendsto' hlim'.norm
  intro n
  have hB (j : ℕ) : ‖convolveDistribution H (b j) t v‖ ≤
      ((t.val ^ d)⁻¹ * B) * ∫ z, ‖v z‖ :=
    atom_cutoff_pairing_bound had.2.1 had.2.2.1 (hI j) H ht v
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖c j‖ * ‖convolveDistribution H (b j) t v‖ := by
      simpa only [norm_mul] using norm_sum_le (Finset.range n) (fun j => c j * convolveDistribution H (b j) t v)
    _ ≤ ∑ j ∈ Finset.range n, ‖c j‖ * (((t.val ^ d)⁻¹ * B) * ∫ z, ‖v z‖) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)
    _ = (((t.val ^ d)⁻¹ * B) * ∫ z, ‖v z‖) * ∑ j ∈ Finset.range n, ‖c j‖ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; exact mul_comm _ _
    _ ≤ (t.val ^ d)⁻¹ * C := by
      rw [show (t.val ^ d)⁻¹ * C =
        (((t.val ^ d)⁻¹ * B) * ∫ z, ‖v z‖) * ∑' j, ‖c j‖ by dsimp [C]; ring]
      apply mul_le_mul_of_nonneg_left (hcs.sum_le_tsum _ (fun j _ => norm_nonneg _))
      positivity

theorem hardyLowFrequencyLimit :
    Specs.FourierAN06.Hardy.ConicalSquareForward.HardyLowFrequencyLimit := by
  intro d N p had ψ Φ _ _ f hf
  exact tendsto_convolveDistribution_atTop had Φ f hf

/-! ### The conical estimate for one atom -/

private theorem eLpNorm_two_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]

private theorem lintegral_enorm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] {f : X → E} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) = eLpNorm f 2 μ ^ (2 : ℕ) := by
  rw [eLpNorm_two_eq hf, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

private theorem measurable_scale_density (k : ℕ) :
    Measurable (fun t : Scale => ENNReal.ofReal ((t.val ^ k)⁻¹)) :=
  (measurable_subtype_coe.pow_const _).inv.ennreal_ofReal

private theorem lintegral_scaleMeasure_one (g : ℝ → ℝ≥0∞) :
    (∫⁻ t : Scale, g t.val ∂scaleMeasure 1) = ∫⁻ t, g t ∂Reproducing.scaleMeasure := by
  change (∫⁻ t : Scale, g t.val ∂scaleVolume.withDensity
      (fun t : Scale => ENNReal.ofReal ((t.val ^ 1)⁻¹))) = _
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_scale_density 1)
    (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
  unfold Reproducing.scaleMeasure
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hm (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  change (∫⁻ t : Scale, ENNReal.ofReal ((t.val ^ 1)⁻¹) * g t.val
      ∂((volume : Measure ℝ).comap Subtype.val)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * g t
  simp only [pow_one]
  exact lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
    (fun t => ENNReal.ofReal t⁻¹ * g t)

private theorem lintegral_ball_weight {d : ℕ} (g : Scale → ℝ≥0∞) :
    (∫⁻ t : Scale, (ENNReal.ofReal t.val) ^ d * g t ∂scaleMeasure (d + 1)) =
      ∫⁻ t : Scale, g t ∂scaleMeasure 1 := by
  unfold scaleMeasure Specs.FourierAN06.Hardy.ConicalSquareDefinition.scaleMeasure
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_scale_density _)
      (Eventually.of_forall fun t => ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (measurable_scale_density 1)
      (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro t
  change ENNReal.ofReal ((t.val ^ (d + 1))⁻¹) * (ENNReal.ofReal t.val ^ d * g t) =
    ENNReal.ofReal ((t.val ^ 1)⁻¹) * g t
  rw [← mul_assoc, ← ENNReal.ofReal_pow t.property.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg t.property.le _))]
  congr 2
  rw [pow_add, pow_one]
  field_simp [t.property.ne']

private theorem lintegral_coneSquare {d : ℕ} {F : UpperHalfSpace d → ℂ} (hF : Measurable F) :
    (∫⁻ x, coneSquare F x ∂volume) =
      volume (Metric.ball (0 : Euclidean d) 1) *
        ∫⁻ t : Scale, (∫⁻ y, ‖F (y, t)‖ₑ ^ (2 : ℕ) ∂volume) ∂scaleMeasure 1 := by
  let μ : Measure (Euclidean d) := volume
  let ν := μ.prod (scaleMeasure (d + 1))
  let V := μ (Metric.ball 0 1)
  let region : Set (Euclidean d × UpperHalfSpace d) :=
    {z | dist z.2.1 z.1 < z.2.2.val}
  let g : Euclidean d × UpperHalfSpace d → ℝ≥0∞ :=
    region.indicator (fun z => ‖F z.2‖ₑ ^ (2 : ℕ))
  have hm : MeasurableSet region := (isOpen_lt
    ((continuous_fst.comp continuous_snd).dist continuous_fst)
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).measurableSet
  have hg : Measurable g := ((hF.enorm.pow_const 2).comp measurable_snd).indicator hm
  have hex (x : Euclidean d) : (∫⁻ z, g (x,z) ∂ν) = coneSquare F x :=
    lintegral_indicator (isOpen_cone x).measurableSet _
  have hslice (z : UpperHalfSpace d) :
      (∫⁻ x, g (x,z) ∂μ) =
        (ENNReal.ofReal z.2.val) ^ d * V * ‖F z‖ₑ ^ (2 : ℕ) := by
    have he : (fun x => g (x,z)) =
        (Metric.ball z.1 z.2.val).indicator (fun _ => ‖F z‖ₑ ^ (2 : ℕ)) := by
      funext x
      by_cases hx : x ∈ Metric.ball z.1 z.2.val
      · rw [Set.indicator_of_mem hx]
        apply Set.indicator_of_mem
        change dist z.1 x < z.2.val
        rw [dist_comm]
        exact hx
      · rw [Set.indicator_of_notMem hx]
        apply Set.indicator_of_notMem
        change ¬ dist z.1 x < z.2.val
        rw [dist_comm]
        exact hx
    rw [he, lintegral_indicator_const Metric.isOpen_ball.measurableSet, mul_comm,
      volume_ball_scale _ z.2.property]
  simp_rw [← hex]
  rw [lintegral_lintegral_swap (μ := μ) (ν := ν) (f := fun x z => g (x,z)) hg.aemeasurable]
  simp_rw [hslice]
  rw [show (∫⁻ z, ENNReal.ofReal z.2.val ^ d * V * ‖F z‖ₑ ^ (2 : ℕ) ∂ν) =
      ∫⁻ t : Scale, (∫⁻ y, ENNReal.ofReal t.val ^ d * V * ‖F (y,t)‖ₑ ^ (2 : ℕ) ∂μ)
        ∂scaleMeasure (d + 1) by
      apply lintegral_prod_symm'
      exact ((measurable_subtype_coe.comp measurable_snd).ennreal_ofReal.pow_const _ |>.mul
        measurable_const).mul (hF.enorm.pow_const _)]
  let J (t : Scale) := ∫⁻ y, ‖F (y,t)‖ₑ ^ (2 : ℕ) ∂μ
  have hJ : Measurable J := (hF.enorm.pow_const (2 : ℕ)).lintegral_prod_left'
  have hinner (t : Scale) :
      (∫⁻ y, ENNReal.ofReal t.val ^ d * V * ‖F (y,t)‖ₑ ^ (2 : ℕ) ∂μ) =
        V * (ENNReal.ofReal t.val ^ d * J t) := by
    have hm' : Measurable (fun y : Euclidean d => ‖F (y,t)‖ₑ ^ (2 : ℕ)) :=
      (hF.comp (measurable_id.prodMk measurable_const)).enorm.pow_const _
    calc
      _ = (ENNReal.ofReal t.val ^ d * V) * J t := lintegral_const_mul _ hm'
      _ = _ := by ac_rfl
  simp_rw [hinner]
  have hJ' : Measurable (fun t : Scale => ENNReal.ofReal t.val ^ d * J t) :=
    (measurable_subtype_coe.ennreal_ofReal.pow_const d).mul hJ
  calc
    _ = V * ∫⁻ t : Scale, ENNReal.ofReal t.val ^ d * J t ∂scaleMeasure (d + 1) :=
      lintegral_const_mul _ hJ'
    _ = _ := congrArg (V * ·) (lintegral_ball_weight J)

private theorem convolve_eq_reproducing_convolution {d : ℕ} (H : Schwartz d)
    {a : Euclidean d → ℂ} (ha : Integrable a volume) (t : Scale) (y : Euclidean d) :
    convolve H (ofIntegrable a ha) t y = Reproducing.convolution (Reproducing.scale H t.val) a y := by
  rw [convolve_ofIntegrable_apply]
  change (∫ z, kernelTest H t y z * a z) =
    ∫ z, Reproducing.scale H t.val z * a (y - z)
  have he (z : Euclidean d) : kernelTest H t y z * a z =
      Reproducing.scale H t.val (y - z) * a z := by rw [kernelTest_apply]; rfl
  simp_rw [he]
  symm
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun z => Reproducing.scale H t.val (y - z) * a z) volume y)

private theorem conical_L2_identity {d : ℕ} (hd : 0 < d) {ψ : Schwartz d}
    (hψ : Reproducing.IsNormalizedKernel ψ) {a : Euclidean d → ℂ}
    (ha : Integrable a volume) (ha₂ : MemLp a 2 volume) :
    (∫⁻ x, squareFunction ψ (ofIntegrable a ha) x ^ (2 : ℕ) ∂volume) =
      volume (Metric.ball (0 : Euclidean d) 1) * eLpNorm a 2 volume ^ (2 : ℕ) := by
  let f : Reproducing.L2 d := ha₂.toLp a
  let F : UpperHalfSpace d → ℂ := fun z => convolve ψ (ofIntegrable a ha) z.2 z.1
  change (∫⁻ x, conicalSquare F x ^ (2 : ℕ) ∂volume) = _
  simp_rw [conicalSquare_sq]
  rw [lintegral_coneSquare (measurable_convolve_ofIntegrable ψ ha)]
  have hf (t : Scale) :
      (∫⁻ y, ‖F (y,t)‖ₑ ^ (2 : ℕ) ∂volume) =
        ENNReal.ofReal (‖Reproducing.convolutionL2 ψ t.val f‖ ^ 2) := by
    let g := Reproducing.convolutionL2 ψ t.val f
    have hcong : (g : Euclidean d → ℂ) =ᵐ[volume] fun y => F (y,t) := by
      refine (Reproducing.convolution_memL2 d ψ t.val t.property f).2.trans ?_
      apply Eventually.of_forall
      intro y
      change _ = convolve ψ (ofIntegrable a ha) t y
      rw [convolve_eq_reproducing_convolution]
      change (∫ z, Reproducing.scale ψ t.val z * f (y - z)) =
        ∫ z, Reproducing.scale ψ t.val z * a (y - z)
      rw [← integral_sub_left_eq_self (fun z => Reproducing.scale ψ t.val z * f (y - z)) volume y,
        ← integral_sub_left_eq_self (fun z => Reproducing.scale ψ t.val z * a (y - z)) volume y]
      simp only [sub_sub_cancel]
      exact integral_congr_ae (ha₂.coeFn_toLp.mono fun z hz =>
        congrArg (Reproducing.scale ψ t.val (y - z) * ·) hz)
    have he : (fun y => ‖F (y,t)‖ₑ ^ (2 : ℕ)) =ᵐ[volume]
        fun y => ‖g y‖ₑ ^ (2 : ℕ) :=
      hcong.mono fun y hy => congrArg (fun z : ℂ => ‖z‖ₑ ^ (2 : ℕ)) hy.symm
    rw [lintegral_congr_ae he]
    rw [lintegral_enorm_sq (Lp.aestronglyMeasurable g), ← Lp.enorm_def,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_congr hf, lintegral_scaleMeasure_one
    (fun t => ENNReal.ofReal (‖Reproducing.convolutionL2 ψ t f‖ ^ 2))]
  obtain ⟨hi, he⟩ := Reproducing.square_identity_L2 d hd ψ hψ f
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => sq_nonneg _), he, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, Lp.enorm_toLp]

private theorem near_square_moment {d N : ℕ} {p A : ℝ} {ψ : Schwartz d}
    (had : Admissible d p N) (hψ : Reproducing.IsNormalizedKernel ψ) (hA : 0 < A)
    {I : Cube d} {a : Euclidean d → ℂ} (ha : IsAtom p 2 (cancellationOrder d p) I a) :
    (∫⁻ x in Metric.ball I.1 (A * (I.2 : ℝ)),
      squareFunction ψ (ofIntegrable a ha.integrable) x ^ p) ≤
      ((volume (Metric.ball (0 : Euclidean d) 1)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal A ^ d * volume (Metric.ball (0 : Euclidean d) 1)) ^
            (p⁻¹ - (2 : ℝ)⁻¹)) ^ p := by
  let V := volume (cubeSet I)
  let U := Metric.ball I.1 (A * (I.2 : ℝ))
  let W := volume (Metric.ball (0 : Euclidean d) 1)
  let B := ENNReal.ofReal A ^ d * W
  let β := p⁻¹ - (2 : ℝ)⁻¹
  let S := squareFunction ψ (ofIntegrable a ha.integrable)
  have hp := had.2.1
  have hβ : 0 ≤ β := by
    dsimp [β]
    linarith [(one_le_inv₀ hp).2 had.2.2.1]
  have hvol : volume U = B * V := by
    dsimp [U, V, B, W]
    rw [volume_ball_scale _ (mul_pos hA I.2.property), volume_cubeSet,
      ENNReal.ofReal_mul hA.le, mul_pow]
    ac_rfl
  have hsize : eLpNorm a 2 volume ≤ V ^ (-β) := by
    convert (atom_memLp_two ha).2 using 2
    dsimp [β]
    rw [one_div]
    ring
  have hS : Measurable S :=
    measurable_conicalSquare _ (measurable_convolve_ofIntegrable ψ ha.integrable)
  have hlocal :=
    eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := volume.restrict U)
      hp (show p ≤ (2 : ℝ) by linarith [had.2.2.1]) hS.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, one_div,
    Measure.restrict_apply_univ, ENNReal.rpow_ofNat] at hlocal
  have hwhole : (∫⁻ x in U, S x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) ≤ W ^ (1 / 2 : ℝ) * V ^ (-β) := by
    refine (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl)
      (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans ?_
    rw [conical_L2_identity had.1 hψ ha.integrable ha.2.2.1,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
    exact mul_le_mul_right hsize _
  have hlocal' : (∫⁻ x in U, S x ^ p) ^ p⁻¹ ≤
      (∫⁻ x in U, S x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) * volume U ^ β := by
    simpa only [one_div, β] using hlocal
  apply (ENNReal.rpow_inv_le_iff hp).mp
  change (∫⁻ x in U, S x ^ p) ^ p⁻¹ ≤ W ^ (1 / 2 : ℝ) * B ^ β
  refine hlocal'.trans ((mul_le_mul_left hwhole (volume U ^ β)).trans_eq ?_)
  rw [hvol, ENNReal.mul_rpow_of_nonneg _ _ hβ]
  calc
    _ = (W ^ (1 / 2 : ℝ) * B ^ β) * (V ^ (-β) * V ^ β) := by ac_rfl
    _ = _ := by rw [← ENNReal.rpow_add _ _ (cubeVolume_ne_zero I) (cubeVolume_ne_top I),
      neg_add_cancel, ENNReal.rpow_zero, mul_one]

private theorem scale_power_tail {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    (∫⁻ t : Scale, (Ioi u).indicator (fun s : ℝ => ENNReal.ofReal ((s ^ n)⁻¹) ^ (2 : ℕ))
      t.val ∂scaleMeasure 1) ≤ ENNReal.ofReal ((u ^ n)⁻¹) ^ (2 : ℕ) := by
  let g : ℝ → ℝ≥0∞ := (Ioi u).indicator (fun s => ENNReal.ofReal ((s ^ n)⁻¹) ^ (2 : ℕ))
  rw [show (∫⁻ t : Scale, g t.val ∂scaleMeasure 1) = ∫⁻ t, g t ∂Reproducing.scaleMeasure
    from lintegral_scaleMeasure_one g]
  have hgm : Measurable g :=
    ((measurable_id.pow_const _).inv.ennreal_ofReal.pow_const _).indicator measurableSet_Ioi
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
  unfold Reproducing.scaleMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hgm]
  have he : (fun t : ℝ => ENNReal.ofReal t⁻¹ * g t) =
      (Ioi u).indicator (fun t => ENNReal.ofReal (t ^ (-(2 * (n : ℝ)) - 1))) := by
    funext t
    by_cases ht : t ∈ Ioi u
    · have ht' := hu.trans ht
      change ENNReal.ofReal t⁻¹ * g t = _
      dsimp [g]
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (pow_nonneg ht'.le _)),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ht'.le)]
      congr 1
      rw [Real.rpow_sub ht', Real.rpow_one, Real.rpow_neg ht'.le,
        mul_comm (2 : ℝ), Real.rpow_mul ht'.le, Real.rpow_natCast, Real.rpow_two,
        inv_pow, div_eq_mul_inv, mul_comm]
    · simp [g, ht]
  change (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * g t) ≤ _
  rw [he, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hu.le)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : -(2 * (n : ℝ)) - 1 < -1 := by linarith
  have hi := integrableOn_Ioi_rpow_of_lt hlt hu
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hu.trans ht).le _),
    integral_Ioi_rpow_of_lt hlt hu]
  apply (ENNReal.ofReal_le_ofReal ?_).trans_eq
    (ENNReal.ofReal_pow (inv_nonneg.mpr (pow_nonneg hu.le n)) 2)
  rw [show -(2 * (n : ℝ)) - 1 + 1 = -(2 * (n : ℝ)) by ring,
    neg_div_neg_eq, Real.rpow_neg hu.le, mul_comm (2 : ℝ), Real.rpow_mul hu.le,
    Real.rpow_natCast, Real.rpow_two, ← inv_pow]
  exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ n * 2 by omega))

private theorem kernelTest_eq_zero_of_dist_lt {d : ℕ} {ψ : Schwartz d}
    (hψ : Reproducing.IsNormalizedKernel ψ) (t : Scale) {y z : Euclidean d}
    (h : t.val < dist y z) : kernelTest ψ t y z = 0 := by
  rw [kernelTest_apply]
  suffices ψ (t.val⁻¹ • (y - z)) = 0 by rw [this, smul_zero]
  by_contra hne
  have hm := Metric.mem_closedBall.mp (hψ.support (subset_tsupport _ hne))
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr t.property.le),
    ← dist_eq_norm, ← div_eq_inv_mul, div_le_iff₀ t.property, one_mul] at hm
  exact h.not_ge hm

private theorem atom_square_tail {d : ℕ} {p : ℝ} (hd : 0 < d) {ψ : Schwartz d}
    (hψ : Reproducing.IsNormalizedKernel ψ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {I : Cube d} {a : Euclidean d → ℂ} (ha : IsAtom p 2 (cancellationOrder d p) I a)
        (x : Euclidean d), 2 * (d : ℝ) * (I.2 : ℝ) ≤ dist x I.1 →
        squareFunction ψ (ofIntegrable a ha.integrable) x ≤
          C * volume (cubeSet I) ^ (-p⁻¹) *
            ENNReal.ofReal ((I.2 : ℝ) / dist x I.1) ^ (d + (cancellationOrder d p + 1)) := by
  let k := cancellationOrder d p + 1
  let n := d + k
  let W := volume (Metric.ball (0 : Euclidean d) 1)
  let M := SchwartzMap.seminorm ℂ 0 k ψ
  let C := W ^ (1 / 2 : ℝ) * ENNReal.ofReal (M * (d : ℝ) ^ k * (4 : ℝ) ^ n)
  refine ⟨C, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
    ENNReal.ofReal_lt_top, ?_⟩
  intro I a ha x hx
  let l : ℝ := I.2
  let R := dist x I.1
  let u := R / 4
  let B := M * ((d : ℝ) * l) ^ k * l ^ ((d : ℝ) * (1 - p⁻¹))
  let F : UpperHalfSpace d → ℂ := fun z => convolve ψ (ofIntegrable a ha.integrable) z.2 z.1
  have hl : 0 < l := I.2.property
  have hR : 0 < R := (mul_pos (by positivity : 0 < 2 * (d : ℝ)) hl).trans_le hx
  have hu : 0 < u := by dsimp [u]; positivity
  have hB : 0 ≤ B := by dsimp [B, M]; positivity
  let g (s : ℝ) : ℝ≥0∞ :=
    (Ioi u).indicator (fun s => ENNReal.ofReal ((s ^ n)⁻¹) ^ (2 : ℕ)) s
  have hF := measurable_convolve_ofIntegrable ψ ha.integrable
  have hpoint (t : Scale) (y : Euclidean d) (hy : y ∈ Metric.ball x t.val) :
      ‖F (y,t)‖ₑ ^ (2 : ℕ) ≤ (ENNReal.ofReal B) ^ (2 : ℕ) * g t.val := by
    by_cases ht : t.val ∈ Ioi u
    · have hv := atom_taylor_bound ha (kernelTest ψ t y)
      have hnorm : ‖F (y,t)‖ ≤ B * (t.val ^ n)⁻¹ := by
        rw [show F (y,t) = ∫ z, kernelTest ψ t y z * a z from
          convolve_ofIntegrable_apply ψ ha.integrable t y]
        calc
          _ ≤ ((t.val ^ n)⁻¹ * M) * ((d : ℝ) * l) ^ k * l ^ ((d : ℝ) * (1 - p⁻¹)) := by
            apply hv.trans
            exact mul_le_mul (mul_le_mul_of_nonneg_right (kernelTest_seminorm ψ k t y)
              (by positivity)) (atom_integral_norm ha) (integral_nonneg (fun _ => norm_nonneg _))
                (mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg t.property.le _))
                  (apply_nonneg _ _)) (by positivity))
          _ = _ := by dsimp [B]; ring
      dsimp only [g]
      rw [← ofReal_norm, Set.indicator_of_mem ht, ← mul_pow, ← ENNReal.ofReal_mul hB]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hnorm) _
    · have hz : (fun z => kernelTest ψ t y z * a z) =ᵐ[volume] 0 := by
        filter_upwards [ha.2.1] with z hz
        change kernelTest ψ t y z * a z = 0
        by_cases hmem : z ∈ cubeSet I
        · have hgeo := norm_sub_center_le hmem
          rw [← dist_eq_norm] at hgeo
          have hh := (dist_triangle x z I.1).trans
            (add_le_add (dist_triangle x y z) le_rfl)
          have hxy : dist x y < t.val := (dist_comm x y).trans_lt (Metric.mem_ball.mp hy)
          have hdist : t.val < dist y z := by
            change 2 * (d : ℝ) * l ≤ R at hx
            have ht' : t.val ≤ R / 4 := le_of_not_gt ht
            change R ≤ dist x y + dist y z + dist z I.1 at hh
            linarith
          rw [kernelTest_eq_zero_of_dist_lt hψ t hdist, zero_mul]
        · rw [hz hmem, mul_zero]
      have hh : F (y,t) = 0 := (convolve_ofIntegrable_apply ψ ha.integrable t y).trans
        (integral_eq_zero_of_ae hz)
      simp [hh]
  have hcone : coneSquare F x ≤
      (W * (ENNReal.ofReal B) ^ (2 : ℕ)) * ENNReal.ofReal ((u ^ n)⁻¹) ^ (2 : ℕ) := by
    rw [coneSquare_iterated F hF]
    calc
      _ ≤ ∫⁻ t : Scale, (ENNReal.ofReal t.val) ^ d * (W * (ENNReal.ofReal B) ^ (2 : ℕ) * g t.val)
          ∂scaleMeasure (d + 1) := by
        apply lintegral_mono
        intro t
        calc
          _ ≤ ∫⁻ _ in Metric.ball x t.val, (ENNReal.ofReal B) ^ (2 : ℕ) * g t.val :=
            lintegral_mono_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (hpoint t))
          _ = _ := by rw [setLIntegral_const, volume_ball_scale _ t.property]; dsimp [W]; ac_rfl
      _ = (W * (ENNReal.ofReal B) ^ (2 : ℕ)) * ∫⁻ t : Scale, g t.val ∂scaleMeasure 1 := by
        rw [lintegral_ball_weight]
        have hgm : Measurable (fun t : Scale => g t.val) :=
          ((measurable_id.pow_const _).inv.ennreal_ofReal.pow_const _ |>.indicator measurableSet_Ioi).comp measurable_subtype_coe
        rw [lintegral_const_mul _ hgm]
      _ ≤ _ := mul_le_mul_right (scale_power_tail (by omega : 0 < n) hu) _
  change coneSquare F x ^ (1 / 2 : ℝ) ≤ _
  refine (ENNReal.rpow_le_rpow hcone (by norm_num)).trans_eq ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  have hsqrt (b : ℝ≥0∞) : (b ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = b := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsqrt, hsqrt, mul_assoc]
  have hpow : l ^ ((d : ℝ) * (1 - p⁻¹)) = l ^ d * l ^ ((d : ℝ) * (-p⁻¹)) := by
    rw [← Real.rpow_natCast l d, ← Real.rpow_add hl]
    congr 1
    ring
  have he : B * (u ^ n)⁻¹ =
      (M * (d : ℝ) ^ k * (4 : ℝ) ^ n) * l ^ ((d : ℝ) * (-p⁻¹)) * (l / R) ^ n := by
    dsimp [B, u, n]
    rw [hpow, mul_pow, div_pow, div_pow, pow_add l]
    field_simp
    ring
  rw [← ENNReal.ofReal_mul hB, he, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ← mul_assoc,
    volume_cubeSet]
  have hV : (ENNReal.ofReal l ^ d) ^ (-p⁻¹) = ENNReal.ofReal (l ^ ((d : ℝ) * (-p⁻¹))) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hl]
  rw [hV]
  dsimp [C]
  ac_rfl

private theorem far_square_moment {d N : ℕ} {p A : ℝ}
    (had : Admissible d p N) (hA : 1 ≤ A) (I : Cube d)
    {S : Euclidean d → ℝ≥0∞} (C : ℝ≥0∞)
    (hC : ∀ x, A * (I.2 : ℝ) ≤ dist x I.1 →
      S x ≤ C * volume (cubeSet I) ^ (-p⁻¹) *
        ENNReal.ofReal ((I.2 : ℝ) / dist x I.1) ^ (d + (cancellationOrder d p + 1))) :
    (∫⁻ x in (Metric.ball I.1 (A * (I.2 : ℝ)))ᶜ, S x ^ p) ≤
      (C * 2 ^ (d + (cancellationOrder d p + 1))) ^ p *
        ∫⁻ x : Euclidean d,
          ENNReal.ofReal ((1 + ‖x‖) ^ (-((d + (cancellationOrder d p + 1) : ℕ) * p))) := by
  let n := d + (cancellationOrder d p + 1)
  let q := (n : ℝ) * p
  let l : ℝ := I.2
  let V := volume (cubeSet I)
  let U := (Metric.ball I.1 (A * l))ᶜ
  let K := (C * (2 : ℝ≥0∞) ^ n) ^ p
  let G (x : Euclidean d) := ENNReal.ofReal ((1 + dist x I.1 / l) ^ (-q))
  have hp := had.2.1
  have hl : 0 < l := I.2.property
  have hVp : (V ^ (-p⁻¹)) ^ p = V⁻¹ := by
    rw [← ENNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_neg_one]
  have hG : Measurable G :=
    (measurable_const.add ((continuous_id.dist continuous_const).measurable.div_const l)
      |>.pow_const _).ennreal_ofReal
  have hpoint (x : Euclidean d) (hx : x ∈ U) : S x ^ p ≤ (K * V⁻¹) * G x := by
    let R := dist x I.1
    have hx' : A * l ≤ R := le_of_not_gt hx
    have hlR : l ≤ R := (le_mul_of_one_le_left hl.le hA).trans hx'
    have hR := hl.trans_le hlR
    have hratio : l / R ≤ 2 * (1 + R / l)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hR (by positivity), mul_add, mul_one,
        show l * (R / l) = R by field_simp]
      linarith
    have hratio' : ENNReal.ofReal (l / R) ^ n ≤
        (2 : ℝ≥0∞) ^ n * ENNReal.ofReal ((1 + R / l)⁻¹) ^ n := by
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_pow]
        using pow_le_pow_left' (ENNReal.ofReal_le_ofReal hratio) n
    have hpow : (ENNReal.ofReal ((1 + R / l)⁻¹) ^ n) ^ p = G x := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (1 + R / l)⁻¹), ← Real.rpow_neg_one,
        ← Real.rpow_mul (by positivity : 0 ≤ 1 + R / l)]
      simp [G, R, q]
    apply (ENNReal.rpow_le_rpow (hC x hx') hp.le).trans
    refine (ENNReal.rpow_le_rpow (mul_le_mul_right hratio' _) hp.le).trans_eq ?_
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hpow, K]
    rw [show ((volume (cubeSet I)) ^ (-p⁻¹)) ^ p = V⁻¹ from hVp]
    ac_rfl
  calc
    _ ≤ ∫⁻ x in U, (K * V⁻¹) * G x :=
      lintegral_mono_ae ((ae_restrict_mem Metric.isOpen_ball.measurableSet.compl).mono hpoint)
    _ ≤ ∫⁻ x, (K * V⁻¹) * G x := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ hG, scaled_radial_lintegral I.1 hl q]
      have hV : ENNReal.ofReal l ^ d = V := (volume_cubeSet I).symm
      rw [hV, ← mul_assoc, mul_assoc K, ENNReal.inv_mul_cancel
        (cubeVolume_ne_zero I) (cubeVolume_ne_top I), mul_one]

private theorem atom_square_moment {d N : ℕ} {p : ℝ} (had : Admissible d p N)
    {ψ : Schwartz d} (hψ : Reproducing.IsNormalizedKernel ψ) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ {I : Cube d} {a : Euclidean d → ℂ}
      (ha : IsAtom p 2 (cancellationOrder d p) I a),
        (∫⁻ x, squareFunction ψ (ofIntegrable a ha.integrable) x ^ p) ≤ M := by
  obtain ⟨C, hC, htail⟩ := atom_square_tail (p := p) had.1 hψ
  let A := 2 * (d : ℝ)
  let n := d + (cancellationOrder d p + 1)
  let q := (n : ℝ) * p
  let W := volume (Metric.ball (0 : Euclidean d) 1)
  let B := ENNReal.ofReal A ^ d * W
  let β := p⁻¹ - (2 : ℝ)⁻¹
  let J := ∫⁻ x : Euclidean d, ENNReal.ofReal ((1 + ‖x‖) ^ (-q))
  let M := (W ^ (1 / 2 : ℝ) * B ^ β) ^ p + (C * 2 ^ n) ^ p * J
  have hA : 1 ≤ A := by
    have h : (1 : ℝ) ≤ d := by exact_mod_cast had.1
    dsimp [A]
    linarith
  have hp := had.2.1
  have hq : (d : ℝ) < q := by
    have hpos := mul_pos (cancellation_exponent_pos d p) hp
    have hm : (d : ℝ) * (1 - p⁻¹) * p = (d : ℝ) * p - d := by field_simp
    rw [add_mul, hm] at hpos
    dsimp [q, n]
    push_cast at hpos ⊢
    linarith
  have hJ : J < ⊤ := by
    apply Integrable.lintegral_lt_top
    apply integrable_one_add_norm
    simpa [finrank_euclideanSpace] using hq
  have hβ : 0 ≤ β := by
    dsimp [β]
    linarith [(one_le_inv₀ hp).mpr had.2.2.1]
  have hW : W < ⊤ := measure_ball_lt_top
  have hB : B < ⊤ := ENNReal.mul_lt_top (by finiteness) hW
  have hM : M < ⊤ := by
    apply ENNReal.add_lt_top.mpr
    refine ⟨ENNReal.rpow_lt_top_of_nonneg hp.le ?_, ENNReal.mul_lt_top ?_ hJ⟩
    · exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hW.ne).ne
        (ENNReal.rpow_lt_top_of_nonneg hβ hB.ne).ne
    · exact ENNReal.rpow_lt_top_of_nonneg hp.le (ENNReal.mul_ne_top hC.ne (by finiteness))
  refine ⟨M, hM, ?_⟩
  intro I a ha
  rw [← lintegral_add_compl _ Metric.isOpen_ball.measurableSet (s := Metric.ball I.1 (A * (I.2 : ℝ)))]
  exact add_le_add (near_square_moment had hψ (zero_lt_one.trans_le hA) ha)
    (far_square_moment had hA I C (htail ha))

/-! ### Passage to atomic expansions -/

private theorem conicalSquare_eq_eLpNorm {d : ℕ} (F : UpperHalfSpace d → ℂ)
    (hF : Measurable F) (x : Euclidean d) :
    conicalSquare F x = eLpNorm F 2
      (((volume : Measure (Euclidean d)).prod (scaleMeasure (d + 1))).restrict (cone x)) :=
  (eLpNorm_two_eq hF.aestronglyMeasurable).symm

private theorem atomic_convolution_approximation {d : ℕ} (ψ : Schwartz d)
    {c : ℕ → ℂ} {a : ℕ → Euclidean d → ℂ} {f : Tempered d}
    (ha : ∀ j, Integrable (a j) volume) (h : DistributionalSum c a f) :
    let G (j : ℕ) (z : UpperHalfSpace d) := convolve ψ (ofIntegrable (a j) (ha j)) z.2 z.1
    let P (n : ℕ) : UpperHalfSpace d → ℂ := ∑ j ∈ Finset.range n, c j • G j
    (∀ n, Measurable (P n)) ∧
      ∀ z : UpperHalfSpace d, Tendsto (fun n => P n z) atTop (𝓝 (convolve ψ f z.2 z.1)) := by
  let G (j : ℕ) (z : UpperHalfSpace d) := convolve ψ (ofIntegrable (a j) (ha j)) z.2 z.1
  let P (n : ℕ) : UpperHalfSpace d → ℂ := ∑ j ∈ Finset.range n, c j • G j
  change (∀ n, Measurable (P n)) ∧
    ∀ z : UpperHalfSpace d, Tendsto (fun n => P n z) atTop (𝓝 (convolve ψ f z.2 z.1))
  constructor
  · intro n
    change Measurable (fun z => P n z)
    simp only [P, Finset.sum_apply, Pi.smul_apply]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const : Measurable (fun _ : UpperHalfSpace d => c j)).smul
        (measurable_convolve_ofIntegrable ψ (ha j))
  · intro z
    simpa only [P, G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, convolve,
      Specs.FourierAN06.Hardy.RealHardyDefinitions.convolve, ofIntegrable_apply]
      using h (kernelTest ψ z.2 z.1)

/-- The square function of a Hardy distribution is measurable for every Schwartz kernel. -/
theorem measurable_squareFunction_of_isHardy {d N : ℕ} {p : ℝ} (had : Admissible d p N)
    (ψ : Schwartz d) (f : Tempered d) (hf : IsHardy p N f) :
    Measurable (squareFunction ψ f) := by
  obtain ⟨_, _, _, _, hC⟩ := AtomicCharacterization.atomic_characterization d p N had
  obtain ⟨c, a, hatoms, _, hsum⟩ := ((hC 2 (Or.inl rfl) f).1.mp hf)
  choose I hI using hatoms
  obtain ⟨hP, hlim⟩ := atomic_convolution_approximation ψ
    (fun j => IsAtom.integrable (hI j)) hsum
  exact measurable_conicalSquare _ (measurable_of_tendsto_metrizable hP (tendsto_pi_nhds.mpr hlim))

private theorem atomic_expansion_square_bound {d : ℕ} {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (ψ : Schwartz d) {c : ℕ → ℂ} {a : ℕ → Euclidean d → ℂ} {f : Tempered d}
    (h : IsAtomicExpansion p 2 (cancellationOrder d p) c a f)
    (M : ℝ≥0∞)
    (hM : ∀ {I : Cube d} {a : Euclidean d → ℂ} (ha : IsAtom p 2 (cancellationOrder d p) I a),
      (∫⁻ x, squareFunction ψ (ofIntegrable a ha.integrable) x ^ p) ≤ M) :
    (∫⁻ x, squareFunction ψ f x ^ p) ≤ M * coefficientPSum p c := by
  classical
  obtain ⟨hatoms, _, hsum⟩ := h
  choose I hI using hatoms
  let b (j : ℕ) : Tempered d := ofIntegrable (a j) (IsAtom.integrable (hI j))
  let F (z : UpperHalfSpace d) := convolve ψ f z.2 z.1
  let G (j : ℕ) (z : UpperHalfSpace d) := convolve ψ (b j) z.2 z.1
  let P (n : ℕ) : UpperHalfSpace d → ℂ := ∑ j ∈ Finset.range n, c j • G j
  have hG (j : ℕ) : Measurable (G j) := measurable_convolve_ofIntegrable ψ (IsAtom.integrable (hI j))
  obtain ⟨hP, hlim⟩ : (∀ n, Measurable (P n)) ∧
      ∀ z : UpperHalfSpace d, Tendsto (fun n => P n z) atTop (𝓝 (F z)) :=
    atomic_convolution_approximation ψ (fun j => IsAtom.integrable (hI j)) hsum
  have hpoint (x : Euclidean d) : (conicalSquare F x) ^ p ≤
      ∑' j, ‖c j‖ₑ ^ p * (conicalSquare (G j) x) ^ p := by
    let T := ∑' j, ‖c j‖ₑ ^ p * (conicalSquare (G j) x) ^ p
    let ν := ((volume : Measure (Euclidean d)).prod
      (scaleMeasure (d + 1))).restrict (cone x)
    have hfinite (n : ℕ) : conicalSquare (P n) x ≤ T ^ p⁻¹ := by
      rw [ENNReal.le_rpow_inv_iff hp]
      calc
        _ ≤ (∑ j ∈ Finset.range n, ‖c j‖ₑ * conicalSquare (G j) x) ^ p := by
          apply ENNReal.rpow_le_rpow _ hp.le
          rw [conicalSquare_eq_eLpNorm _ (hP n)]
          change eLpNorm (P n) 2 ν ≤ _
          refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
          apply Finset.sum_le_sum
          intro j _
          rw [conicalSquare_eq_eLpNorm _ (hG j)]
          exact eLpNorm_const_smul_le
        _ ≤ ∑ j ∈ Finset.range n, (‖c j‖ₑ * conicalSquare (G j) x) ^ p :=
          sum_rpow_le hp hp₁ _ _
        _ ≤ _ := by
          simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
          exact ENNReal.sum_le_tsum _
    have hL : coneSquare F x ≤ (T ^ p⁻¹) ^ (2 : ℕ) := by
      change (∫⁻ z, ‖F z‖ₑ ^ (2 : ℕ) ∂ν) ≤ _
      calc
        _ = ∫⁻ z, liminf (fun n => ‖P n z‖ₑ ^ (2 : ℕ)) atTop ∂ν := by
          apply lintegral_congr
          intro z
          simpa only [ENNReal.rpow_ofNat] using
            ((hlim z).enorm.ennrpow_const (2 : ℝ)).liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ z, ‖P n z‖ₑ ^ (2 : ℕ) ∂ν) atTop :=
          lintegral_liminf_le (fun n => (hP n).enorm.pow_const _)
        _ ≤ _ := by
          apply liminf_le_of_frequently_le'
          apply Eventually.frequently
          exact Eventually.of_forall fun n => by
            change coneSquare (P n) x ≤ (T ^ p⁻¹) ^ (2 : ℕ)
            rw [← conicalSquare_sq]
            exact pow_le_pow_left' (hfinite n) _
    have hS : conicalSquare F x ≤ T ^ p⁻¹ := by
      change coneSquare F x ^ (1 / 2 : ℝ) ≤ _
      refine (ENNReal.rpow_le_rpow hL (by norm_num)).trans_eq ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    exact (ENNReal.le_rpow_inv_iff hp).mp hS
  have hS (j : ℕ) : Measurable (conicalSquare (G j)) := measurable_conicalSquare _ (hG j)
  change (∫⁻ x, conicalSquare F x ^ p) ≤ _
  calc
    _ ≤ ∫⁻ x, ∑' j, ‖c j‖ₑ ^ p * (conicalSquare (G j) x) ^ p := lintegral_mono hpoint
    _ = ∑' j, ‖c j‖ₑ ^ p * ∫⁻ x, (conicalSquare (G j) x) ^ p := by
      have hm (j : ℕ) : Measurable (fun x => ‖c j‖ₑ ^ p * (conicalSquare (G j) x) ^ p) :=
        measurable_const.mul ((hS j).pow_const p)
      calc
        _ = ∑' j, ∫⁻ x, ‖c j‖ₑ ^ p * (conicalSquare (G j) x) ^ p :=
          lintegral_tsum (fun j => (hm j).aemeasurable)
        _ = _ := tsum_congr (fun j => lintegral_const_mul _ ((hS j).pow_const p))
    _ ≤ _ := by
      change _ ≤ M * ∑' j, ‖c j‖ₑ ^ p
      calc
        _ ≤ ∑' j, M * ‖c j‖ₑ ^ p := by
          apply ENNReal.tsum_le_tsum
          intro j
          rw [mul_comm M]
          exact mul_le_mul_right (hM (hI j)) _
        _ = _ := ENNReal.tsum_mul_left

theorem hardySquareBound : Specs.FourierAN06.Hardy.ConicalSquareForward.HardySquareBound := by
  intro d N p had ψ Φ hpair _hψ
  obtain ⟨M, hM, hatom⟩ := atom_square_moment had hpair.normalized
  obtain ⟨_, C₂, _, hC₂, hC⟩ := AtomicCharacterization.atomic_characterization d p N had
  let K : ℝ≥0 := (M ^ p⁻¹).toNNReal + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hK' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
  have hMK : M ^ p⁻¹ ≤ (K : ℝ≥0∞) := by
    have hM' := ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr had.2.1.le) hM.ne
    rw [← ENNReal.coe_toNNReal hM'.ne]
    exact_mod_cast (show (M ^ p⁻¹).toNNReal ≤ K from le_add_of_nonneg_right (by positivity))
  refine ⟨K * C₂, mul_pos hK hC₂, ?_⟩
  intro f _hf
  have hbound : squareENorm p ψ f ≤
      (K : ℝ≥0∞) * atomicENorm p 2 (cancellationOrder d p) f := by
    unfold atomicENorm Specs.FourierAN06.Hardy.RealHardyDefinitions.atomicENorm
    simp_rw [ENNReal.mul_iInf_of_ne hK' ENNReal.coe_ne_top]
    refine le_iInf fun c => le_iInf fun a => le_iInf fun h => ?_
    have hm := atomic_expansion_square_bound had.2.1 had.2.2.1 ψ h M hatom
    calc
      _ ≤ (M * coefficientPSum p c) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow hm (inv_nonneg.mpr had.2.1.le)
      _ = M ^ p⁻¹ * coefficientPSum p c ^ p⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr had.2.1.le)
      _ ≤ _ := mul_le_mul_left hMK _
  exact hbound.trans (by simpa only [ENNReal.coe_mul, mul_assoc] using
    (mul_le_mul_right (hC 2 (Or.inl rfl) f).2.2 (K : ℝ≥0∞)))

end FourierAN06.Hardy.ConicalSquareForward

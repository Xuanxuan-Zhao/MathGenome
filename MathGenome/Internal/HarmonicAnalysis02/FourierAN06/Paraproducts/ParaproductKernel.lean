import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.ParaproductKernel
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.FormData
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.ParaproductEmbedding
import Batteries.Tactic.OpenPrivate

/-! # A standard kernel for the continuous BMO paraproduct -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Distributions Convolution ComplexConjugate

namespace FourierAN06.Paraproducts

open Specs.FourierAN06.Paraproducts
open Specs.FourierAN06.Testing (Euclidean Test TestForm StandardKernelForm
  SeparatedSupports WeakBoundedness NormalizedTest cubeBMOENormValue kernelPairing)
open Specs.AN06.SingularIntegrals
open FourierAN06.Testing.Reproducing (L2 convolution scale scaleMeasure)

open private convolution_reflected scaleConvolution_measurable scale_eq_zero scale_pos_ae
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.ParaproductEmbedding

variable {d : ℕ}

private theorem testAsL2_norm_sq (f : Test d) :
    ‖testAsL2 f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂volume := by
  let u := testAsL2 f
  change ‖u‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  change Complex.reCLM (∫ x : Euclidean d, ⟪u x, u x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u)]
  apply integral_congr_ae
  have hu : u =ᵐ[volume] (f : Euclidean d → ℂ) := MemLp.coeFn_toLp _
  filter_upwards [hu] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

private theorem testAsL2_norm_le (f : Test d) {s : Set (Euclidean d)}
    (hs : MeasurableSet s) (hsfin : volume s ≠ ∞) (hfs : Function.support f ⊆ s)
    {M : ℝ} (hfM : ∀ x, ‖f x‖ ≤ M) :
    ‖testAsL2 f‖ ^ 2 ≤ volume.real s * M ^ 2 := by
  rw [testAsL2_norm_sq]
  rw [show volume.real s * M ^ 2 = (∫ _ in s, M ^ 2 ∂volume) by
    rw [setIntegral_const, smul_eq_mul]]
  have hz (x : Euclidean d) (hx : x ∉ s) : ‖f x‖ ^ 2 = 0 := by
    have h : f x = 0 := by
      by_contra hn
      exact hx (hfs hn)
    simp [h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hI : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm f.aestronglyMeasurable).mp
      (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
  exact setIntegral_mono_on hI.integrableOn (integrableOn_const hsfin) hs
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hfM x) 2)

private def testAsL2CLM : Test d →L[ℂ] L2 d := by
  let A : Test d →ₗ[ℂ] L2 d :=
    { toFun := testAsL2
      map_add' := fun f g => MemLp.toLp_add
        (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)
        (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport)
      map_smul' := fun c f => MemLp.toLp_const_smul c
        (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport) }
  apply TestFunction.mkCLM ℂ A A.map_add A.map_smul
  intro s hs
  let B := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM
    (𝕜 := ℂ) (K := s) (n := (⊤ : ℕ∞)) (F := ℂ)
  let L : 𝓓^{⊤}_{s}(Euclidean d, ℂ) →ₗ[ℂ] L2 d :=
    A.comp (TestFunction.ofSupportedInCLM ℂ hs).toLinearMap
  change Continuous L
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero]
  have hb : 0 ≤ volume.real (s : Set (Euclidean d)) := ENNReal.toReal_nonneg
  refine squeeze_zero_norm (a := fun f =>
    Real.sqrt (volume.real (s : Set (Euclidean d))) * ‖B f‖) (fun f => ?_) ?_
  · have hf := testAsL2_norm_le (TestFunction.ofSupportedIn hs f)
      s.isCompact.measurableSet s.isCompact.measure_ne_top
      (subset_tsupport _ |>.trans f.tsupport_subset) (fun x => (B f).norm_coe_le_norm x)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hb]
    exact hf
  · simpa [ContinuousAt] using (B.continuous.continuousAt (x := 0)).norm.const_mul
      (Real.sqrt (volume.real (s : Set (Euclidean d))))

@[simp] private theorem testAsL2CLM_apply (f : Test d) :
    testAsL2CLM f = testAsL2 f := rfl

private def operatorTestForm (T : L2 d →L[ℂ] L2 d) : TestForm d where
  toFun f g := ⟪testAsL2CLM g, T (testAsL2CLM f)⟫_ℂ
  add_left f₁ f₂ g := by rw [map_add, map_add, inner_add_right]
  smul_left c f g := by rw [map_smul, map_smul, inner_smul_right]
  add_right f g₁ g₂ := by rw [map_add, inner_add_left]
  smul_right c f g := by rw [map_smul, inner_smul_left]; rfl
  continuous_left g := continuous_const.inner (T.continuous.comp testAsL2CLM.continuous)
  continuous_right f := testAsL2CLM.continuous.inner continuous_const

private theorem ball_real_volume (hd : 0 < d) (x : Euclidean d) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = r ^ d * volume.real (Metric.ball (0 : Euclidean d) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.real, Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace]
  simp [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

private theorem operatorTestForm_weak (hd : 0 < d) (T : L2 d →L[ℂ] L2 d) :
    WeakBoundedness (operatorTestForm T) := by
  let V := volume.real (Metric.ball (0 : Euclidean d) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨1, le_rfl, ⟨‖T‖ * V, by positivity⟩, ?_⟩
  intro x r hr f g hf hg
  have test_bound (u : Test d) (hu : NormalizedTest 1 x r u) :
      ‖testAsL2CLM u‖ ≤ Real.sqrt (r ^ d * V) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    have hu₀ (y : Euclidean d) : ‖u y‖ ≤ 1 := by
      simpa only [FourierAN06.Testing.coordinateDerivative_zero, Finset.sum_const_zero,
        Pi.zero_apply, Nat.cast_zero, neg_zero, zpow_zero] using
        hu.2 (0 : Fin d → ℕ) (by simp) y
    have h := testAsL2_norm_le u Metric.isOpen_ball.measurableSet
      (measure_ne_top_of_subset Metric.ball_subset_closedBall (isCompact_closedBall x r).measure_ne_top)
      ((subset_tsupport _).trans hu.1) hu₀
    simpa [ball_real_volume hd x hr, V] using h
  let m := Real.sqrt (r ^ d * V)
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  change ‖⟪testAsL2CLM g, T (testAsL2CLM f)⟫_ℂ‖ ≤ ‖T‖ * V * r ^ d
  calc
    _ ≤ ‖testAsL2CLM g‖ * ‖T (testAsL2CLM f)‖ := norm_inner_le_norm _ _
    _ ≤ m * (‖T‖ * m) := mul_le_mul (test_bound g hg)
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (test_bound f hf) (norm_nonneg _)))
      (norm_nonneg _) hm
    _ = _ := by
      have he : m ^ 2 = r ^ d * V := Real.sq_sqrt (by positivity)
      calc
        m * (‖T‖ * m) = ‖T‖ * m ^ 2 := by ring
        _ = _ := by rw [he]; ring

private instance : SigmaFinite scaleMeasure := by unfold scaleMeasure; infer_instance

private theorem scale_measurable (H : FourierAN06.Testing.Reproducing.Kernel d) :
    Measurable (fun p : ℝ × Euclidean d => scale H p.1 p.2) := by
  unfold scale
  have hH := H.continuous.measurable
  fun_prop

private theorem Q_measurable (K : Kernels d) (b : Symbol d) :
    Measurable (fun p : ℝ × Euclidean d => Q K p.1 b.val p.2) := by
  change Measurable (fun p : ℝ × Euclidean d => convolution (scale K.ψ p.1) b.val p.2)
  have hm : Measurable (fun p : Euclidean d × ℝ => convolution (scale K.ψ p.2) b.val p.1) :=
    scaleConvolution_measurable K.ψ b.property.aestronglyMeasurable
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
    hm.comp (measurable_swap : Measurable (Prod.swap : ℝ × Euclidean d → Euclidean d × ℝ))

private theorem paraproductScaleKernel_measurable (K : Kernels d) (b : Symbol d) :
    Measurable (fun p : ℝ × (Euclidean d × Euclidean d) =>
      paraproductScaleKernel K b p.1 p.2.1 p.2.2) := by
  let F : (ℝ × (Euclidean d × Euclidean d)) × Euclidean d → ℂ :=
    fun p => scale K.ψ p.1.1 (p.1.2.1 - p.2) *
      Q K p.1.1 b.val p.2 * scale K.φ p.1.1 (p.2 - p.1.2.2)
  have hF : Measurable F := by
    have hmψ := scale_measurable K.ψ
    have hmφ := scale_measurable K.φ
    have hq := Q_measurable K b
    exact ((hmψ.comp (by fun_prop :
      Measurable (fun p : (ℝ × (Euclidean d × Euclidean d)) × Euclidean d =>
        (p.1.1, p.1.2.1 - p.2)))).mul
      (hq.comp (by fun_prop :
        Measurable (fun p : (ℝ × (Euclidean d × Euclidean d)) × Euclidean d =>
          (p.1.1, p.2))))).mul
      (hmφ.comp (by fun_prop :
        Measurable (fun p : (ℝ × (Euclidean d × Euclidean d)) × Euclidean d =>
          (p.1.1, p.2 - p.1.2.2))))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

private theorem paraproductKernel_measurable (K : Kernels d) (b : Symbol d) :
    KernelMeasurable (paraproductKernelValue K b) := by
  have h := (paraproductScaleKernel_measurable K b).stronglyMeasurable
  exact h.integral_prod_left'.measurable.comp measurable_subtype_coe

private theorem scaleKernel_zero (K : Kernels d) (b : Symbol d) {t : ℝ} (ht : 0 < t)
    {x y : Euclidean d} (hxy : 2 * t < ‖x - y‖) :
    paraproductScaleKernel K b t x y = 0 := by
  unfold paraproductScaleKernel
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun z => ?_
  change _ * _ * _ = (0 : ℂ)
  by_cases h : t < ‖x - z‖
  · rw [scale_eq_zero K.reproducing.normalized.support ht h, zero_mul, zero_mul]
  · have hz : t < ‖z - y‖ := by
      have hh := norm_add_le (x - z) (z - y)
      rw [sub_add_sub_cancel] at hh
      linarith [le_of_not_gt h]
    rw [scale_eq_zero K.averaging.2.1 ht hz, mul_zero]

private def scaleTail (a : ℝ) (n : ℕ) (q : ℝ) : ℝ → ℝ :=
  (Ici a).indicator (fun t => q * (t ^ n)⁻¹)

private theorem scaleTail_integrable {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) (q : ℝ) :
    Integrable (scaleTail a n q) scaleMeasure := by
  rw [scaleTail, integrable_indicator_iff measurableSet_Ici]
  unfold IntegrableOn scaleMeasure
  rw [restrict_withDensity measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (show Ici a ⊆ Ioi 0 from fun _ ht => ha.trans_le ht),
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  have hr : -(n : ℝ) - 1 < -1 := by have hh : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
  have h : IntegrableOn (fun t : ℝ => q * t ^ (-(n : ℝ) - 1)) (Ici a) :=
    (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp
      ((integrableOn_Ioi_rpow_of_lt hr ha).const_mul q)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ici
  have hp : 0 < t := ha.trans_le ht
  dsimp only
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), smul_eq_mul, Real.rpow_sub hp,
    Real.rpow_neg hp.le, Real.rpow_natCast, Real.rpow_one]
  ring

private theorem scaleTail_integral_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    {q : ℝ} (hq : 0 ≤ q) :
    (∫ t, scaleTail a n q t ∂scaleMeasure) ≤ q * (a ^ n)⁻¹ := by
  rw [scaleTail, integral_indicator measurableSet_Ici, scaleMeasure,
    restrict_withDensity measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (show Ici a ⊆ Ioi 0 from fun _ ht => ha.trans_le ht),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  have hr : -(n : ℝ) - 1 < -1 := by have hh : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
  have he :
      (∫ t in Ici a, (ENNReal.ofReal t⁻¹).toReal • (q * (t ^ n)⁻¹)) =
      ∫ t in Ici a, q * t ^ (-(n : ℝ) - 1) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    have hp : 0 < t := ha.trans_le ht
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), smul_eq_mul, Real.rpow_sub hp,
      Real.rpow_neg hp.le, Real.rpow_natCast, Real.rpow_one]
    ring
  rw [he, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_Ioi_rpow_of_lt hr ha]
  rw [sub_add_cancel, Real.rpow_neg ha.le, Real.rpow_natCast, neg_div_neg_eq]
  exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) (by exact_mod_cast hn)) hq

private theorem scale_integrable_and_bound {F : ℝ → ℂ} (hF : Measurable F)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ t, 0 < t → t < a → F t = 0)
    (hb : ∀ t, 0 < t → ‖F t‖ ≤ q * (t ^ n)⁻¹) :
    Integrable F scaleMeasure ∧ ‖∫ t, F t ∂scaleMeasure‖ ≤ q * (a ^ n)⁻¹ := by
  have hle : ∀ᵐ t ∂scaleMeasure, ‖F t‖ ≤ scaleTail a n q t := by
    filter_upwards [scale_pos_ae] with t ht
    by_cases h : t ∈ Ici a
    · simpa [scaleTail, h] using hb t ht
    · have hz := hs t ht (lt_of_not_ge h)
      simp [scaleTail, h, hz]
  have hI := scaleTail_integrable ha hn q
  have h := hI.mono' hF.aestronglyMeasurable hle
  exact ⟨h, (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae h.norm hI hle).trans (scaleTail_integral_le ha hn hq))⟩

private abbrev Bump (d : ℕ) := FourierAN06.Testing.Reproducing.Kernel d

private def bumpSup (H : Bump d) : ℝ := SchwartzMap.seminorm ℝ 0 0 H
private def bumpLip (H : Bump d) : ℝ := SchwartzMap.seminorm ℝ 0 1 H
private def bumpL1 (H : Bump d) : ℝ := ∫ x, ‖H x‖ ∂volume

private theorem bumpSup_nonneg (H : Bump d) : 0 ≤ bumpSup H := apply_nonneg _ _
private theorem bumpLip_nonneg (H : Bump d) : 0 ≤ bumpLip H := apply_nonneg _ _
private theorem bumpL1_nonneg (H : Bump d) : 0 ≤ bumpL1 H :=
  integral_nonneg (fun _ => norm_nonneg _)

private theorem scale_norm_le (H : Bump d) {t : ℝ} (ht : 0 < t) (x : Euclidean d) :
    ‖scale H t x‖ ≤ bumpSup H * (t ^ d)⁻¹ := by
  rw [scale, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ H _) (by positivity)

private theorem scale_norm_sub_le (H : Bump d) {t : ℝ} (ht : 0 < t) (x y : Euclidean d) :
    ‖scale H t x - scale H t y‖ ≤ bumpLip H * (t ^ (d + 1))⁻¹ * ‖x - y‖ := by
  let C : ℝ≥0 := ⟨bumpLip H, bumpLip_nonneg H⟩
  have h : LipschitzWith C H := by
    apply lipschitzWith_of_nnnorm_fderiv_le H.differentiable
    intro x
    change ‖fderiv ℝ H x‖ ≤ bumpLip H
    rw [← norm_iteratedFDeriv_one]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ H 1 x
  have hh := h.dist_le_mul (t⁻¹ • x) (t⁻¹ • y)
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hh
  change _ ≤ bumpLip H * _ at hh
  rw [scale, scale, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (t ^ d)⁻¹ * (bumpLip H * (t⁻¹ * ‖x - y‖)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by rw [pow_succ, mul_inv]; ring

private theorem scale_continuous (H : Bump d) (t : ℝ) :
    Continuous (scale H t) := by
  unfold scale
  exact (H.continuous.comp ((continuous_const : Continuous (fun _ : Euclidean d => t⁻¹)).smul continuous_id)).const_smul ((t ^ d)⁻¹ : ℝ)

private theorem scale_integrable (H : Bump d) {t : ℝ} (ht : 0 < t) :
    Integrable (scale H t) volume := by
  exact ((t ^ d)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ (Euclidean d) t⁻¹ (inv_ne_zero ht.ne')).toContinuousLinearEquiv
      H : Bump d).integrable

private theorem integral_norm_scale_eq (H : Bump d) {t : ℝ} (ht : 0 < t) :
    (∫ z, ‖scale H t z‖ ∂volume) = bumpL1 H := by
  change _ = ∫ x, ‖H x‖ ∂volume
  simp only [scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]
  change (∫ x : Euclidean d, (t ^ d)⁻¹ • ‖H (t⁻¹ • x)‖) = _
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume (fun x : Euclidean d => ‖H x‖) ht.le,
    finrank_euclideanSpace, Fintype.card_fin, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

private theorem triple_integrable_bound {F G H : Euclidean d → ℂ}
    (hF : Measurable F) (hG : Measurable G) (hH : Integrable H volume)
    {A M : ℝ} (hA : 0 ≤ A) (_hM : 0 ≤ M)
    (hFA : ∀ z, ‖F z‖ ≤ A) (hGM : ∀ z, ‖G z‖ ≤ M) :
    Integrable (fun z => F z * G z * H z) volume ∧
      (∫ z, ‖F z * G z * H z‖ ∂volume) ≤ A * M * ∫ z, ‖H z‖ ∂volume := by
  have h : ∀ z, ‖F z * G z * H z‖ ≤ A * M * ‖H z‖ := by
    intro z
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hFA z) (hGM z) (norm_nonneg _) hA)
      (norm_nonneg _)
  have hi := hH.norm.const_mul (A * M)
  have hj := hi.mono' ((hF.mul hG).aestronglyMeasurable.mul hH.aestronglyMeasurable)
    (Eventually.of_forall h)
  refine ⟨hj, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hj.norm hi (Eventually.of_forall h)

private theorem scale_right_integrable (H : Bump d) {t : ℝ} (ht : 0 < t) (y : Euclidean d) :
    Integrable (fun z => scale H t (z - y)) volume :=
  (measurePreserving_sub_right volume y).integrable_comp_of_integrable (scale_integrable H ht)

private theorem scale_left_integrable (H : Bump d) {t : ℝ} (ht : 0 < t) (x : Euclidean d) :
    Integrable (fun z => scale H t (x - z)) volume :=
  ((volume : Measure (Euclidean d)).measurePreserving_sub_left x).integrable_comp_of_integrable (scale_integrable H ht)

private def scaleSpatialIntegrand (K : Kernels d) (b : Symbol d) (t : ℝ)
    (x y z : Euclidean d) : ℂ :=
  scale K.ψ t (x - z) * Q K t b.val z * scale K.φ t (z - y)

private theorem scaleSpatialIntegrand_integrable_bound (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) (hQ : ∀ z, ‖Q K t b.val z‖ ≤ M)
    (x y : Euclidean d) :
    Integrable (scaleSpatialIntegrand K b t x y) volume ∧
      (∫ z, ‖scaleSpatialIntegrand K b t x y z‖ ∂volume) ≤
        (bumpSup K.ψ * bumpL1 K.φ) * M * (t ^ d)⁻¹ := by
  have hA : 0 ≤ bumpSup K.ψ * (t ^ d)⁻¹ :=
    mul_nonneg (bumpSup_nonneg _) (by positivity)
  obtain ⟨hI, hB⟩ := triple_integrable_bound
    ((scale_continuous K.ψ t).measurable.comp (measurable_const.sub measurable_id))
    ((Q_measurable K b).comp (measurable_const.prodMk measurable_id))
    (scale_right_integrable K.φ ht y) hA hM (fun z => scale_norm_le K.ψ ht (x - z)) hQ
  refine ⟨hI, hB.trans_eq ?_⟩
  rw [integral_sub_right_eq_self (f := fun z => ‖scale K.φ t z‖) (μ := volume),
    integral_norm_scale_eq _ ht]
  ring

private theorem scaleKernel_size (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) (hQ : ∀ z, ‖Q K t b.val z‖ ≤ M)
    (x y : Euclidean d) :
    ‖paraproductScaleKernel K b t x y‖ ≤
      (bumpSup K.ψ * bumpL1 K.φ) * M * (t ^ d)⁻¹ :=
  (norm_integral_le_integral_norm _).trans
    (scaleSpatialIntegrand_integrable_bound K b hM ht hQ x y).2

private theorem scaleKernel_first (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) (hQ : ∀ z, ‖Q K t b.val z‖ ≤ M)
    (x y x' : Euclidean d) :
    ‖paraproductScaleKernel K b t x y - paraproductScaleKernel K b t x' y‖ ≤
      (bumpLip K.ψ * bumpL1 K.φ) * M * ‖x - x'‖ * (t ^ (d + 1))⁻¹ := by
  have hA : 0 ≤ bumpLip K.ψ * (t ^ (d + 1))⁻¹ * ‖x - x'‖ :=
    mul_nonneg (mul_nonneg (bumpLip_nonneg _) (by positivity)) (norm_nonneg _)
  have hf (u : Euclidean d) : Measurable (fun z => scale K.ψ t (u - z)) :=
    (scale_continuous K.ψ t).measurable.comp (measurable_const.sub measurable_id)
  have hL (z : Euclidean d) : ‖scale K.ψ t (x - z) - scale K.ψ t (x' - z)‖ ≤
      bumpLip K.ψ * (t ^ (d + 1))⁻¹ * ‖x - x'‖ := by
    simpa only [sub_sub_sub_cancel_right] using scale_norm_sub_le K.ψ ht (x - z) (x' - z)
  obtain ⟨_, hB⟩ := triple_integrable_bound ((hf x).sub (hf x'))
    ((Q_measurable K b).comp (measurable_const.prodMk measurable_id))
    (scale_right_integrable K.φ ht y) hA hM hL hQ
  change ‖(∫ z, scaleSpatialIntegrand K b t x y z ∂volume) -
    (∫ z, scaleSpatialIntegrand K b t x' y z ∂volume)‖ ≤ _
  rw [← integral_sub (scaleSpatialIntegrand_integrable_bound K b hM ht hQ x y).1
    (scaleSpatialIntegrand_integrable_bound K b hM ht hQ x' y).1]
  simp only [scaleSpatialIntegrand, ← sub_mul]
  refine (norm_integral_le_integral_norm _).trans (hB.trans_eq ?_)
  rw [integral_sub_right_eq_self (f := fun z => ‖scale K.φ t z‖) (μ := volume),
    integral_norm_scale_eq _ ht]
  ring

private theorem scaleKernel_second (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) (hQ : ∀ z, ‖Q K t b.val z‖ ≤ M)
    (x y y' : Euclidean d) :
    ‖paraproductScaleKernel K b t x y - paraproductScaleKernel K b t x y'‖ ≤
      (bumpLip K.φ * bumpL1 K.ψ) * M * ‖y - y'‖ * (t ^ (d + 1))⁻¹ := by
  have hA : 0 ≤ bumpLip K.φ * (t ^ (d + 1))⁻¹ * ‖y - y'‖ :=
    mul_nonneg (mul_nonneg (bumpLip_nonneg _) (by positivity)) (norm_nonneg _)
  have hf (u : Euclidean d) : Measurable (fun z => scale K.φ t (z - u)) :=
    (scale_continuous K.φ t).measurable.comp (measurable_id.sub measurable_const)
  have hL (z : Euclidean d) : ‖scale K.φ t (z - y) - scale K.φ t (z - y')‖ ≤
      bumpLip K.φ * (t ^ (d + 1))⁻¹ * ‖y - y'‖ := by
    simpa only [sub_sub_sub_cancel_left, norm_sub_rev] using
      scale_norm_sub_le K.φ ht (z - y) (z - y')
  obtain ⟨_, hB⟩ := triple_integrable_bound ((hf y).sub (hf y'))
    ((Q_measurable K b).comp (measurable_const.prodMk measurable_id))
    (scale_left_integrable K.ψ ht x) hA hM hL hQ
  change ‖(∫ z, scaleSpatialIntegrand K b t x y z ∂volume) -
    (∫ z, scaleSpatialIntegrand K b t x y' z ∂volume)‖ ≤ _
  rw [← integral_sub (scaleSpatialIntegrand_integrable_bound K b hM ht hQ x y).1
    (scaleSpatialIntegrand_integrable_bound K b hM ht hQ x y').1]
  simp only [scaleSpatialIntegrand, ← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he (z : Euclidean d) :
      scale K.ψ t (x - z) * Q K t b.val z * (scale K.φ t (z - y) - scale K.φ t (z - y')) =
      (scale K.φ t (z - y) - scale K.φ t (z - y')) * Q K t b.val z * scale K.ψ t (x - z) := by ring
  simp_rw [he]
  refine hB.trans_eq ?_
  rw [integral_sub_left_eq_self (f := fun z => ‖scale K.ψ t z‖) (μ := volume),
    integral_norm_scale_eq _ ht]
  ring

private theorem scaleKernel_measurable_in_scale (K : Kernels d) (b : Symbol d)
    (x y : Euclidean d) : Measurable (fun t => paraproductScaleKernel K b t x y) := by
  have h : Measurable (fun t : ℝ => (t, (x, y))) := measurable_id.prodMk measurable_const
  have h' := (paraproductScaleKernel_measurable K b).comp h
  simpa only [Function.comp_def] using h'

private theorem scaleKernel_integrable_in_scale (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ t, 0 < t → ∀ z, ‖Q K t b.val z‖ ≤ M)
    {x y : Euclidean d} (hxy : x ≠ y) :
    Integrable (fun t => paraproductScaleKernel K b t x y) scaleMeasure ∧
      ‖paraproductKernelValue K b x y‖ ≤
        (bumpSup K.ψ * bumpL1 K.φ) * M * ((‖x - y‖ / 2) ^ d)⁻¹ := by
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  apply scale_integrable_and_bound (scaleKernel_measurable_in_scale K b x y)
    (a := ‖x - y‖ / 2) (by positivity) K.dimension_pos
    (mul_nonneg (mul_nonneg (bumpSup_nonneg _) (bumpL1_nonneg _)) hM)
  · intro t ht h
    exact scaleKernel_zero K b ht (by linarith)
  · exact fun t ht => scaleKernel_size K b hM ht (hQ t ht) x y

/-- If both pairs stay a fixed distance from the diagonal, the same scale
tail dominates their difference. -/
private theorem kernel_diff_bound (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ t, 0 < t → ∀ z, ‖Q K t b.val z‖ ≤ M)
    {x y x' y' : Euclidean d} {a q : ℝ} (ha : 0 < a) (hq : 0 ≤ q)
    (hxy : 2 * a ≤ ‖x - y‖) (hxy' : 2 * a ≤ ‖x' - y'‖)
    (hb : ∀ t, 0 < t →
      ‖paraproductScaleKernel K b t x y - paraproductScaleKernel K b t x' y'‖ ≤
        q * (t ^ (d + 1))⁻¹) :
    ‖paraproductKernelValue K b x y - paraproductKernelValue K b x' y'‖ ≤
      q * (a ^ (d + 1))⁻¹ := by
  have hn : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
  have hn' : x' ≠ y' := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
  unfold paraproductKernelValue
  rw [← integral_sub (scaleKernel_integrable_in_scale K b hM hQ hn).1
    (scaleKernel_integrable_in_scale K b hM hQ hn').1]
  refine (scale_integrable_and_bound
    ((scaleKernel_measurable_in_scale K b x y).sub (scaleKernel_measurable_in_scale K b x' y'))
    ha (Nat.succ_pos d) hq ?_ hb).2
  intro t ht hl
  change paraproductScaleKernel K b t x y - paraproductScaleKernel K b t x' y' = 0
  rw [scaleKernel_zero K b ht (show 2 * t < ‖x - y‖ by linarith),
    scaleKernel_zero K b ht (show 2 * t < ‖x' - y'‖ by linarith), sub_self]

private def kernelEstimateConstant (K : Kernels d) : ℝ :=
  2 ^ d * (bumpSup K.ψ * bumpL1 K.φ) +
    4 ^ (d + 1) * (bumpLip K.ψ * bumpL1 K.φ) +
    4 ^ (d + 1) * (bumpLip K.φ * bumpL1 K.ψ)

private theorem kernelEstimateConstant_nonneg (K : Kernels d) :
    0 ≤ kernelEstimateConstant K := by
  have := bumpSup_nonneg K.ψ
  have := bumpL1_nonneg K.ψ
  have := bumpL1_nonneg K.φ
  have := bumpLip_nonneg K.ψ
  have := bumpLip_nonneg K.φ
  unfold kernelEstimateConstant
  positivity

private def kernelBound (K : Kernels d) {M : ℝ} (hM : 0 ≤ M) : ℝ≥0 :=
  ⟨kernelEstimateConstant K * M, mul_nonneg (kernelEstimateConstant_nonneg K) hM⟩

private theorem paraproductKernel_size (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ t, 0 < t → ∀ z, ‖Q K t b.val z‖ ≤ M) :
    KernelSize (paraproductKernelValue K b) (kernelBound K hM) := by
  intro x y hn
  have h := (scaleKernel_integrable_in_scale K b hM hQ hn).2
  refine h.trans ?_
  rw [div_pow, inv_div]
  have hC₁ : 0 ≤ 4 ^ (d + 1) * (bumpLip K.ψ * bumpL1 K.φ) :=
    mul_nonneg (by positivity) (mul_nonneg (bumpLip_nonneg _) (bumpL1_nonneg _))
  have hC₂ : 0 ≤ 4 ^ (d + 1) * (bumpLip K.φ * bumpL1 K.ψ) :=
    mul_nonneg (by positivity) (mul_nonneg (bumpLip_nonneg _) (bumpL1_nonneg _))
  change _ ≤ (kernelEstimateConstant K * M) / _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = 2 ^ d * (bumpSup K.ψ * bumpL1 K.φ) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold kernelEstimateConstant; linarith) hM

private theorem paraproductKernel_first (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ t, 0 < t → ∀ z, ‖Q K t b.val z‖ ≤ M) :
    KernelFirstRegularity (paraproductKernelValue K b) 1 (kernelBound K hM) := by
  intro x y x' hn hr
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have ht := norm_add_le (x - x') (x' - y)
  rw [sub_add_sub_cancel] at ht
  have h := kernel_diff_bound K b hM hQ (a := ‖x - y‖ / 4) (by positivity)
    (q := (bumpLip K.ψ * bumpL1 K.φ) * M * ‖x - x'‖)
    (mul_nonneg (mul_nonneg (mul_nonneg (bumpLip_nonneg _) (bumpL1_nonneg _)) hM)
      (norm_nonneg _)) (x := x) (y := y) (x' := x') (y' := y) (by linarith) (by linarith)
    (fun t ht => scaleKernel_first K b hM ht (hQ t ht) x y x')
  refine h.trans ?_
  rw [div_pow, inv_div, Real.rpow_one, ← Nat.cast_succ, Real.rpow_natCast]
  have hC₀ : 0 ≤ 2 ^ d * (bumpSup K.ψ * bumpL1 K.φ) :=
    mul_nonneg (by positivity) (mul_nonneg (bumpSup_nonneg _) (bumpL1_nonneg _))
  have hC₂ : 0 ≤ 4 ^ (d + 1) * (bumpLip K.φ * bumpL1 K.ψ) :=
    mul_nonneg (by positivity) (mul_nonneg (bumpLip_nonneg _) (bumpL1_nonneg _))
  change _ ≤ (kernelEstimateConstant K * M) * ‖x - x'‖ / _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = 4 ^ (d + 1) * (bumpLip K.ψ * bumpL1 K.φ) * M * ‖x - x'‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold kernelEstimateConstant; linarith) hM)
      (norm_nonneg _)

private theorem paraproductKernel_second (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ t, 0 < t → ∀ z, ‖Q K t b.val z‖ ≤ M) :
    KernelSecondRegularity (paraproductKernelValue K b) 1 (kernelBound K hM) := by
  intro x y y' hn hr
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have ht := norm_add_le (x - y') (y' - y)
  rw [sub_add_sub_cancel, norm_sub_rev y' y] at ht
  have h := kernel_diff_bound K b hM hQ (a := ‖x - y‖ / 4) (by positivity)
    (q := (bumpLip K.φ * bumpL1 K.ψ) * M * ‖y - y'‖)
    (mul_nonneg (mul_nonneg (mul_nonneg (bumpLip_nonneg _) (bumpL1_nonneg _)) hM)
      (norm_nonneg _)) (x := x) (y := y) (x' := x) (y' := y') (by linarith) (by linarith)
    (fun t ht => scaleKernel_second K b hM ht (hQ t ht) x y y')
  refine h.trans ?_
  rw [div_pow, inv_div, Real.rpow_one, ← Nat.cast_succ, Real.rpow_natCast]
  have hC₀ : 0 ≤ 2 ^ d * (bumpSup K.ψ * bumpL1 K.φ) :=
    mul_nonneg (by positivity) (mul_nonneg (bumpSup_nonneg _) (bumpL1_nonneg _))
  have hC₁ : 0 ≤ 4 ^ (d + 1) * (bumpLip K.ψ * bumpL1 K.φ) :=
    mul_nonneg (by positivity) (mul_nonneg (bumpLip_nonneg _) (bumpL1_nonneg _))
  change _ ≤ (kernelEstimateConstant K * M) * ‖y - y'‖ / _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = 4 ^ (d + 1) * (bumpLip K.φ * bumpL1 K.ψ) * M * ‖y - y'‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold kernelEstimateConstant; linarith) hM)
      (norm_nonneg _)


/-- The test factors retained in all the Fubini integrands. -/
private def testPairNorm (f g : Test d) (p : Euclidean d × Euclidean d) : ℝ :=
  ‖g p.1‖ * ‖f p.2‖

private theorem testPairNorm_nonneg (f g : Test d) (p : Euclidean d × Euclidean d) :
    0 ≤ testPairNorm f g p :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem testPairNorm_integrable (f g : Test d) :
    Integrable (testPairNorm f g) ((volume : Measure (Euclidean d)).prod volume) :=
  (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).norm.mul_prod
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm

private def kernelTestIntegrand (K : Kernels d) (b : Symbol d) (f g : Test d)
    (t : ℝ) (p : Euclidean d × Euclidean d) : ℂ :=
  paraproductScaleKernel K b t p.1 p.2 * f p.2 * star (g p.1)

private theorem kernelTestIntegrand_measurable (K : Kernels d) (b : Symbol d) (f g : Test d) :
    Measurable (fun p : ℝ × (Euclidean d × Euclidean d) =>
      kernelTestIntegrand K b f g p.1 p.2) := by
  have hf := f.continuous.measurable
  have hg : Measurable (fun x : Euclidean d => star (g x)) :=
    (continuous_star.comp g.continuous).measurable
  exact ((paraproductScaleKernel_measurable K b).mul (hf.comp measurable_snd.snd)).mul
    (hg.comp measurable_snd.fst)

private theorem test_support_distance (f g : Test d) (hfg : SeparatedSupports f g) :
    ∃ a : ℝ, 0 < a ∧ ∀ (x y : Euclidean d), g x ≠ 0 → f y ≠ 0 → 2 * a < ‖x - y‖ := by
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist
    g.hasCompactSupport isClosed_closure hfg.symm
  refine ⟨(r : ℝ) / 2, by exact half_pos (NNReal.coe_pos.mpr hr), ?_⟩
  intro x y hx hy
  have h := hdist x (subset_tsupport _ hx) y (subset_tsupport _ hy)
  rw [edist_dist, dist_eq_norm] at h
  have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg _)] at this
  linarith

/-- Separation gives a positive lower bound on active scales, so the absolute
kernel pairing is dominated by a product of integrable factors. -/
private theorem kernelTestIntegrand_integrable (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ t, 0 < t → ∀ z, ‖Q K t b.val z‖ ≤ M)
    (f g : Test d) (hfg : SeparatedSupports f g) :
    Integrable (fun p : ℝ × (Euclidean d × Euclidean d) =>
      kernelTestIntegrand K b f g p.1 p.2)
      (scaleMeasure.prod ((volume : Measure (Euclidean d)).prod volume)) := by
  obtain ⟨a, ha, hdist⟩ := test_support_distance f g hfg
  let c := (bumpSup K.ψ * bumpL1 K.φ) * M
  have hi := (scaleTail_integrable ha K.dimension_pos c).mul_prod (testPairNorm_integrable f g)
  refine hi.mono' (kernelTestIntegrand_measurable K b f g).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae scale_pos_ae] with p hp
  have ht : 0 < p.1 := hp
  by_cases hta : p.1 ∈ Ici a
  · simp only [kernelTestIntegrand, norm_mul, norm_star, testPairNorm, scaleTail, indicator_of_mem hta]
    rw [mul_comm ‖g p.2.1‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (scaleKernel_size K b hM ht (hQ _ ht) _ _) (norm_nonneg _))
      (norm_nonneg _)
  · have hh : kernelTestIntegrand K b f g p.1 p.2 = 0 := by
      by_cases hx : g p.2.1 = 0
      · simp [kernelTestIntegrand, hx]
      by_cases hy : f p.2.2 = 0
      · simp [kernelTestIntegrand, hy]
      have hd := hdist _ _ hx hy
      have lt : p.1 < a := lt_of_not_ge hta
      rw [kernelTestIntegrand, scaleKernel_zero K b ht (by linarith : 2 * p.1 < ‖p.2.1 - p.2.2‖),
        zero_mul, zero_mul]
    simp [hh, scaleTail, hta]

private theorem scaleSpatialIntegrand_measurable (K : Kernels d) (b : Symbol d) (t : ℝ) :
    Measurable (fun p : (Euclidean d × Euclidean d) × Euclidean d =>
      scaleSpatialIntegrand K b t p.1.1 p.1.2 p.2) := by
  unfold scaleSpatialIntegrand
  exact (((scale_continuous K.ψ t).measurable.comp
    (measurable_fst.fst.sub measurable_snd)).mul
    ((Q_measurable K b).comp (measurable_const.prodMk measurable_snd))).mul
    ((scale_continuous K.φ t).measurable.comp (measurable_snd.sub measurable_fst.snd))

private def spatialTestIntegrand (K : Kernels d) (b : Symbol d) (f g : Test d) (t : ℝ)
    (p : Euclidean d × Euclidean d) (z : Euclidean d) : ℂ :=
  scaleSpatialIntegrand K b t p.1 p.2 z * f p.2 * star (g p.1)

set_option maxHeartbeats 500000 in
private theorem spatialTestIntegrand_integrable (K : Kernels d) (b : Symbol d) (f g : Test d)
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) (hQ : ∀ z, ‖Q K t b.val z‖ ≤ M) :
    Integrable (fun p : (Euclidean d × Euclidean d) × Euclidean d =>
      spatialTestIntegrand K b f g t p.1 p.2)
      (((volume : Measure (Euclidean d)).prod volume).prod volume) := by
  have hg : Measurable (fun x : Euclidean d => star (g x)) :=
    (continuous_star.comp g.continuous).measurable
  have hm : Measurable (fun p : (Euclidean d × Euclidean d) × Euclidean d =>
      spatialTestIntegrand K b f g t p.1 p.2) :=
    ((scaleSpatialIntegrand_measurable K b t).mul
      (f.continuous.measurable.comp measurable_fst.snd)).mul
      (hg.comp measurable_fst.fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · refine Eventually.of_forall fun p => ?_
    have h₁ := (scaleSpatialIntegrand_integrable_bound K b hM ht hQ p.1 p.2).1
    simpa only [spatialTestIntegrand] using (h₁.mul_const (f p.2)).mul_const (star (g p.1))
  · let c := (bumpSup K.ψ * bumpL1 K.φ) * M * (t ^ d)⁻¹
    refine ((testPairNorm_integrable f g).const_mul c).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [spatialTestIntegrand, norm_mul, norm_star, integral_mul_const, testPairNorm]
    rw [mul_comm ‖g p.1‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (scaleSpatialIntegrand_integrable_bound K b hM ht hQ p.1 p.2).2 (norm_nonneg _))
      (norm_nonneg _)

private theorem star_Q_test (K : Kernels d) (g : Test d) (t : ℝ) (z : Euclidean d) :
    star (Q K t g z) = ∫ x, scale K.ψ t (x - z) * star (g x) ∂volume := by
  change star (convolution (scale K.ψ t) g z) = _
  rw [convolution_reflected]
  change conj (∫ x, scale K.ψ t (z - x) * g x ∂volume) = _
  rw [← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change conj (scale K.ψ t (z - x) * g x) = scale K.ψ t (x - z) * star (g x)
  rw [map_mul]
  congr 1
  change conj (((t ^ d)⁻¹ : ℝ) • K.ψ (t⁻¹ • (z - x))) = scale K.ψ t (x - z)
  have hReal (w : Euclidean d) : conj (K.ψ w) = K.ψ w :=
    Complex.conj_eq_iff_im.mpr (K.reproducing.normalized.real w)
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, hReal]
  change _ = (((t ^ d)⁻¹ : ℝ) : ℂ) * K.ψ (t⁻¹ • (x - z))
  congr 1
  rw [show z - x = -(x - z) by abel, smul_neg, K.reproducing.normalized.even]

private theorem kernelTestIntegrand_integral_at_scale (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 0 < t) (hQ : ∀ z, ‖Q K t b.val z‖ ≤ M)
    (f g : Test d) :
    (∫ p, kernelTestIntegrand K b f g t p
      ∂((volume : Measure (Euclidean d)).prod volume)) =
    ∫ z, pairingIntegrand K b f g z t ∂volume := by
  let ν : Measure (Euclidean d × Euclidean d) := volume.prod volume
  have hfub := spatialTestIntegrand_integrable K b f g hM ht hQ
  calc
    _ = ∫ p, ∫ z, spatialTestIntegrand K b f g t p z ∂volume ∂ν := by
      apply integral_congr_ae
      refine Eventually.of_forall fun p => ?_
      simp only [spatialTestIntegrand, kernelTestIntegrand, integral_mul_const]
      rfl
    _ = ∫ z, ∫ p, spatialTestIntegrand K b f g t p z ∂ν ∂volume :=
      integral_integral_swap hfub
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      change (∫ p, spatialTestIntegrand K b f g t p z ∂ν) =
        Q K t b.val z * P K t f z * star (Q K t g z)
      rw [star_Q_test, show P K t f z =
          ∫ y, scale K.φ t (z - y) * f y ∂volume from convolution_reflected _ _ _]
      rw [show (fun p => spatialTestIntegrand K b f g t p z) =
        (fun p : Euclidean d × Euclidean d => Q K t b.val z *
          ((scale K.ψ t (p.1 - z) * star (g p.1)) * (scale K.φ t (z - p.2) * f p.2))) by
            funext p; unfold spatialTestIntegrand scaleSpatialIntegrand; ring]
      rw [integral_const_mul, integral_prod_mul (μ := volume) (ν := volume)
        (fun x => scale K.ψ t (x - z) * star (g x))
        (fun y => scale K.φ t (z - y) * f y)]
      ring

private theorem pairing_eq_kernelPairing (K : Kernels d) (b : Symbol d)
    {M : ℝ} (hM : 0 ≤ M) (hQ : ∀ t, 0 < t → ∀ z, ‖Q K t b.val z‖ ≤ M)
    (f g : Test d) (hfg : SeparatedSupports f g) :
    pairing K b f g = kernelPairing (paraproductKernelValue K b) f g := by
  let ν : Measure (Euclidean d × Euclidean d) := volume.prod volume
  have h := kernelTestIntegrand_integrable K b hM hQ f g hfg
  calc
    _ = ∫ t, ∫ p, kernelTestIntegrand K b f g t p ∂ν ∂scaleMeasure := by
      unfold pairing
      apply integral_congr_ae
      filter_upwards [scale_pos_ae] with t ht
      exact (kernelTestIntegrand_integral_at_scale K b hM ht (hQ t ht) f g).symm
    _ = ∫ p, ∫ t, kernelTestIntegrand K b f g t p ∂scaleMeasure ∂ν := integral_integral_swap h
    _ = _ := by
      have he (p : Euclidean d × Euclidean d) :
          (∫ t, kernelTestIntegrand K b f g t p ∂scaleMeasure) =
            paraproductKernelValue K b p.1 p.2 * f p.2 * star (g p.1) := by
        simp [kernelTestIntegrand, paraproductKernelValue, integral_mul_const]
      simp_rw [he]
      rw [integral_prod _ (by simpa only [he] using h.integral_prod_right)]
      rfl


/-- The continuous BMO paraproduct has a standard kernel of exponent one and
obeys weak boundedness. -/
theorem paraproductStandardKernel : ParaproductStandardKernel := by
  intro d K
  obtain ⟨Cq, hCq, hq⟩ := bmoConvolutionBound K
  obtain ⟨Co, hCo, ho⟩ := paraproductOperatorBound K
  let C := max Co (kernelEstimateConstant K * Cq)
  refine ⟨C, hCo.trans_le (le_max_left _ _), ?_⟩
  intro b hb
  obtain ⟨T, hT, hL2, hTest⟩ := ho b hb
  let N := (cubeBMOENormValue b.val).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  let M := Cq * N
  have hM : 0 ≤ M := mul_nonneg hCq.le hN
  have hQ (t : ℝ) (ht : 0 < t) (z : Euclidean d) : ‖Q K t b.val z‖ ≤ M :=
    hq b hb t ht z
  let S : StandardKernelForm d := {
    toTestForm := operatorTestForm T
    dimension_pos := K.dimension_pos
    kernel := paraproductKernelValue K b
    α := 1
    kernelConstant := kernelBound K hM
    alpha_pos := zero_lt_one
    alpha_le_one := le_rfl
    measurable := paraproductKernel_measurable K b
    size := paraproductKernel_size K b hM hQ
    firstRegularity := paraproductKernel_first K b hM hQ
    secondRegularity := paraproductKernel_second K b hM hQ
    representation := by
      intro f g hfg
      change ⟪testAsL2CLM g, T (testAsL2CLM f)⟫_ℂ = _
      rw [testAsL2CLM_apply, testAsL2CLM_apply, hTest]
      exact pairing_eq_kernelPairing K b hM hQ f g hfg
  }
  refine ⟨T, S, hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN),
    hL2, ?_, rfl, ?_, (fun _ _ _ => rfl), operatorTestForm_weak K.dimension_pos T⟩
  · intro f g
    change ⟪testAsL2CLM g, T (testAsL2CLM f)⟫_ℂ = _ ∧ _
    rw [testAsL2CLM_apply, testAsL2CLM_apply]
    exact ⟨rfl, by simpa [S, operatorTestForm] using hTest f g⟩
  · change kernelEstimateConstant K * (Cq * N) ≤ C * N
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN

end FourierAN06.Paraproducts

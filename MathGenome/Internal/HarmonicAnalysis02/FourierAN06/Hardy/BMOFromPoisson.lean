import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.BMOFromPoisson
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonPairing
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! The Carleson estimate controls the boundary oscillation via localized mean-zero tests. -/

noncomputable section

open MeasureTheory hiding convolution
open Set Filter Metric
open scoped ENNReal Topology ContDiff ComplexConjugate
open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Convolution (convolution)
open AN06.Geometry (Cube cubeSet cubeDilate isCompact_cubeSet measurableSet_cubeSet
  volume_cubeSet volume_cubeDilate)

namespace FourierAN06.Hardy

open private heightKernel_differentiable heightKernel_window_bound heightConvolution_continuousOn
  window_aestronglyMeasurable scaleWindow scaleWindow_finite norm_sub_bound div_pow_le compactTest_weighted
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonPairing
open private convolution_fixed lintegral_norm_sq_eq from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonSquareEnergy

private abbrev D := poissonHeightDerivativeKernel
private abbrev height {d : ℕ} (a : Euclidean d → ℂ) (p : ℝ × Euclidean d) : ℂ :=
  convolution (D d p.1) a p.2

private def box {d : ℕ} (Q : Cube d) : Set (ℝ × Euclidean d) :=
  Ioo 0 Q.2.val ×ˢ cubeSet Q

private theorem measurableSet_box {d : ℕ} (Q : Cube d) : MeasurableSet (box Q) :=
  measurableSet_Ioo.prod (measurableSet_cubeSet Q)

private theorem coord_le_norm {d : ℕ} (x : Euclidean d) (i : Fin d) :
    |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)

private theorem cubeSet_subset_of_side_le {d : ℕ} {Q R : Cube d} (hc : Q.1 = R.1)
    (h : Q.2.val ≤ R.2.val) : cubeSet Q ⊆ cubeSet R := by
  intro x hx i
  rw [← hc]
  exact (hx i).trans (by linarith)

private theorem cube_norm_sub_le {d : ℕ} {Q : Cube d} {y : Euclidean d} (hy : y ∈ cubeSet Q) :
    ‖y - Q.1‖ ≤ ((d : ℝ) + 1) * Q.2.val := by
  have hℓ := Q.2.property
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, (Q.2.val / 2)^2 := Finset.sum_le_sum fun i _ => by
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hy i)
    _ = d * (Q.2.val / 2)^2 := by simp
    _ ≤ _ := by
      have h : (d : ℝ) ≤ ((d : ℝ) + 1)^2 := by nlinarith
      calc
        _ ≤ (d : ℝ) * Q.2.val^2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg Q.2.val]) (by positivity)
        _ ≤ ((d : ℝ) + 1)^2 * Q.2.val^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = _ := by ring

private theorem cube_volume_real {d : ℕ} (Q : Cube d) :
    volume.real (cubeSet Q) = Q.2.val ^ d := by
  simp [Measure.real, volume_cubeSet, ENNReal.toReal_pow, ENNReal.toReal_ofReal Q.2.property.le]

private theorem cube_volume_pos {d : ℕ} (Q : Cube d) : 0 < volume (cubeSet Q) := by
  rw [volume_cubeSet]
  rw [← ENNReal.ofReal_pow Q.2.property.le, ENNReal.ofReal_pos]
  exact pow_pos Q.2.property _

private theorem cube_volume_ne_top {d : ℕ} (Q : Cube d) : volume (cubeSet Q) ≠ (∞ : ℝ≥0∞) :=
  (isCompact_cubeSet Q).measure_lt_top.ne

/-- Cancellation improves the decay of the height convolution outside a dilated box. -/
private theorem height_decay {d : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ {t : ℝ}, 0 < t → ∀ z : Euclidean d,
      ‖fderiv ℝ (D d t) z‖ ≤ K * t / (t + ‖z‖) ^ (d + 2))
    {Q : Cube d} {a : Euclidean d → ℂ} (ha : Continuous a)
    (hs : Function.support a ⊆ cubeSet Q) (hm : (∫ y, a y) = 0)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hrQ : 4 * ((d : ℝ) + 1) * Q.2.val ≤ r)
    {x : Euclidean d} (hx : r / 2 ≤ t + ‖x - Q.1‖) :
    ‖convolution (D d t) a x‖ ≤
      (K * 4 ^ (d + 2) * ((d : ℝ) + 1)) * Q.2.val * t *
        (∫ y, ‖a y‖) / r ^ (d + 2) := by
  let B := ((d : ℝ) + 1) * Q.2.val
  have hℓ := Q.2.property
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let A := K * t * 4 ^ (d + 2) / r ^ (d + 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hf := heightKernel_differentiable (d := d) ht
  have hder : ∀ z ∈ closedBall (x - Q.1) B, ‖fderiv ℝ (D d t) z‖ ≤ A := by
    intro z hz
    have hdist : ‖x - Q.1 - z‖ ≤ B := by simpa [dist_eq_norm'] using hz
    have hB' : 4 * B ≤ r := by dsimp [B]; linarith
    have h := norm_sub_bound (x - Q.1) z
    exact (hgrad ht z).trans (div_pow_le (K := 4) (by positivity) (by positivity) hr
      (by linarith))
  have hmv : ∀ y ∈ cubeSet Q, ‖D d t (x-y) - D d t (x-Q.1)‖ ≤ A * B := by
    intro y hy
    have hxy : x - y ∈ closedBall (x - Q.1) B := by
      rw [mem_closedBall, dist_eq_norm, show x - y - (x - Q.1) = -(y - Q.1) by abel,
        norm_neg]
      exact cube_norm_sub_le hy
    refine ((convex_closedBall (x - Q.1) B).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf z) hder (mem_closedBall_self hB) hxy).trans ?_
    exact mul_le_mul_of_nonneg_left hxy hA
  have hc : HasCompactSupport a :=
    (isCompact_cubeSet Q).of_isClosed_subset isClosed_closure
      (closure_minimal hs (isCompact_cubeSet Q).isClosed)
  have hai := ha.integrable_of_hasCompactSupport (μ := volume) hc
  have hi : Integrable (fun y => D d t (x-y) • a y) volume :=
    ((hf.continuous.comp (continuous_const.sub continuous_id)).smul
      ha).integrable_of_hasCompactSupport hc.smul_left
  have hj : Integrable (fun y => D d t (x-Q.1) • a y) volume := hai.smul (D d t (x-Q.1))
  have heq : convolution (D d t) a x = ∫ y, (D d t (x-y) - D d t (x-Q.1)) • a y := by
    simp_rw [sub_smul]
    rw [integral_sub hi hj, integral_smul, hm, smul_zero, sub_zero, convolution_fixed]
  rw [heq]
  calc
    _ ≤ ∫ y, (A*B)*‖a y‖ := by
      apply norm_integral_le_of_norm_le (hai.norm.const_mul _) (Eventually.of_forall ?_)
      intro y
      by_cases hy : y ∈ cubeSet Q
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hmv y hy) (norm_nonneg _)
      · have ha0 : a y = 0 := Function.notMem_support.mp (fun hy' => hy (hs hy'))
        simp [ha0]
    _ = _ := by rw [integral_const_mul]; dsimp [A, B]; ring

private theorem height_window_measurable {d : ℕ} (hd : 1 ≤ d)
    {a : Euclidean d → ℂ} (ha : PoissonWeightedIntegrable a)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    AEStronglyMeasurable (height a) ((scaleWindow ε R).prod volume) := by
  obtain ⟨K, hK, hbound⟩ := heightKernel_window_bound (d := d) hd hε hεR.le
  exact window_aestronglyMeasurable (heightConvolution_continuousOn ha hε hK hbound)

private theorem square_height_le_gradient {d : ℕ} (hd : 1 ≤ d)
    {a : Euclidean d → ℂ} (ha : PoissonWeightedIntegrable a) {p : ℝ × Euclidean d}
    (ht : 0 < p.1) :
    ‖height a p‖ₑ ^ 2 ≤ ENNReal.ofReal (poissonGradientSq a p.1 p.2) := by
  change ‖convolution (D d p.1) a p.2‖ₑ ^ 2 ≤ _
  rw [← (poissonExtensionDerivatives hd ha ht p.2).2.2.2.2.2,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem box_energy_le {d : ℕ} (b : Euclidean d → ℂ) (Q : Cube d) :
    poissonBoxEnergy b Q ≤ poissonCarlesonSq b * volume (cubeSet Q) := by
  have h : poissonBoxEnergy b Q / volume (cubeSet Q) ≤ poissonCarlesonSq b :=
    le_iSup (fun R : Cube d => poissonBoxEnergy b R / volume (cubeSet R)) Q
  exact (ENNReal.div_le_iff (cube_volume_pos Q).ne' (cube_volume_ne_top Q)).mp h

private theorem window_box_energy_le {d : ℕ} (hd : 1 ≤ d)
    {b : Euclidean d → ℂ} (hb : PoissonWeightedIntegrable b)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) (Q : Cube d) :
    (∫⁻ p in box Q, ‖height b p‖ₑ ^ 2 ∂(scaleWindow ε R).prod volume) ≤
      poissonCarlesonSq b * volume (cubeSet Q) := by
  let := scaleWindow_finite (R := R) hε
  have hmeas := (height_window_measurable hd hb hε hεR).enorm.pow_const 2
  rw [box, setLIntegral_prod_symm _ (hmeas.mono_measure Measure.restrict_le_self)]
  refine le_trans ?_ (box_energy_le b Q)
  apply lintegral_mono fun x => ?_
  have hp : ∀ᵐ t ∂(scaleWindow ε R).restrict (Ioo 0 Q.2.val), 0 < t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ht.1
  refine (lintegral_mono_ae (hp.mono fun t ht =>
    square_height_le_gradient hd hb (p := (t,x)) ht)).trans ?_
  exact lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl

private theorem test_square_norm_le {d : ℕ} {a : Euclidean d → ℂ}
    (ha : MemLp a 2 volume) {Q : Cube d} (hs : Function.support a ⊆ cubeSet Q)
    {M : ℝ} (hbnd : ∀ x, ‖a x‖ ≤ M) :
    (eLpNorm a 2 volume) ^ 2 ≤ ENNReal.ofReal M ^ 2 * volume (cubeSet Q) := by
  rw [← lintegral_norm_sq_eq ha, ← setLIntegral_const]
  calc
    _ = ∫⁻ x in cubeSet Q, ENNReal.ofReal (‖a x‖ ^ 2) := ?_
    _ ≤ _ := lintegral_mono fun x => ?_
  · rw [← lintegral_indicator (measurableSet_cubeSet Q)]
    congr 1
    ext x
    by_cases hx : x ∈ cubeSet Q
    · rw [indicator_of_mem hx]
    · have ha0 := Function.notMem_support.mp (fun hx' => hx (hs hx'))
      simp [hx, ha0]
  · rw [ENNReal.ofReal_pow (norm_nonneg _)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hbnd x)) 2

private theorem window_test_energy_le {d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    (henergy : ∀ {v : Euclidean d → ℂ}, MemLp v 2 volume →
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal (poissonGradientSq v t x) ∂volume ∂poissonScaleMeasure) ≤
        ENNReal.ofReal C * (eLpNorm v 2 volume) ^ 2)
    {a : Euclidean d → ℂ} (ha : PoissonWeightedIntegrable a) (ha2 : MemLp a 2 volume)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    (∫⁻ p, ‖height a p‖ₑ ^ 2 ∂(scaleWindow ε R).prod volume) ≤
      ENNReal.ofReal C * (eLpNorm a 2 volume) ^ 2 := by
  rw [lintegral_prod _ ((height_window_measurable hd ha hε hεR).enorm.pow_const 2)]
  refine le_trans ?_ (henergy ha2)
  have hp : ∀ᵐ t ∂scaleWindow ε R, 0 < t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hε.trans ht.1
  refine (lintegral_mono_ae (hp.mono fun t ht =>
    lintegral_mono fun x => square_height_le_gradient hd ha (p := (t,x)) ht)).trans ?_
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private abbrev root (u : ℝ≥0∞) : ℝ≥0∞ := u ^ (1 / 2 : ℝ)

private lemma root_mul (x y : ℝ≥0∞) : root (x * y) = root x * root y :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

private lemma root_sq (x : ℝ≥0∞) : root (x ^ 2) = x := by
  rw [root, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private lemma root_mul_self (x : ℝ≥0∞) : root x * root x = x := by
  rw [← pow_two, ← ENNReal.rpow_two, root, ← ENNReal.rpow_mul]
  norm_num

private lemma root_mono : Monotone root :=
  fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)

private theorem window_cauchy_schwarz {d : ℕ} (hd : 1 ≤ d)
    {b a : Euclidean d → ℂ} (hb : PoissonWeightedIntegrable b) (ha : PoissonWeightedIntegrable a)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) (s : Set (ℝ × Euclidean d)) :
    (∫⁻ p in s, ‖height b p‖ₑ * ‖height a p‖ₑ ∂(scaleWindow ε R).prod volume) ≤
      root (∫⁻ p in s, ‖height b p‖ₑ ^ 2 ∂(scaleWindow ε R).prod volume) *
      root (∫⁻ p in s, ‖height a p‖ₑ ^ 2 ∂(scaleWindow ε R).prod volume) := by
  have ht : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  simpa only [root, ENNReal.rpow_two, Pi.mul_apply] using ENNReal.lintegral_mul_le_Lp_mul_Lq
    (((scaleWindow ε R).prod (volume : Measure (Euclidean d))).restrict s) ht
    ((height_window_measurable hd hb hε hεR).enorm.mono_measure Measure.restrict_le_self)
    ((height_window_measurable hd ha hε hεR).enorm.mono_measure Measure.restrict_le_self)

private theorem scale_square_le (r : ℝ) :
    (∫⁻ t in Ioo 0 r, ENNReal.ofReal (t ^ 2) ∂poissonScaleMeasure) ≤ ENNReal.ofReal r ^ 2 := by
  change (∫⁻ t in Ioo 0 r, ENNReal.ofReal (t ^ 2)
    ∂(((volume : Measure ℝ).restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal t⁻¹))) ≤ _
  rw [restrict_withDensity measurableSet_Ioo, Measure.restrict_restrict_of_subset
    (show Ioo 0 r ⊆ Ioi 0 from Ioo_subset_Ioi_self),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  calc
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := r))]
        with t ht
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le),
        show t⁻¹ * t ^ 2 = t by field_simp]
      exact ENNReal.ofReal_le_ofReal ht.2.le
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, pow_two]

private theorem shell_height_energy {d : ℕ} {ε R A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (Q : Cube d) {s : Set (ℝ × Euclidean d)} (hs : MeasurableSet s) (hsQ : s ⊆ box Q)
    {a : Euclidean d → ℂ} (h : ∀ p ∈ s, ‖height a p‖ ≤ A * p.1) :
    (∫⁻ p in s, ‖height a p‖ₑ ^ 2 ∂(scaleWindow ε R).prod volume) ≤
      ENNReal.ofReal A ^ 2 * ENNReal.ofReal Q.2.val ^ 2 * volume (cubeSet Q) := by
  let := scaleWindow_finite (R := R) hε
  let μ := (scaleWindow ε R).prod (volume : Measure (Euclidean d))
  calc
    _ ≤ ∫⁻ p in s, ENNReal.ofReal A ^ 2 * ENNReal.ofReal (p.1 ^ 2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) hs] with p hp
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_mul (sq_nonneg A), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by
        exact mul_nonneg hA (hsQ hp).1.1.le)).2 (h p hp))
    _ ≤ ∫⁻ p in box Q, ENNReal.ofReal A ^ 2 * ENNReal.ofReal (p.1 ^ 2) ∂μ :=
      lintegral_mono_set hsQ
    _ ≤ _ := by
      rw [box, ← Measure.prod_restrict]
      refine (lintegral_prod_le _).trans ?_
      simp only [lintegral_const, mul_assoc]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop), ← mul_assoc]
      rw [Measure.restrict_apply_univ, ← mul_assoc]
      apply mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
      exact (lintegral_mono' (Measure.restrict_mono Subset.rfl
        (show scaleWindow ε R ≤ poissonScaleMeasure from Measure.restrict_le_self)) le_rfl).trans
          (scale_square_le _)

private theorem test_norm_integral_le {d : ℕ} {a : Euclidean d → ℂ}
    {Q : Cube d} (hs : Function.support a ⊆ cubeSet Q)
    {M : ℝ} (hbnd : ∀ x, ‖a x‖ ≤ M) (hai : Integrable a volume) :
    (∫ x, ‖a x‖) ≤ M * Q.2.val ^ d := by
  have heq : (fun x => ‖a x‖) = (cubeSet Q).indicator (fun x => ‖a x‖) := by
    ext x
    by_cases hx : x ∈ cubeSet Q
    · rw [indicator_of_mem hx]
    · simp [hx, Function.notMem_support.mp (fun hx' => hx (hs hx'))]
  rw [congrArg (fun f : Euclidean d → ℝ => ∫ x, f x) heq,
    integral_indicator (measurableSet_cubeSet Q), ← cube_volume_real]
  simpa [mul_comm M] using
    (setIntegral_mono_on hai.norm.integrableOn (integrableOn_const (cube_volume_ne_top Q))
      (measurableSet_cubeSet Q) (fun x _ => hbnd x))

private theorem shell_pairing_le {d : ℕ} (hd : 1 ≤ d) {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ {t : ℝ}, 0 < t → ∀ z : Euclidean d,
      ‖fderiv ℝ (D d t) z‖ ≤ K * t / (t + ‖z‖) ^ (d + 2))
    {b a : Euclidean d → ℂ} (hb : PoissonWeightedIntegrable b)
    (ha : Continuous a) (hac : HasCompactSupport a) (hm : (∫ y, a y) = 0)
    {Q : Cube d} (hs : Function.support a ⊆ cubeSet Q)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖a x‖ ≤ M)
    {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (I J : Cube d) (hcenter : I.1 = Q.1) (hsides : J.2.val = 2 * I.2.val)
    (hlarge : 4 * ((d : ℝ) + 1) * Q.2.val ≤ I.2.val) :
    (∫⁻ p in box J \ box I, ‖height b p‖ₑ * ‖height a p‖ₑ
      ∂(scaleWindow ε R).prod volume) ≤
      ENNReal.ofReal (K * 4 ^ (d + 2) * ((d : ℝ) + 1) * 2 ^ (d + 1)) *
        (ENNReal.ofReal M * volume (cubeSet Q) * poissonCarlesonENorm b) *
        ENNReal.ofReal (Q.2.val / I.2.val) := by
  let r := I.2.val
  have hr : 0 < r := I.2.property
  have hℓ := Q.2.property
  let K' := K * 4 ^ (d + 2) * ((d : ℝ) + 1)
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  let A := K' * Q.2.val * (M * Q.2.val ^ d) / r ^ (d+2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let V := volume (cubeSet J)
  let μ := (scaleWindow ε R).prod (volume : Measure (Euclidean d))
  let s := box J \ box I
  have ha' := compactTest_weighted ha hac
  have hdifference : ∀ p ∈ s, ‖height a p‖ ≤ A * p.1 := by
    intro p hp
    have ht : 0 < p.1 := hp.1.1.1
    have hfar : r / 2 ≤ p.1 + ‖p.2 - Q.1‖ := by
      by_cases htI : p.1 < r
      · have hxI : p.2 ∉ cubeSet I := fun hx => hp.2 ⟨⟨ht, htI⟩, hx⟩
        have hi : ∃ i : Fin d, r / 2 < |p.2 i - I.1 i| := by
          by_contra! h
          exact hxI h
        obtain ⟨i, hi⟩ := hi
        rw [hcenter] at hi
        have := hi.le.trans (coord_le_norm (p.2 - Q.1) i)
        linarith
      · have htr := le_of_not_gt htI
        linarith [norm_nonneg (p.2 - Q.1)]
    calc
      _ ≤ K' * Q.2.val * p.1 * (∫ y, ‖a y‖) / r ^ (d+2) :=
        height_decay hK hgrad ha hs hm hr ht hlarge hfar
      _ ≤ A * p.1 := by
        calc
          _ ≤ K' * Q.2.val * p.1 * (M * Q.2.val ^ d) / r ^ (d+2) := by
            gcongr
            exact test_norm_integral_le hs hbound (ha.integrable_of_hasCompactSupport hac)
          _ = _ := by dsimp [A]; ring
  calc
    _ ≤ root (poissonCarlesonSq b * V) * root (ENNReal.ofReal A ^ 2 *
          ENNReal.ofReal J.2.val ^ 2 * V) := by
      refine (window_cauchy_schwarz hd hb ha' hε hεR s).trans (mul_le_mul' (root_mono ?_) (root_mono ?_))
      · exact (lintegral_mono_set (show s ⊆ box J from sdiff_subset)).trans
          (window_box_energy_le hd hb hε hεR J)
      · exact shell_height_energy hε hA J ((measurableSet_box J).diff (measurableSet_box I))
          sdiff_subset hdifference
    _ = poissonCarlesonENorm b * (V * ENNReal.ofReal J.2.val * ENNReal.ofReal A) := by
      simp only [root_mul, root_sq]
      rw [show root (poissonCarlesonSq b) * root V *
          (ENNReal.ofReal A * ENNReal.ofReal J.2.val * root V) =
          poissonCarlesonENorm b * ((root V * root V) * ENNReal.ofReal J.2.val * ENNReal.ofReal A)
          by rw [show poissonCarlesonENorm b = root (poissonCarlesonSq b) from rfl]; ac_rfl,
        root_mul_self]
    _ = _ := by
      have hJ := J.2.property
      have hV : V = ENNReal.ofReal (J.2.val ^ d) := by
        dsimp [V]
        rw [volume_cubeSet, ENNReal.ofReal_pow hJ.le]
      rw [hV, volume_cubeSet, ← ENNReal.ofReal_pow hℓ.le]
      have halg : J.2.val ^ d * J.2.val * A =
          K * 4 ^ (d + 2) * ((d : ℝ) + 1) * 2 ^ (d + 1) *
          (M * Q.2.val ^ d) * (Q.2.val / r) := by
        rw [hsides]
        change (2*r)^d * (2*r) * A = _
        dsimp [A, K']
        simp only [mul_pow, pow_succ _ (d+1), pow_succ _ d]
        field_simp
      simp only [← ENNReal.ofReal_mul (show 0 ≤ J.2.val ^ d by positivity),
        ← ENNReal.ofReal_mul (show 0 ≤ J.2.val ^ d * J.2.val by positivity), halg]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hM]
      ac_rfl

private theorem window_lintegral_le_sum {d : ℕ} {ε R : ℝ} (hε : 0 < ε)
    (Q : Cube d) {L : ℝ} (hL : 0 < L)
    (f : ℝ × Euclidean d → ℝ≥0∞) :
    let J := fun n : ℕ => cubeDilate (L * (2:ℝ)^n) (by positivity) Q
    (∫⁻ p, f p ∂(scaleWindow ε R).prod volume) ≤
      (∫⁻ p in box (J 0), f p ∂(scaleWindow ε R).prod volume) +
        ∑' n, ∫⁻ p in box (J (n+1)) \ box (J n), f p ∂(scaleWindow ε R).prod volume := by
  classical
  dsimp only
  let J := fun n : ℕ => cubeDilate (L * (2:ℝ)^n) (by positivity) Q
  let S := fun n : ℕ => box (J (n+1)) \ box (J n)
  let U := box (J 0) ∪ ⋃ n, S n
  let μ := (scaleWindow ε R).prod (volume : Measure (Euclidean d))
  have hℓ := Q.2.property
  have hU : MeasurableSet U := (measurableSet_box _).union
    (MeasurableSet.iUnion fun _ => (measurableSet_box _).diff (measurableSet_box _))
  have hcover : ∀ p : ℝ × Euclidean d, 0 < p.1 → p ∈ U := by
    intro p hp
    have hex : ∃ n, p ∈ box (J n) := by
      let m := max p.1 (2 * ‖p.2 - Q.1‖)
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (m / (L * Q.2.val)) (show (1:ℝ) < 2 by norm_num)
      have hside : m < (J n).2.val := by
        have h := (div_lt_iff₀ (mul_pos hL hℓ)).mp hn
        exact h.trans_eq (by change _ = L * (2:ℝ)^n * Q.2.val; ring)
      exact ⟨n, ⟨hp, (le_max_left _ _).trans_lt hside⟩, fun i => by
        have hi := coord_le_norm (p.2 - Q.1) i
        change |p.2 i - Q.1 i| ≤ ‖p.2 - Q.1‖ at hi
        change |p.2 i - Q.1 i| ≤ (J n).2.val / 2
        have hm : 2 * ‖p.2 - Q.1‖ ≤ m := le_max_right _ _
        linarith⟩
    have he := Nat.find_spec hex
    cases h : Nat.find hex with
    | zero =>
        rw [h] at he
        exact Or.inl he
    | succ n =>
        rw [h] at he
        exact Or.inr (mem_iUnion.mpr ⟨n, he, Nat.find_min hex (by rw [h]; exact Nat.lt_succ_self _)⟩)
  have hp : ∀ᵐ p ∂μ, p ∈ U := by
    have ht : ∀ᵐ t ∂scaleWindow ε R, 0 < t :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hε.trans ht.1
    apply (Measure.ae_prod_mem_iff_ae_ae_mem hU).2
    exact ht.mono fun t ht => Eventually.of_forall fun x => hcover (t,x) ht
  calc
    _ = ∫⁻ p in U, f p ∂μ := by
      rw [← lintegral_indicator hU]
      exact lintegral_congr_ae (hp.mono fun p hp => (indicator_of_mem hp _).symm)
    _ ≤ (∫⁻ p in box (J 0), f p ∂μ) + ∫⁻ p in ⋃ n, S n, f p ∂μ :=
      lintegral_union_le _ _ _
    _ ≤ _ := add_le_add le_rfl (lintegral_iUnion_le _ _)

private theorem pairing_bound_for_smooth_tests {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ≥0∞, C < (∞ : ℝ≥0∞) ∧
      ∀ {b a : Euclidean d → ℂ}, PoissonWeightedIntegrable b →
        ContDiff ℝ ∞ a → (∫ y, a y) = 0 →
        ∀ Q : Cube d, Function.support a ⊆ cubeSet Q →
        ∀ {M : ℝ}, 0 ≤ M → (∀ x, ‖a x‖ ≤ M) →
        ‖poissonBoundaryPairing b a‖ₑ ≤
          C * (ENNReal.ofReal M * volume (cubeSet Q) * poissonCarlesonENorm b) := by
  obtain ⟨E, hE, henergy⟩ := poissonSquareEnergy hd
  obtain ⟨K, hK, hgrad⟩ := poissonKernelGradientBounds hd
  let L : ℝ := 4 * ((d : ℝ) + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) d]
  let C₀ := root (ENNReal.ofReal E) * root (ENNReal.ofReal L ^ d)
  let C₁ := ENNReal.ofReal (K * 4 ^ (d + 2) * ((d : ℝ) + 1) * 2 ^ (d + 1))
  refine ⟨4 * (C₀ + C₁*2), ?_, ?_⟩
  · have h0 : C₀ < (∞ : ℝ≥0∞) := by
      dsimp [C₀, root]
      apply ENNReal.mul_lt_top <;> apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      · exact ENNReal.ofReal_ne_top
      · exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    have h1 : C₁ < (∞ : ℝ≥0∞) := ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨h0, ENNReal.mul_lt_top h1 (by norm_num)⟩)
  intro b a hb ha hm Q hs M hM hbound
  have hac : HasCompactSupport a :=
    (isCompact_cubeSet Q).of_isClosed_subset isClosed_closure
      (closure_minimal hs (isCompact_cubeSet Q).isClosed)
  have ha' := compactTest_weighted ha.continuous hac
  have ha2 : MemLp a 2 volume := hac.memLp_of_bound ha.continuous.aestronglyMeasurable M (Eventually.of_forall hbound)
  let T := ENNReal.ofReal M * volume (cubeSet Q) * poissonCarlesonENorm b
  let J := fun n : ℕ => cubeDilate (L * (2:ℝ)^n) (by positivity) Q
  have hmain : ∀ {ε R : ℝ}, 0 < ε → ε < R →
      ‖poissonWindowPairing b a ε R‖ₑ ≤ 4 * ((C₀ + C₁ * 2) * T) := by
    intro ε R hε hεR
    let := scaleWindow_finite (R := R) hε
    let μ := (scaleWindow ε R).prod (volume : Measure (Euclidean d))
    let f := fun p : ℝ × Euclidean d => ‖height b p‖ₑ * ‖height a p‖ₑ
    have hJ0 : J 0 = cubeDilate L hL Q := by simp [J]
    have hinner : (∫⁻ p in box (J 0), f p ∂μ) ≤ C₀ * T := by
      refine (window_cauchy_schwarz hd hb ha' hε hεR (box (J 0))).trans ?_
      calc
        _ ≤ root (poissonCarlesonSq b * volume (cubeSet (J 0))) *
            root (ENNReal.ofReal E * (ENNReal.ofReal M ^ 2 * volume (cubeSet Q))) := by
          refine mul_le_mul' (root_mono (window_box_energy_le hd hb hε hεR _)) (root_mono ?_)
          exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
            ((window_test_energy_le hd henergy ha' ha2 hε hεR).trans
              (mul_le_mul' le_rfl (test_square_norm_le ha2 hs hbound)))
        _ = _ := by
          rw [hJ0, volume_cubeDilate]
          simp only [root_mul, root_sq, C₀, T, show poissonCarlesonENorm b =
            root (poissonCarlesonSq b) from rfl]
          rw [show root (poissonCarlesonSq b) * (root (ENNReal.ofReal L ^ d) *
              root (volume (cubeSet Q))) *
              (root (ENNReal.ofReal E) * (ENNReal.ofReal M * root (volume (cubeSet Q)))) =
              root (ENNReal.ofReal E) * root (ENNReal.ofReal L ^ d) *
              (ENNReal.ofReal M * (root (volume (cubeSet Q)) * root (volume (cubeSet Q))) *
                root (poissonCarlesonSq b)) by ac_rfl, root_mul_self]
    have hout : ∀ n : ℕ, (∫⁻ p in box (J (n+1)) \ box (J n), f p ∂μ) ≤
        (C₁ * T) * ((2 : ℝ≥0∞)⁻¹)^n := by
      intro n
      have hℓ := Q.2.property
      have hJn : (J n).2.val = L * (2:ℝ)^n * Q.2.val := rfl
      have hJn' : 0 < (J n).2.val := (J n).2.property
      have hn : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      have hlarge : 4 * ((d : ℝ) + 1) * Q.2.val ≤ (J n).2.val := by
        rw [hJn]
        change L * Q.2.val ≤ _
        gcongr
        exact le_mul_of_one_le_right hL.le hn
      have hnext : (J (n+1)).2.val = 2 * (J n).2.val := by
        simp only [J, cubeDilate, pow_succ]
        ring
      refine (shell_pairing_le hd hK (fun ht z => (hgrad ht z).2) hb ha.continuous hac hm
        hs hM hbound hε hεR (J n) (J (n+1)) rfl hnext hlarge).trans ?_
      gcongr
      have htwo : ENNReal.ofReal ((2:ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [← htwo, ← ENNReal.ofReal_pow (by positivity), inv_pow]
      apply ENNReal.ofReal_le_ofReal
      rw [hJn, div_le_iff₀ (by positivity)]
      calc
        Q.2.val ≤ L * Q.2.val := le_mul_of_one_le_left hℓ.le hL1
        _ = ((2:ℝ)^n)⁻¹ * (L * (2:ℝ)^n * Q.2.val) := by field_simp
    have hi := (poissonFiniteWindowPairing hd hb ha hac hm hε hεR).1
    have heq : poissonWindowPairing b a ε R =
        4 * ∫ p, height b p * star (height a p) ∂μ := by
      rw [integral_prod (μ := scaleWindow ε R) (ν := volume)
        (fun p => height b p * star (height a p)) hi]
      rfl
    rw [heq, enorm_mul]
    have h4 : ‖(4 : ℂ)‖ₑ = (4 : ℝ≥0∞) := by rw [← ofReal_norm]; norm_num
    rw [h4]
    apply mul_le_mul' le_rfl
    calc
      _ ≤ ∫⁻ p, f p ∂μ := by
        simpa only [f, ← ofReal_norm, norm_mul, norm_star, ENNReal.ofReal_mul (norm_nonneg _)] using
          (enorm_integral_le_lintegral_enorm (μ := μ) (fun p => height b p * star (height a p)))
      _ ≤ (∫⁻ p in box (J 0), f p ∂μ) +
          ∑' n, ∫⁻ p in box (J (n+1)) \ box (J n), f p ∂μ :=
        window_lintegral_le_sum hε Q hL f
      _ ≤ C₀ * T + ∑' n : ℕ, (C₁ * T) * ((2 : ℝ≥0∞)⁻¹)^n :=
        add_le_add hinner (ENNReal.tsum_le_tsum hout)
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        simp [add_mul, mul_right_comm]
  have hlim := (continuous_enorm.tendsto (poissonBoundaryPairing b a)).comp
    (poissonImproperPairing hd hb ha hac hm)
  rw [mul_assoc]
  apply le_of_tendsto hlim
  have hsmall : ∀ᶠ p : ℝ × ℝ in (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ),
      p.1 ∈ Ioo (0:ℝ) 1 := by
    exact (tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := (atTop : Filter ℝ))).eventually
      (Ioo_mem_nhdsGT (by norm_num))
  have hlarge : ∀ᶠ p : ℝ × ℝ in (𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ), 1 ≤ p.2 :=
    (tendsto_snd (f := 𝓝[>] (0:ℝ)) (g := (atTop : Filter ℝ))).eventually (eventually_ge_atTop 1)
  filter_upwards [hsmall, hlarge] with p hp hq
  exact hmain hp.1 (hp.2.trans_le hq)

open scoped Convolution
open ContinuousLinearMap (lsmul)

private def cubeMollifier {d : ℕ} (Q : Cube d) (n : ℕ) : ContDiffBump (0 : Euclidean d) where
  rIn := Q.2.val / (4 * (n + 1 : ℝ))
  rOut := Q.2.val / (2 * (n + 1 : ℝ))
  rIn_pos := div_pos Q.2.property (by positivity)
  rIn_lt_rOut := by
    have hℓ := Q.2.property
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    linarith [mul_pos hℓ (show 0 < (n + 1 : ℝ) by positivity)]

private theorem cubeMollifier_radius_le {d : ℕ} (Q : Cube d) (n : ℕ) :
    (cubeMollifier Q n).rOut ≤ Q.2.val / 2 := by
  change Q.2.val / (2 * (n + 1 : ℝ)) ≤ Q.2.val / 2
  exact div_le_div_of_nonneg_left Q.2.property.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem cubeMollifier_radius_tendsto {d : ℕ} (Q : Cube d) :
    Tendsto (fun n : ℕ => (cubeMollifier Q n).rOut) atTop (𝓝 0) := by
  convert (tendsto_const_div_atTop_nhds_zero_nat (Q.2.val / 2)).comp
    (tendsto_add_atTop_nat 1) using 1
  ext n
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, cubeMollifier]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem mollified_test_properties {d : ℕ} (Q : Cube d) {a : Euclidean d → ℂ}
    (ha : Integrable a volume) (hs : Function.support a ⊆ cubeSet Q)
    (hm : (∫ x, a x) = 0) {M : ℝ} (hbnd : ∀ x, ‖a x‖ ≤ M) :
    ∃ u : ℕ → Euclidean d → ℂ,
      (∀ n, ContDiff ℝ ∞ (u n)) ∧
      (∀ n, Function.support (u n) ⊆ cubeSet (cubeDilate 2 (by norm_num) Q)) ∧
      (∀ n, (∫ x, u n x) = 0) ∧ (∀ n x, ‖u n x‖ ≤ M) ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (a x)) := by
  let φ := cubeMollifier Q
  let L := lsmul ℝ ℝ (E := ℂ)
  let u := fun n => ((φ n).normed volume ⋆[L, volume] a)
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left L
      (φ n).contDiff_normed ha.locallyIntegrable
  · intro n x hx
    have hx' := MeasureTheory.support_convolution_subset L hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx'
    rw [(φ n).support_normed_eq] at hy
    have hyn : ‖y‖ ≤ Q.2.val / 2 :=
      (mem_ball_zero_iff.mp hy).le.trans (cubeMollifier_radius_le Q n)
    intro i
    change |y i + z i - Q.1 i| ≤ (2 * Q.2.val) / 2
    have hz' := hs hz i
    have hy' := (coord_le_norm y i).trans hyn
    rw [show y i + z i - Q.1 i = y i + (z i - Q.1 i) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  · intro n
    rw [MeasureTheory.integral_convolution L (φ n).integrable_normed ha, hm, map_zero]
  · intro n x
    have h : ∀ y, ‖(φ n).normed volume y • a (x-y)‖ ≤ (φ n).normed volume y * M := by
      intro y
      rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hbnd _) ((φ n).nonneg_normed _)
    calc
      ‖u n x‖ ≤ ∫ y, (φ n).normed volume y * M :=
        norm_integral_le_of_norm_le ((φ n).integrable_normed.mul_const M) (Eventually.of_forall h)
      _ = M := by rw [integral_mul_const, (φ n).integral_normed, one_mul]
  · apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (K := 2) (cubeMollifier_radius_tendsto Q) ?_ ha.locallyIntegrable
    exact Eventually.of_forall fun n => le_of_eq (by
      change Q.2.val / (2 * (n + 1 : ℝ)) = 2 * (Q.2.val / (4 * (n + 1 : ℝ)))
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      norm_num)

private theorem boundary_pairing_tendsto {d : ℕ} {b a : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (Q : Cube d)
    (hs : Function.support a ⊆ cubeSet Q) {u : ℕ → Euclidean d → ℂ}
    (hu : ∀ n, Continuous (u n)) (hus : ∀ n, Function.support (u n) ⊆ cubeSet Q)
    {M : ℝ} (hub : ∀ n x, ‖u n x‖ ≤ M)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (a x))) :
    Tendsto (fun n => poissonBoundaryPairing b (u n)) atTop (𝓝 (poissonBoundaryPairing b a)) := by
  have he (v : Euclidean d → ℂ) (hv : Function.support v ⊆ cubeSet Q) :
      poissonBoundaryPairing b v = ∫ x in cubeSet Q, b x * star (v x) := by
    rw [← integral_indicator (measurableSet_cubeSet Q)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change b x * star (v x) = (cubeSet Q).indicator (fun x => b x * star (v x)) x
      by_cases hx : x ∈ cubeSet Q
      · simp [hx]
      · simp [hx, Function.notMem_support.mp (fun hx' => hx (hv hx'))]
  simp_rw [he _ (hus _), he _ hs]
  have hbi := hb.integrableOn_isCompact (isCompact_cubeSet Q)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖b x‖ * M)
  · exact Eventually.of_forall fun n =>
      hbi.aestronglyMeasurable.mul ((continuous_star.comp (hu n)).aestronglyMeasurable)
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hub n x) (norm_nonneg _)
  · exact hbi.norm.mul_const M
  · exact (ae_restrict_of_ae ht).mono fun x hx =>
      tendsto_const_nhds.mul ((continuous_star.tendsto (a x)).comp hx)

private def complexPhase (z : ℂ) : ℂ := (‖z‖ : ℂ)⁻¹ * z

private lemma complexPhase_measurable : Measurable complexPhase := by
  unfold complexPhase
  fun_prop

private lemma norm_complexPhase_le (z : ℂ) : ‖complexPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [complexPhase, hz]
  · rw [complexPhase, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

private lemma mul_star_complexPhase (z : ℂ) : z * star (complexPhase z) = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  change z * conj ((‖z‖ : ℂ)⁻¹ * z) = _
  rw [map_mul, map_inv₀, Complex.conj_ofReal,
    show z * ((‖z‖ : ℂ)⁻¹ * conj z) =
      (‖z‖ : ℂ)⁻¹ * (z * conj z) by ring, Complex.mul_conj']
  field_simp

open FourierAN06.Testing (cubeMean cubeMeanOscillationFormula cubeBMOENorm)
open private integral_star_complex from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.PoissonPairing

private theorem cube_oscillation_test {d : ℕ} {b : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (Q : Cube d) :
    ∃ a : Euclidean d → ℂ, Integrable a volume ∧ Function.support a ⊆ cubeSet Q ∧
      (∫ x, a x) = 0 ∧ (∀ x, ‖a x‖ ≤ 2) ∧
      poissonBoundaryPairing b a = Complex.ofReal (∫ x in cubeSet Q, ‖b x - cubeMean b Q‖) := by
  let s := cubeSet Q
  let μ := volume.restrict s
  let v := fun x => complexPhase (b x - cubeMean b Q)
  let m := cubeMean v Q
  let a := s.indicator (fun x => v x - m)
  have hμ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact (cube_volume_ne_top Q).lt_top⟩
  have hs := measurableSet_cubeSet Q
  have hi := hb.integrableOn_isCompact (isCompact_cubeSet Q)
  have hv : Integrable v μ := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (complexPhase_measurable.comp_aemeasurable
        (hi.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable).aestronglyMeasurable
    · exact Eventually.of_forall fun x => norm_complexPhase_le _
  have hmean (f : Euclidean d → ℂ) : cubeMean f Q = (volume.real s)⁻¹ • ∫ x, f x ∂μ := rfl
  have hvol : volume.real s ≠ 0 := by
    rw [cube_volume_real]
    exact pow_ne_zero _ Q.2.property.ne'
  have hreal : μ.real univ = volume.real s := by simp [μ, Measure.real]
  have hvnorm : ∀ x, ‖v x‖ ≤ 1 := fun _ => norm_complexPhase_le _
  have hcenter (f : Euclidean d → ℂ) (hf : Integrable f μ) :
      (∫ x, f x - cubeMean f Q ∂μ) = 0 := by
    rw [integral_sub hf (integrable_const _), integral_const, hmean]
    rw [hreal, smul_smul, mul_inv_cancel₀ hvol, one_smul, sub_self]
  have hm : ‖m‖ ≤ 1 := by
    change ‖cubeMean v Q‖ ≤ 1
    rw [hmean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    calc
      _ ≤ (volume.real s)⁻¹ * ∫ x, (1:ℝ) ∂μ :=
        mul_le_mul_of_nonneg_left
          (norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall (fun _ =>
            norm_complexPhase_le _))) (inv_nonneg.mpr measureReal_nonneg)
      _ = 1 := by
        rw [integral_const, smul_eq_mul, mul_one]
        rw [hreal, inv_mul_cancel₀ hvol]
  have hvi : Integrable (fun x => v x - m) μ := hv.sub (integrable_const _)
  refine ⟨a, (integrable_indicator_iff hs).2 hvi, Set.support_indicator_subset,
    ?_, ?_, ?_⟩
  · dsimp only [a]
    rw [integral_indicator hs]
    exact hcenter v hv
  · intro y
    by_cases hy : y ∈ s
    · dsimp only [a]
      rw [indicator_of_mem hy]
      exact (norm_sub_le _ _).trans (by linarith [hvnorm y])
    · simp [a, hy]
  · let w := fun x => b x - cubeMean b Q
    have hw : Integrable w μ := hi.sub (integrable_const _)
    have hwi : ∀ x, ‖v x - m‖ ≤ 2 := fun x =>
      (norm_sub_le _ _).trans (by linarith [hvnorm x])
    have hst : Integrable (fun x => star (v x - m)) μ :=
      hvi.norm.mono' ((continuous_star.measurable.comp_aemeasurable
        hvi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_star])
    have hwv : Integrable (fun x => w x * star (v x - m)) μ :=
      hw.mul_bdd hst.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [norm_star]; exact hwi x)
    have hstar : (∫ x, star (v x - m) ∂μ) = 0 := by
      rw [integral_star_complex, hcenter v hv, star_zero]
    have heq : poissonBoundaryPairing b a = ∫ x, b x * star (v x - m) ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change b x * star (a x) = s.indicator (fun x => b x * star (v x - m)) x
        by_cases hx : x ∈ s <;> simp [a, hx]
    rw [heq]
    calc
      _ = (∫ x, w x * star (v x - m) ∂μ) +
          ∫ x, cubeMean b Q * star (v x - m) ∂μ := by
        rw [← integral_add hwv (hst.const_mul _)]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by dsimp [w]; ring
      _ = ∫ x, w x * star (v x - m) ∂μ := by rw [integral_const_mul, hstar, mul_zero, add_zero]
      _ = ∫ x, (‖w x‖ : ℂ) - w x * star m ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change w x * star (v x - m) = (‖w x‖ : ℂ) - w x * star m
          rw [star_sub, mul_sub, show v x = complexPhase (w x) from rfl, mul_star_complexPhase]
      _ = (∫ x, (‖w x‖ : ℂ) ∂μ) - ∫ x, w x * star m ∂μ :=
        integral_sub hw.norm.ofReal (hw.mul_const _)
      _ = _ := by
        rw [integral_mul_const, show (∫ x, w x ∂μ) = 0 from hcenter b hi,
          zero_mul, sub_zero, integral_complex_ofReal]

/-- The full-gradient Carleson norm bounds the cube mean oscillation seminorm. -/
theorem cubeBMOLePoissonCarleson :
    Specs.FourierAN06.Hardy.CubeBMOLePoissonCarleson := by
  intro d hd
  obtain ⟨C, hC, htest⟩ := pairing_bound_for_smooth_tests hd
  let D := C * ENNReal.ofReal 2 * ENNReal.ofReal 2 ^ d
  have hD : D < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  intro b hb _hbfin
  change cubeBMOENorm b ≤ _
  unfold cubeBMOENorm
  apply iSup_le
  intro Q
  obtain ⟨a, hai, has, ham, hab, hpair⟩ := cube_oscillation_test hb.1 Q
  obtain ⟨u, hu, hus, hum, hub, hut⟩ := mollified_test_properties Q hai has ham hab
  let J := cubeDilate 2 (by norm_num) Q
  have hJs : cubeSet Q ⊆ cubeSet J :=
    cubeSet_subset_of_side_le rfl (show Q.2.val ≤ 2 * Q.2.val by linarith [Q.2.property])
  have hlim := boundary_pairing_tendsto hb.1 J (has.trans hJs)
    (fun n => (hu n).continuous) hus hub hut
  have hbound : ‖poissonBoundaryPairing b a‖ₑ ≤
      C * (ENNReal.ofReal 2 * volume (cubeSet J) * poissonCarlesonENorm b) :=
    le_of_tendsto ((continuous_enorm.tendsto _).comp hlim)
      (Eventually.of_forall fun n => htest hb (hu n) (hum n) J (hus n) (by norm_num) (hub n))
  have hnonneg : 0 ≤ ∫ x in cubeSet Q, ‖b x - cubeMean b Q‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [hpair, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnonneg, volume_cubeDilate] at hbound
  have hosc := cubeMeanOscillationFormula b hb.1 Q
  rw [hosc, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg), mul_comm,
    ENNReal.ofReal_inv_of_pos (by rw [cube_volume_real]; exact pow_pos Q.2.property _)]
  change ENNReal.ofReal (∫ x in cubeSet Q, ‖b x - cubeMean b Q‖) /
    ENNReal.ofReal (volume (cubeSet Q)).toReal ≤ _
  rw [ENNReal.ofReal_toReal (cube_volume_ne_top Q),
    ENNReal.div_le_iff (cube_volume_pos Q).ne' (cube_volume_ne_top Q)]
  refine hbound.trans ?_
  rw [show C * (ENNReal.ofReal 2 * (ENNReal.ofReal 2 ^ d * volume (cubeSet Q)) *
      poissonCarlesonENorm b) = D * poissonCarlesonENorm b * volume (cubeSet Q) by
        dsimp [D]; ac_rfl]
  gcongr
  calc
    D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD.ne).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end FourierAN06.Hardy

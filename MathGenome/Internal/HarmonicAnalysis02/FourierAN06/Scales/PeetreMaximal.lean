import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.PeetreMaximal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.Resolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Metric
open scoped ENNReal ContDiff Topology

namespace FourierAN06.Scales.PeetreMaximal

open Specs.AN06.Fourier (Euclidean Schwartz)

noncomputable section

abbrev peetre := @Specs.FourierAN06.Scales.PeetreMaximal.peetre
abbrev scaledKernel := @Specs.FourierAN06.Scales.PeetreMaximal.scaledKernel
abbrev frequencySupportIn := @Specs.FourierAN06.Scales.PeetreMaximal.frequencySupportIn

private abbrev conv := @Specs.AN06.Convolution.convolution

variable {d : ℕ}

private def weight (s a : ℝ) (y : Euclidean d) := (1 + s * ‖y‖) ^ a

private theorem weight_pos {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (y : Euclidean d) :
    0 < weight s a y :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem one_le_weight {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (y : Euclidean d) :
    1 ≤ weight s a y :=
  Real.one_le_rpow (le_add_of_nonneg_right (mul_nonneg hs (norm_nonneg y))) ha

private theorem weight_add_le {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (y z : Euclidean d) : weight s a (y + z) ≤ weight s a y * weight s a z := by
  unfold weight
  rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + s * ‖y‖) (by positivity : 0 ≤ 1 + s * ‖z‖)]
  refine Real.rpow_le_rpow (by positivity) ?_ ha
  have h := mul_le_mul_of_nonneg_left (norm_add_le y z) hs
  nlinarith [mul_nonneg (show 0 ≤ s * ‖y‖ by positivity) (show 0 ≤ s * ‖z‖ by positivity)]

private theorem peetre_le {j : ℤ} {a : ℝ} (ha : 0 ≤ a) {B : ℝ} (hB : 0 ≤ B)
    {g : Euclidean d → ℂ} (hg : ∀ x, ‖g x‖ ≤ B) (x : Euclidean d) :
    peetre j a g x ≤ ENNReal.ofReal B := by
  refine iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
  exact (div_le_iff₀ (weight_pos (by positivity : 0 ≤ (2 : ℝ) ^ j) a y)).2
    ((hg _).trans (le_mul_of_one_le_right hB (one_le_weight (by positivity : 0 ≤ (2 : ℝ) ^ j) ha y)))

private theorem peetre_ne_top {j : ℤ} {a : ℝ} (ha : 0 ≤ a)
    {g : Euclidean d → ℂ} (hg : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) (x : Euclidean d) :
    peetre j a g x ≠ ⊤ := by
  obtain ⟨B, hB⟩ := hg
  exact ne_of_lt ((peetre_le ha ((norm_nonneg (g x)).trans (hB x)) hB x).trans_lt
    ENNReal.ofReal_lt_top)

private theorem norm_le_peetre_mul_weight {j : ℤ} {a : ℝ} {g : Euclidean d → ℂ}
    {x : Euclidean d} (hP : peetre j a g x ≠ ⊤) (y : Euclidean d) :
    ‖g (x - y)‖ ≤ (peetre j a g x).toReal * weight ((2 : ℝ) ^ j) a y := by
  apply (div_le_iff₀ (weight_pos (by positivity) a y)).1
  rw [← ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (weight_pos (by positivity) a y).le)]
  exact ENNReal.toReal_mono hP (le_iSup (fun z =>
    ENNReal.ofReal (‖g (x - z)‖ / weight ((2 : ℝ) ^ j) a z)) y)

private theorem seminorm_decay {N : ℕ} (L : Schwartz d) {B : ℝ} (hB : 0 ≤ B)
    (h0 : SchwartzMap.seminorm ℝ 0 0 L ≤ B) (hN : SchwartzMap.seminorm ℝ N 0 L ≤ B)
    (z : Euclidean d) : ‖L z‖ * (1 + ‖z‖) ^ N ≤ 2 ^ N * B := by
  by_cases hz : ‖z‖ ≤ 1
  · exact mul_le_mul ((SchwartzMap.norm_le_seminorm ℝ L z).trans h0)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) hB |>.trans_eq (mul_comm _ _)
  · calc
      _ ≤ ‖L z‖ * (2 * ‖z‖) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)
      _ = 2 ^ N * (‖z‖ ^ N * ‖L z‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ N * B := by
        gcongr
        exact (by simpa using (SchwartzMap.le_seminorm ℝ N 0 L z).trans hN)

private theorem norm_mul_weight_le {a b : ℝ} {N : ℕ} (hab : a + b ≤ (N : ℝ))
    (L : Schwartz d) {B : ℝ} (hB : 0 ≤ B)
    (h0 : SchwartzMap.seminorm ℝ 0 0 L ≤ B) (hN : SchwartzMap.seminorm ℝ N 0 L ≤ B)
    (z : Euclidean d) : ‖L z‖ * weight 1 a z ≤ 2 ^ N * B * weight 1 (-b) z := by
  have hpos : 0 < 1 + ‖z‖ := by positivity
  have hR : 0 < weight 1 b z := weight_pos zero_le_one b z
  have heq : weight 1 (-b) z * weight 1 b z = 1 := by
    simp only [weight, one_mul, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
  apply le_of_mul_le_mul_right _ hR
  calc
    ‖L z‖ * weight 1 a z * weight 1 b z =
        ‖L z‖ * (1 + ‖z‖) ^ (a + b) := by
          simp [weight, mul_assoc, Real.rpow_add hpos]
    _ ≤ ‖L z‖ * (1 + ‖z‖) ^ N := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg z)) hab)
        (norm_nonneg _)
    _ ≤ 2 ^ N * B := seminorm_decay L hB h0 hN z
    _ = _ := by rw [mul_assoc, heq, mul_one]

private theorem integral_dilate {s : ℝ} (hs : 0 < s) (f : Euclidean d → ℝ) :
    (∫ z, s ^ d * f (s • z) ∂volume) = ∫ z, f z ∂volume := by
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le)]
  simp only [Specs.AN06.Fourier.Euclidean, finrank_euclideanSpace_fin, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

private theorem norm_scaledKernel (L : Schwartz d) (j : ℤ) (z : Euclidean d) :
    ‖scaledKernel j L z‖ = ((2 : ℝ) ^ j) ^ d * ‖L ((2 : ℝ) ^ j • z)‖ := by
  simp only [scaledKernel, Specs.FourierAN06.Scales.PeetreMaximal.scaledKernel, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ j) ^ d)]

private theorem norm_scaledKernel_integrable (L : Schwartz d) (j : ℤ) :
    Integrable (fun z => ‖scaledKernel j L z‖) volume := by
  simp_rw [norm_scaledKernel]
  exact ((L.integrable (μ := volume)).norm.comp_smul (by positivity : (2 : ℝ) ^ j ≠ 0)).const_mul _

private theorem scaledKernel_continuous (L : Schwartz d) (j : ℤ) : Continuous (scaledKernel j L) := by
  change Continuous (fun z => (((2 : ℝ) ^ j) ^ d : ℝ) • L ((2 : ℝ) ^ j • z))
  exact (continuous_const (y := ((2 : ℝ) ^ j) ^ d)).smul
    (L.continuous.comp ((continuous_const (y := (2 : ℝ) ^ j)).smul continuous_id))

theorem uniformKernelEstimate : Specs.FourierAN06.Scales.PeetreMaximal.uniformKernelEstimateType := by
  intro d hd a ha
  have ha₀ : 0 ≤ a := (by positivity : 0 ≤ 2 * (d : ℝ)).trans ha.le
  let b : ℝ := d + 1
  obtain ⟨N, hN⟩ := exists_nat_ge (a + b)
  refine ⟨N, fun B hB => ?_⟩
  let W : Euclidean d → ℝ := weight 1 (-b)
  have hWi : Integrable W volume := by
    change Integrable (fun z : Euclidean d => (1 + 1 * ‖z‖) ^ (-b)) volume
    simpa only [one_mul] using
      (integrable_one_add_norm (E := Euclidean d) (μ := volume)
        (r := b) (by simp [Specs.AN06.Fourier.Euclidean, b]))
  let I : ℝ := ∫ z, W z ∂volume
  have hI : 0 ≤ I := integral_nonneg fun z => (weight_pos zero_le_one (-b) z).le
  let A : ℝ := 1 + 2 ^ N * B * I
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, fun j L hL₀ hLₙ g hg hgB x => ?_⟩
  obtain ⟨D, hD⟩ := hgB
  have hP := peetre_ne_top ha₀ ⟨D, hD⟩ x (j := j)
  let P := (peetre j a g x).toReal
  let s : ℝ := (2 : ℝ) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  have hP₀ : 0 ≤ P := ENNReal.toReal_nonneg
  have hmass : (∫ z, s ^ d * W (s • z) ∂volume) = I := integral_dilate hs W
  have hmi := ((hWi.comp_smul hs.ne').const_mul (s ^ d))
  have hD₀ : 0 ≤ D := (norm_nonneg (g x)).trans (hD x)
  refine iSup_le fun y => ?_
  change ENNReal.ofReal (‖conv (scaledKernel j L) g (x - y)‖ / weight s a y) ≤
    ENNReal.ofReal A * peetre j a g x
  rw [← ENNReal.ofReal_toReal hP, ← ENNReal.ofReal_mul hA.le]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (weight_pos hs.le a y)).2
  let F : Euclidean d → ℂ := fun z => scaledKernel j L z * g (x - y - z)
  have hFi : Integrable F volume := by
    apply ((norm_scaledKernel_integrable L j).const_mul D).mono'
    · exact ((scaledKernel_continuous L j).mul (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        dsimp [F]
        rw [norm_mul, mul_comm D]
        gcongr
        exact hD _
  change ‖∫ z, F z ∂volume‖ ≤ A * P * weight s a y
  calc
    _ ≤ ∫ z, ‖F z‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (P * weight s a y * (2 ^ N * B)) * (s ^ d * W (s • z)) ∂volume := by
      apply integral_mono hFi.norm (hmi.const_mul _)
      intro z
      have hsub : x - y - z = x - (y + z) := by abel
      have hcontrol : ‖g (x - y - z)‖ ≤ P * (weight s a y * weight s a z) := by
        rw [hsub]
        exact (norm_le_peetre_mul_weight hP (y + z)).trans
          (mul_le_mul_of_nonneg_left (weight_add_le hs.le ha₀ y z) hP₀)
      have hweight : weight s a z = weight 1 a (s • z) := by
        rw [weight, weight, norm_smul, Real.norm_eq_abs, abs_of_pos hs, one_mul]
      have hdec := norm_mul_weight_le hN L hB hL₀ hLₙ (s • z)
      calc
        ‖F z‖ ≤ (s ^ d * ‖L (s • z)‖) * (P * (weight s a y * weight s a z)) := by
          dsimp only [F]
          rw [norm_mul, norm_scaledKernel]
          exact mul_le_mul_of_nonneg_left hcontrol (by positivity)
        _ = (P * weight s a y * s ^ d) * (‖L (s • z)‖ * weight 1 a (s • z)) := by
          rw [hweight]
          ring
        _ ≤ (P * weight s a y * s ^ d) * (2 ^ N * B * W (s • z)) :=
          mul_le_mul_of_nonneg_left hdec (by have := weight_pos hs.le a y; positivity)
        _ = _ := by ring
    _ = (2 ^ N * B * I) * P * weight s a y := by rw [integral_const_mul, hmass]; ring
    _ ≤ _ := by dsimp [A]; nlinarith [mul_nonneg hP₀ (weight_pos hs.le a y).le]

theorem kernelEstimate : Specs.FourierAN06.Scales.PeetreMaximal.kernelEstimateType := by
  intro d hd a ha L
  obtain ⟨N, hN⟩ := uniformKernelEstimate d hd a ha
  let B := max (SchwartzMap.seminorm ℝ 0 0 L) (SchwartzMap.seminorm ℝ N 0 L)
  obtain ⟨A, hA, h⟩ := hN B ((apply_nonneg _ _).trans (le_max_left _ _))
  exact ⟨A, hA, fun j => h j L (le_max_left _ _) (le_max_right _ _)⟩

section Reproduction

open AN06.FunctionSpaces
open AN06.Fourier (schwartzFourier schwartzFourier_apply integralFourier_apply dot)
open AN06.Fourier.Tempered (regularLp regularLp_apply)

private def dilateTest {r : ℝ} (hr : r ≠ 0) (φ : Schwartz d) : Schwartz d :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (Units.mk0 r hr • ContinuousLinearEquiv.refl ℝ (Euclidean d)) φ

private theorem dilateTest_apply {r : ℝ} (hr : r ≠ 0) (φ : Schwartz d) (x : Euclidean d) :
    dilateTest hr φ x = φ (r • x) := rfl

/-- The Fourier support condition can equivalently be tested on compactly
supported smooth functions, as for the ordinary distributional support. -/
theorem frequencySupportIn_iff_compactTests {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℂ p (volume : Measure (Euclidean d))) (R : ℝ) :
    frequencySupportIn g R ↔
      ∀ φ : Schwartz d, HasCompactSupport (⇑φ) →
        tsupport φ ⊆ (closedBall (0 : Euclidean d) R)ᶜ →
        AN06.Fourier.Tempered.fourier d (regularLp g) φ = 0 := by
  refine ⟨fun h φ _ hs => h φ hs, ?_⟩
  intro h φ hs
  let χ : DyadicCutoff d := Classical.choice (cutoff_nonempty d)
  let m (n : ℕ) (ξ : Euclidean d) := (χ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℂ)
  let ψ (n : ℕ) := SchwartzMap.smulLeftCLM ℂ (m n) φ
  have hm (n : ℕ) : (m n).HasTemperateGrowth := by
    let f := dilateTest (inv_ne_zero (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)))
      (dyadicSymbolSchwartz χ 0)
    convert f.hasTemperateGrowth using 1
    funext ξ
    simp only [f, m, dilateTest_apply, dyadicSymbolSchwartz_apply, dyadicSymbol_zero]
  have hc (n : ℕ) : HasCompactSupport (m n) := by
    have hχ : HasCompactSupport (fun ξ : Euclidean d => χ (((2 : ℝ) ^ n)⁻¹ • ξ)) :=
      χ.compactSupport.comp_smul (inv_ne_zero (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)))
    exact hχ.comp_left Complex.ofReal_zero
  let T := AN06.Fourier.Tempered.fourier d (regularLp g)
  have hz (n : ℕ) : T (ψ n) = 0 := by
    have heq : (⇑(ψ n) : Euclidean d → ℂ) = m n * ⇑φ :=
      funext fun ξ => AN06.Fourier.Tempered.schwartzMultiply_apply (hm n) φ ξ
    apply h (ψ n)
    · rw [heq]
      exact (hc n).mul_right
    · rw [heq]
      exact tsupport_mul_subset_right.trans hs
  have ht : Filter.Tendsto (fun n => T (ψ n)) Filter.atTop (𝓝 (T φ)) :=
    T.continuous.continuousAt.tendsto.comp (dyadicCutoff_schwartz_tendsto χ φ)
  exact tendsto_nhds_unique ht (by simpa only [hz] using
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℂ)) Filter.atTop (𝓝 0)))

private theorem integral_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) (f : Euclidean d → F) :
    (∫ x, f x ∂volume) = (t ^ d) • ∫ x, f (t • x) ∂volume := by
  rw [Measure.integral_comp_smul_of_nonneg volume f t (hR := ht.le)]
  simp only [Specs.AN06.Fourier.Euclidean, finrank_euclideanSpace_fin, smul_smul]
  rw [mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

private theorem fourier_dilateTest {t : ℝ} (ht : 0 < t) (φ : Schwartz d) (x : Euclidean d) :
    schwartzFourier d (dilateTest (inv_ne_zero ht.ne') φ) x =
      (t ^ d : ℝ) • schwartzFourier d φ (t • x) := by
  rw [schwartzFourier_apply, integralFourier_apply, schwartzFourier_apply, integralFourier_apply]
  refine (integral_rescale ht _).trans (congrArg ((t ^ d : ℝ) • ·) ?_)
  apply integral_congr_ae
  filter_upwards with y
  rw [dilateTest_apply, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  congr 3
  simp only [dot, Specs.AN06.Fourier.dot, real_inner_smul_left, real_inner_smul_right]

private theorem memLp_dilate {t : ℝ} (ht : t ≠ 0) {p : ℝ≥0∞}
    {f : Euclidean d → ℂ} (hf : MemLp f p volume) :
    MemLp (fun x => f (t • x)) p volume := by
  apply MemLp.comp_of_map (f := fun x : Euclidean d => t • x) _
    (measurable_const_smul t).aemeasurable
  rw [Measure.map_addHaar_smul volume ht]
  exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem frequencySupport_dilate {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g f : Lp ℂ p (volume : Measure (Euclidean d)))
    (hf : (f : Euclidean d → ℂ) =ᵐ[volume] fun x => g (t⁻¹ • x))
    (hg : frequencySupportIn g (t / 2)) : frequencySupportIn f (1 / 2) := by
  intro φ hφ
  let ψ := dilateTest (inv_ne_zero ht.ne') φ
  have hψ : tsupport ψ ⊆ (closedBall (0 : Euclidean d) (t / 2))ᶜ := by
    have hpre : tsupport ψ ⊆ (fun y : Euclidean d => t⁻¹ • y) ⁻¹' tsupport φ := by
      refine closure_minimal ?_ (isClosed_closure.preimage (continuous_const_smul t⁻¹))
      intro y hy
      apply subset_closure
      exact hy
    intro y hy
    have hmem := hφ (hpre hy)
    simp only [Set.mem_compl_iff, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), not_le] at hmem ⊢
    calc
      t / 2 = t * (1 / 2) := by ring
      _ < t * (t⁻¹ * ‖y‖) := mul_lt_mul_of_pos_left hmem ht
      _ = ‖y‖ := by rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hz := hg ψ hψ
  change AN06.Fourier.Tempered.fourier d (regularLp f) φ = 0
  change AN06.Fourier.Tempered.fourier d (regularLp g) ψ = 0 at hz
  rw [AN06.Fourier.Tempered.fourier_apply, regularLp_apply] at hz ⊢
  calc
    _ = ∫ x, schwartzFourier d φ x * g (t⁻¹ • x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
    _ = (t ^ d : ℝ) • ∫ x, schwartzFourier d φ (t • x) * g x ∂volume := by
      rw [integral_rescale ht (fun x => schwartzFourier d φ x * g (t⁻¹ • x))]
      simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = ∫ x, schwartzFourier d ψ x * g x ∂volume := by
      simp only [ψ, fourier_dilateTest ht, smul_mul_assoc, integral_smul]
    _ = 0 := hz

private theorem dyadic_reproduces {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (χ : DyadicCutoff d) (g : Lp ℂ p (volume : Measure (Euclidean d)))
    (hg : frequencySupportIn g (1 / 2)) :
    dyadicPiece χ 0 (regularLp g) = regularLp g := by
  rw [dyadicPiece_apply]
  apply (AN06.Fourier.Tempered.fourier d).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply DFunLike.ext
  intro φ
  let m : Euclidean d → ℂ := fun ξ => (dyadicSymbol χ 0 ξ : ℂ)
  let ψ : Schwartz d := SchwartzMap.smulLeftCLM ℂ m φ - φ
  have hm : m.HasTemperateGrowth := dyadicSymbol_temperate χ 0
  have hψ : tsupport ψ ⊆ (closedBall (0 : Euclidean d) (1 / 2))ᶜ := by
    refine (closure_minimal (t := (ball (0 : Euclidean d) 1)ᶜ) ?_
      isOpen_ball.isClosed_compl).trans ?_
    · intro ξ hξ hsmall
      apply hξ
      have hξ₁ : ‖ξ‖ ≤ 1 := (by simpa only [mem_ball, dist_zero_right] using hsmall : ‖ξ‖ < 1).le
      change (SchwartzMap.smulLeftCLM ℂ m φ) ξ - φ ξ = 0
      rw [AN06.Fourier.Tempered.schwartzMultiply_apply hm]
      simp [m, χ.eq_one ξ hξ₁]
    · intro ξ hξ hsmall
      apply hξ
      exact closedBall_subset_ball (by norm_num) hsmall
  have hz := hg ψ hψ
  change AN06.Fourier.Tempered.fourier d (regularLp g) ψ = 0 at hz
  change AN06.Fourier.Tempered.fourier d (regularLp g) (SchwartzMap.smulLeftCLM ℂ m φ) =
    AN06.Fourier.Tempered.fourier d (regularLp g) φ
  exact sub_eq_zero.mp (by simpa only [ψ, map_sub] using hz)

private theorem dyadic_representative (hd : 0 < d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (χ : DyadicCutoff d) (g : Lp ℂ p (volume : Measure (Euclidean d)))
    (hg : frequencySupportIn g (1 / 2)) :
    ∃ u : Euclidean d → ℂ, u =ᵐ[volume] (g : Euclidean d → ℂ) ∧
      ContDiff ℝ ∞ u ∧ (∃ B : ℝ, ∀ x, ‖u x‖ ≤ B) ∧
      u = conv (⇑(dyadicKernel χ 0)) u := by
  let u := dyadicPieceFun χ 0 (regularLp g)
  let K := dyadicKernel χ 0
  have htemp := dyadicPieceFun_temperate χ 0 (regularLp g)
  have hdist := (regularFunction_dyadicPieceFun χ 0 (regularLp g) htemp).trans
    (dyadic_reproduces χ g hg)
  have huconv : u = conv (⇑K) g := funext fun x =>
    (dyadicPieceFun_regularLp_convolution χ 0 g x).2
  have hU : u =ᵐ[volume] (g : Euclidean d → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq htemp.1.continuous.locallyIntegrable
      ((Lp.memLp g).locallyIntegrable (Fact.out : 1 ≤ p))
    intro test htest htestc
    have htc : HasCompactSupport (Complex.ofRealCLM ∘ test) := htestc.comp_left rfl
    let φ : Schwartz d := htc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp htest)
    have hφ := congrArg (fun (T : AN06.Fourier.Tempered.Distribution d) => T φ) hdist
    rw [AN06.Fourier.Tempered.regularFunction_apply, regularLp_apply] at hφ
    exact hφ
  let q := (1 - p⁻¹)⁻¹
  let hqp : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  have hK := K.memLp (μ := volume) q
  have hprod : eLpNorm (⇑K) q volume * eLpNorm (⇑g) p volume ≠ ⊤ :=
    ENNReal.mul_ne_top hK.eLpNorm_ne_top (Lp.memLp g).eLpNorm_ne_top
  refine ⟨u, hU, htemp.1, ⟨(eLpNorm (⇑K) q volume * eLpNorm (⇑g) p volume).toReal, fun x => ?_⟩, ?_⟩
  · have hbound := (AN06.Convolution.young_top hd q p hqp.symm.one_le Fact.out
        (ENNReal.holderConjugate_iff.mp hqp.symm) (⇑K) (⇑g) hK (Lp.memLp g) x).2
    rw [huconv]
    exact ENNReal.toReal_mono hprod (hbound.1.trans hbound.2)
  · refine huconv.trans ?_
    apply funext
    intro x
    apply integral_congr_ae
    filter_upwards [(volume : Measure (Euclidean d)).measurePreserving_sub_left x
      |>.quasiMeasurePreserving.ae hU] with y hy
    exact congrArg (K y • ·) hy.symm

private theorem scaled_representative (hd : 0 < d) {C : ℝ} (hC : 0 < C) :
    ∃ L : Schwartz d, ∀ (j : ℤ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
      (g : Lp ℂ p (volume : Measure (Euclidean d))),
      frequencySupportIn g (C * (2 : ℝ) ^ j) →
      ∃ u : Euclidean d → ℂ, u =ᵐ[volume] (g : Euclidean d → ℂ) ∧
        ContDiff ℝ ∞ u ∧ (∃ B : ℝ, ∀ x, ‖u x‖ ≤ B) ∧
        u = conv (scaledKernel j L) u := by
  let χ : DyadicCutoff d := Classical.choice (cutoff_nonempty d)
  let K := dyadicKernel χ 0
  let r : ℝ := 2 * C
  have hr : 0 < r := by dsimp [r]; positivity
  let L : Schwartz d := (r ^ d : ℝ) • dilateTest hr.ne' K
  refine ⟨L, fun j p _ g hg => ?_⟩
  let s : ℝ := (2 : ℝ) ^ j
  let t := r * s
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := mul_pos hr hs
  have hb : t / 2 = C * s := by dsimp [t, r]; ring
  have hfLp := memLp_dilate (inv_ne_zero ht.ne') (Lp.memLp g)
  let f := hfLp.toLp (fun z => g (t⁻¹ • z))
  have hf := frequencySupport_dilate ht g f hfLp.coeFn_toLp (by rwa [hb])
  obtain ⟨v, hv, hvs, hvb, hvc⟩ := dyadic_representative hd χ f hf
  let u := fun x : Euclidean d => v (t • x)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · have hv' := hv.trans hfLp.coeFn_toLp
    have ht' := (Measure.quasiMeasurePreserving_smul (volume : Measure (Euclidean d)) ht.ne').ae hv'
    filter_upwards [ht'] with x hx
    change v (t • x) = g (t⁻¹ • (t • x)) at hx
    simpa only [u, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hx
  · exact hvs.comp (contDiff_const_smul t)
  · exact hvb.imp (fun B hB x => hB (t • x))
  · funext x
    calc
      u x = ∫ z, K z • v (t • x - z) ∂volume := congrFun hvc (t • x)
      _ = (t ^ d : ℝ) • ∫ z, K (t • z) • v (t • x - t • z) ∂volume :=
        integral_rescale ht _
      _ = conv (scaledKernel j L) u x := by
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with z
        change (t ^ d : ℝ) • (K (t • z) • v (t • x - t • z)) =
          (((s ^ d : ℝ) • ((r ^ d : ℝ) • K (r • (s • z))))) • v (t • (x - z))
        rw [smul_sub, smul_smul r s, ← smul_assoc, smul_smul (s ^ d) (r ^ d)]
        simp only [t, mul_pow, smul_eq_mul]
        rw [mul_comm (s ^ d)]

end Reproduction

private abbrev centeredMax :=
  @Specs.AN06.Maximal.centeredBallMaximal.{0}

private theorem ball_integral_le_maximal (v : Euclidean d → ℝ) (x : Euclidean d)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ z in ball x r, ‖v z‖ₑ ∂volume) ≤
      volume (ball x r) * centeredMax v x := by
  have h : Specs.AN06.Maximal.ballAverage v x r ≤ centeredMax v x :=
    le_iSup_of_le r (le_iSup (fun _ : 0 < r => Specs.AN06.Maximal.ballAverage v x r) hr)
  have hvol : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
  have hvolt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have h' := mul_le_mul_right h (volume (ball x r))
  rw [Specs.AN06.Maximal.ballAverage, ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hvol hvolt, one_mul] at h'
  exact h'

private theorem centeredMax_ne_top {v : Euclidean d → ℝ} {B : ℝ}
    (hB : ∀ z, |v z| ≤ B) (x : Euclidean d) : centeredMax v x ≠ ⊤ := by
  have h : centeredMax v x ≤ ENNReal.ofReal B := by
    refine iSup_le fun r => iSup_le fun hr => ?_
    change (∫⁻ z in ball x r, ‖v z‖ₑ ∂volume) / volume (ball x r) ≤ _
    have hvol : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr).ne'
    have hvolt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    calc
      _ ≤ (∫⁻ _ in ball x r, ENNReal.ofReal B ∂volume) / volume (ball x r) :=
        mul_le_mul_left (lintegral_mono fun z => by
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (hB z)) _
      _ = _ := by rw [setLIntegral_const, ENNReal.mul_div_cancel_right hvol hvolt]
  exact ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top)

/-- A decreasing radial majorant is controlled by a sum over concentric balls. -/
private theorem weighted_integral_le_maximal (d : ℕ) (b : ℝ) (hb : (d : ℝ) < b) :
    ∃ T : ℝ, 0 < T ∧ ∀ {s : ℝ}, 0 < s →
      ∀ (v : Euclidean d → ℝ), Measurable v → ∀ x,
        (∫⁻ z, ENNReal.ofReal (s ^ d * weight s (-b) (x - z)) * ‖v z‖ₑ ∂volume) ≤
          ENNReal.ofReal T * centeredMax v x := by
  let q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - b))
  have hq : q < 1 := by
    dsimp [q]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (sub_neg.mpr hb))
  let V : ℝ≥0∞ := volume (ball (0 : Euclidean d) 1)
  let H : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ d) * V * (∑' n : ℕ, q ^ n)
  have hH : H ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (tsum_geometric_lt_top.mpr hq).ne
  refine ⟨H.toReal + 1, by positivity, fun {s} hs v hv x => ?_⟩
  let r : ℕ → ℝ := fun n => (2 : ℝ) ^ (n + 1) / s
  have hr : ∀ n, 0 < r n := fun n => by dsimp [r]; positivity
  let c : ℝ≥0∞ := ENNReal.ofReal (s ^ d)
  let e : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-b))
  have hb₀ : 0 ≤ b := (Nat.cast_nonneg d).trans hb.le
  let F (n : ℕ) (z : Euclidean d) :=
    (ball x (r n)).indicator (fun z => (c * e ^ n) * ‖v z‖ₑ) z
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_const.mul hv.enorm).indicator measurableSet_ball
  have hmajor (z : Euclidean d) :
      ENNReal.ofReal (s ^ d * weight s (-b) (x - z)) * ‖v z‖ₑ ≤ ∑' n, F n z := by
    have hsN : 0 ≤ s * ‖x - z‖ := by positivity
    obtain ⟨n, hsmall, hlarge⟩ := exists_nat_pow_near
      (show 1 ≤ max 1 (s * ‖x - z‖) from le_max_left _ _) (show (1 : ℝ) < 2 by norm_num)
    have hz : z ∈ ball x (r n) := by
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact (lt_div_iff₀ hs).2 (by
        rw [mul_comm]
        exact (le_max_right (1 : ℝ) _).trans_lt hlarge)
    apply le_trans _ (ENNReal.le_tsum (f := fun n => F n z) n)
    rw [show F n z = (c * e ^ n) * ‖v z‖ₑ from Set.indicator_of_mem hz _]
    gcongr
    dsimp [c, e]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _),
      ← ENNReal.ofReal_mul (pow_nonneg hs.le _)]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
    have hpow : (2 : ℝ) ^ n ≤ 1 + s * ‖x - z‖ :=
      hsmall.trans (max_le (le_add_of_nonneg_right hsN) (le_add_of_nonneg_left zero_le_one))
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) (-b) n, mul_comm (-b),
      Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hpow (neg_nonpos.mpr hb₀)
  have hcoeff (n : ℕ) :
      (c * e ^ n) * volume (ball x (r n)) = (ENNReal.ofReal ((2 : ℝ) ^ d) * V) * q ^ n := by
    rw [Measure.addHaar_ball_of_pos volume x (hr n)]
    have hd : Module.finrank ℝ (Euclidean d) = d := finrank_euclideanSpace_fin
    rw [hd]
    dsimp [c, e, q, r, V]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _),
      ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    have hratio : (2 : ℝ) ^ ((d : ℝ) - b) = 2 ^ d * (2 : ℝ) ^ (-b) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
    have heq : s ^ d * ((2 : ℝ) ^ (-b)) ^ n * ((2 : ℝ) ^ (n + 1) / s) ^ d =
        (2 : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) - b)) ^ n := by
      rw [hratio, mul_pow, div_pow, pow_succ (2 : ℝ) n, mul_pow, pow_right_comm (2 : ℝ) n d]
      field_simp
    simp only [← ENNReal.ofReal_mul (pow_nonneg hs.le _), ← mul_assoc]
    rw [mul_right_comm _ (volume (ball (0 : Euclidean d) 1)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ d)]
    rw [← ENNReal.ofReal_mul (by positivity), heq]
  calc
    _ ≤ ∫⁻ z, ∑' n, F n z ∂volume := lintegral_mono hmajor
    _ = ∑' n, ∫⁻ z, F n z ∂volume := lintegral_tsum fun n => (hF n).aemeasurable
    _ ≤ ∑' n, ((ENNReal.ofReal ((2 : ℝ) ^ d) * V) * q ^ n) * centeredMax v x := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [show (fun z => F n z) =
        (ball x (r n)).indicator (fun z => (c * e ^ n) * ‖v z‖ₑ) from rfl,
        lintegral_indicator measurableSet_ball, lintegral_const_mul _ hv.enorm, ← hcoeff]
      simpa only [mul_assoc] using mul_le_mul_right (ball_integral_le_maximal v x (hr n)) (c * e ^ n)
    _ = H * centeredMax v x := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ ≤ _ := by
      apply mul_le_mul_left
      calc
        H = ENNReal.ofReal H.toReal := (ENNReal.ofReal_toReal hH).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

private theorem weight_square {s : ℝ} (hs : 0 ≤ s) (b : ℝ) (z : Euclidean d) :
    weight s (2 * b) z = weight s b z ^ 2 := by
  unfold weight
  rw [two_mul, Real.rpow_add (by positivity), pow_two]

private theorem weight_neg_mul {s : ℝ} (hs : 0 ≤ s) (b : ℝ) (z : Euclidean d) :
    weight s (-b) z * weight s b z = 1 := by
  unfold weight
  rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]

private theorem scaledKernel_decay (a : ℝ) (L : Schwartz d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (j : ℤ) (z : Euclidean d),
      ‖scaledKernel j L z‖ * weight ((2 : ℝ) ^ j) a z ≤ ((2 : ℝ) ^ j) ^ d * D := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  let B := max (SchwartzMap.seminorm ℝ 0 0 L) (SchwartzMap.seminorm ℝ N 0 L)
  have hB : 0 ≤ B := (apply_nonneg _ _).trans (le_max_left _ _)
  refine ⟨2 ^ N * B + 1, by positivity, fun j z => ?_⟩
  let s : ℝ := (2 : ℝ) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  have hb := norm_mul_weight_le (b := 0) (show a + 0 ≤ (N : ℝ) by simpa using hN) L hB
    (le_max_left _ _) (le_max_right _ _) (s • z)
  have hweight : weight s a z = weight 1 a (s • z) := by
    rw [weight, weight, norm_smul, Real.norm_eq_abs, abs_of_pos hs, one_mul]
  rw [norm_scaledKernel, hweight, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
  simp only [neg_zero, weight, Real.rpow_zero, mul_one] at hb
  exact hb.trans (le_add_of_nonneg_right zero_le_one)

private theorem reproducing_estimate (d : ℕ) (a : ℝ) (ha : 2 * (d : ℝ) < a) (L : Schwartz d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (j : ℤ) (g : Euclidean d → ℂ),
      Continuous g → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
      g = conv (scaledKernel j L) g → ∀ x,
        peetre j a g x ≤ ENNReal.ofReal A * (centeredMax (fun z => Real.sqrt ‖g z‖) x) ^ 2 := by
  let b := a / 2
  have hab : a = 2 * b := by dsimp [b]; ring
  have hb : (d : ℝ) < b := by dsimp [b]; linarith
  have hb₀ : 0 ≤ b := (Nat.cast_nonneg d).trans hb.le
  have ha₀ : 0 ≤ a := by rw [hab]; positivity
  obtain ⟨D, hD, hdecay⟩ := scaledKernel_decay a L
  obtain ⟨T, hT, hmax⟩ := weighted_integral_le_maximal d b hb
  refine ⟨(D * T) ^ 2, by positivity, fun j g hg hgB hrep x => ?_⟩
  let s : ℝ := (2 : ℝ) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  let v := fun z => Real.sqrt ‖g z‖
  have hv : Continuous v := hg.norm.sqrt
  have hv₀ (z) : 0 ≤ v z := Real.sqrt_nonneg _
  let M := centeredMax v x
  let P := (peetre j a g x).toReal
  have hP₀ : 0 ≤ P := ENNReal.toReal_nonneg
  have hP := peetre_ne_top ha₀ hgB x (j := j)
  have hM : M ≠ ⊤ := by
    obtain ⟨B, hB⟩ := hgB
    exact centeredMax_ne_top (B := Real.sqrt B)
      (fun z => (abs_of_nonneg (hv₀ z)).trans_le (Real.sqrt_le_sqrt (hB z))) x
  let H : Euclidean d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (s ^ d * weight s (-b) (x - z)) * ‖v z‖ₑ
  have hJ : (∫⁻ z, H z ∂volume) ≤ ENNReal.ofReal T * M := hmax hs v hv.measurable x
  have hW (z : Euclidean d) : v z ≤ Real.sqrt P * weight s b (x - z) := by
    have hnorm : ‖g z‖ ≤ P * weight s a (x - z) := by
      have hz : x - (x - z) = z := by abel
      simpa only [hz] using norm_le_peetre_mul_weight hP (x - z)
    change Real.sqrt ‖g z‖ ≤ _
    apply (Real.sqrt_le_sqrt hnorm).trans_eq
    rw [hab, weight_square hs.le, Real.sqrt_mul hP₀, Real.sqrt_sq (weight_pos hs.le b _).le]
  have hpoint (y z : Euclidean d) :
      ‖scaledKernel j L (x - y - z) * g z‖ / weight s a y ≤
        (D * Real.sqrt P) * (s ^ d * weight s (-b) (x - z)) * v z := by
    let w := x - y - z
    have hw : y + w = x - z := by dsimp [w]; abel
    have hwy : 0 < weight s a y := weight_pos hs.le a y
    have hww : 0 < weight s a w := weight_pos hs.le a w
    have hwz : 0 < weight s b (x - z) := weight_pos hs.le b _
    have hweights : weight s a (x - z) ≤ weight s a y * weight s a w := by
      rw [← hw]
      exact weight_add_le hs.le ha₀ y w
    have hnorm : ‖g z‖ = v z * v z := (Real.mul_self_sqrt (norm_nonneg (g z))).symm
    apply (div_le_iff₀ hwy).2
    apply le_of_mul_le_mul_right _ (mul_pos hww hwz)
    change ‖scaledKernel j L w * g z‖ * (weight s a w * weight s b (x - z)) ≤ _
    rw [norm_mul, hnorm]
    calc
      _ = (‖scaledKernel j L w‖ * weight s a w) * (v z * weight s b (x - z)) * v z := by ring
      _ ≤ (s ^ d * D) * ((Real.sqrt P * weight s b (x - z)) * weight s b (x - z)) * v z := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hdecay j w) (mul_le_mul_of_nonneg_right (hW z) hwz.le)
            (mul_nonneg (hv₀ z) hwz.le) (by positivity)) (hv₀ z)
      _ = (s ^ d * D) * (Real.sqrt P * weight s a (x - z)) * v z := by
        rw [hab, weight_square hs.le, pow_two]
        ring
      _ ≤ (s ^ d * D) * (Real.sqrt P * (weight s a y * weight s a w)) * v z := by
        gcongr
      _ = (s ^ d * D) * (Real.sqrt P * (weight s a y * weight s a w)) * v z *
          (weight s (-b) (x - z) * weight s b (x - z)) := by
        rw [weight_neg_mul hs.le, mul_one]
      _ = _ := by ring
  have hpeetre : peetre j a g x ≤ ENNReal.ofReal (D * Real.sqrt P * T) * M := by
    refine iSup_le fun y => ?_
    change ENNReal.ofReal (‖g (x - y)‖ / weight s a y) ≤ _
    have hgy : g (x - y) = (∫ z, scaledKernel j L (x - y - z) * g z ∂volume) := by
      calc
        _ = conv (scaledKernel j L) g (x - y) := congrFun hrep _
        _ = _ := by
          change (∫ z, scaledKernel j L z * g (x - y - z) ∂volume) = _
          simpa only [Function.comp_apply, sub_sub_cancel] using
            (integral_sub_left_eq_self
              (fun z => scaledKernel j L (x - y - z) * g z) volume (x - y))
    let f : Euclidean d → ℂ := fun z =>
      (weight s a y)⁻¹ • (scaledKernel j L (x - y - z) * g z)
    have hf_eq (z) : ‖f z‖ = ‖scaledKernel j L (x - y - z) * g z‖ / weight s a y := by
      rw [show f z = _ from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (weight_pos hs.le a _).le), div_eq_mul_inv, mul_comm]
    calc
      _ = ‖∫ z, f z ∂volume‖ₑ := by
        rw [← ofReal_norm, show (∫ z, f z ∂volume) = (weight s a y)⁻¹ • g (x - y) from by
          rw [hgy]; exact integral_smul _ _]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (weight_pos hs.le a _).le),
          div_eq_mul_inv, mul_comm]
      _ ≤ (∫⁻ z, ‖f z‖ₑ ∂volume) := by exact enorm_integral_le_lintegral_enorm f
      _ ≤ (∫⁻ z, ENNReal.ofReal (D * Real.sqrt P) * H z ∂volume) := by
        apply lintegral_mono
        intro z
        change ‖f z‖ₑ ≤ ENNReal.ofReal (D * Real.sqrt P) * H z
        rw [← ofReal_norm, hf_eq, show H z =
          ENNReal.ofReal (s ^ d * weight s (-b) (x - z)) * ENNReal.ofReal (v z) from by
            dsimp only [H]
            rw [← ofReal_norm, Real.norm_of_nonneg (hv₀ z)]]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ D * Real.sqrt P),
          ← ENNReal.ofReal_mul (by have := weight_pos hs.le (-b) (x - z); positivity)]
        exact ENNReal.ofReal_le_ofReal (hpoint y z)
      _ = ENNReal.ofReal (D * Real.sqrt P) * (∫⁻ z, H z ∂volume) := by
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D * Real.sqrt P), mul_assoc]
        exact mul_le_mul_right hJ _
  have hconst : 0 ≤ D * Real.sqrt P * T := by positivity
  have hreal : P ≤ D * Real.sqrt P * T * M.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM) hpeetre
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst] using h
  have hsquare : P ≤ (D * T) ^ 2 * M.toReal ^ 2 := by
    by_cases hzero : P = 0
    · rw [hzero]; positivity
    · have hr : 0 < Real.sqrt P := Real.sqrt_pos.mpr (lt_of_le_of_ne hP₀ (Ne.symm hzero))
      have hcancel : Real.sqrt P * Real.sqrt P ≤ D * T * M.toReal * Real.sqrt P := by
        rw [Real.mul_self_sqrt hP₀]
        convert hreal using 1
        ring
      have hsqrt := le_of_mul_le_mul_right hcancel hr
      calc
        P = Real.sqrt P ^ 2 := (Real.sq_sqrt hP₀).symm
        _ ≤ (D * T * M.toReal) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt _
        _ = _ := by ring
  change peetre j a g x ≤ ENNReal.ofReal ((D * T) ^ 2) * M ^ 2
  rw [← ENNReal.ofReal_toReal hP, ← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsquare

theorem bandLimitedEstimate : Specs.FourierAN06.Scales.PeetreMaximal.bandLimitedEstimateType := by
  intro d hd a C ha hC
  obtain ⟨L, hL⟩ := scaled_representative hd hC
  obtain ⟨A, hA, hbound⟩ := reproducing_estimate d a ha L
  have ha₀ : 0 ≤ a := (by positivity : 0 ≤ 2 * (d : ℝ)).trans ha.le
  refine ⟨A, hA, fun j p _ g hg => ?_⟩
  obtain ⟨u, hue, hus, hub, hrep⟩ := hL j p g hg
  exact ⟨u, hue, hus, hub, fun x =>
    ⟨lt_top_iff_ne_top.2 (peetre_ne_top ha₀ hub x), hbound j u hus.continuous hub hrep x⟩⟩

end

end FourierAN06.Scales.PeetreMaximal

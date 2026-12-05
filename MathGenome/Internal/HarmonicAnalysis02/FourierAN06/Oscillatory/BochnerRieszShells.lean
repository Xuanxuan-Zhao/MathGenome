import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.BochnerRieszShells
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszKernel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereBound
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

open MeasureTheory Set Metric Filter
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace Topology

namespace FourierAN06.Oscillatory

open BochnerRieszSpec (Space)
open BochnerRieszShellSpec

noncomputable section

def bochnerRieszLowSymbol : SymbolType := lowSymbol
def bochnerRieszHighSymbol : SymbolType := highSymbol
def bochnerRieszHighKernel : SymbolType := highKernel
def bochnerRieszShellKernel : ShellKernelType := shellKernel

open private integrable_multiplier from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszKernel

private theorem lowCutoff_eq_one {n : ℕ} {x : Space n} (hx : ‖x‖ ≤ 1 / 2) :
    lowCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 16)).2
  nlinarith [norm_nonneg x]

private theorem lowCutoff_eq_zero {n : ℕ} {x : Space n} (hx : 3 / 4 ≤ ‖x‖) :
    lowCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  nlinarith [norm_nonneg x]

private theorem lowSymbol_eq_zero {n : ℕ} (δ : ℝ) {ξ : Space n} (h : 3 / 4 ≤ ‖ξ‖) :
    lowSymbol δ ξ = 0 := by
  simp [lowSymbol, lowCutoff_eq_zero h]

private theorem lowSymbol_compact (n : ℕ) (δ : ℝ) :
    HasCompactSupport (lowSymbol (n := n) δ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) (3 / 4))
  intro ξ hξ
  by_contra h
  apply hξ
  rw [mem_closedBall, dist_zero_right, not_le] at h
  exact lowSymbol_eq_zero δ h.le

private theorem lowSymbol_smooth (n : ℕ) (δ : ℝ) :
    ContDiff ℝ ∞ (lowSymbol (n := n) δ) := by
  have hnorm : ContDiff ℝ ∞ (fun x : Space n => ‖x‖ ^ (2 : ℕ)) := contDiff_norm_sq ℝ
  have hcut : ContDiff ℝ ∞ (lowCutoff (n := n)) := by
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub hnorm).div_const (5 / 16))
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1
  · have hbase : ContDiff ℝ ∞ (fun y : Space n => 1 - ‖y‖ ^ (2 : ℕ)) :=
      contDiff_const.sub hnorm
    have hd : ContDiffAt ℝ ∞ (fun y : Space n => (1 - ‖y‖ ^ (2 : ℕ)) ^ δ) x :=
      by
        have hd₀ : ContDiffAt ℝ ∞ (fun t : ℝ => t ^ δ) (1 - ‖x‖ ^ (2 : ℕ)) :=
          Real.contDiffAt_rpow_const_of_ne (by nlinarith [norm_nonneg x])
        exact hd₀.comp x hbase.contDiffAt
    refine (Complex.ofRealCLM.contDiff.contDiffAt.comp x hcut.contDiffAt |>.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x hd)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with y hy
    simp [lowSymbol, BochnerRieszSpec.multiplier, hy]
  · have hx' : 3 / 4 < ‖x‖ := lt_of_lt_of_le (by norm_num) (not_lt.mp hx)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hx'] with y hy
    exact lowSymbol_eq_zero δ hy.le

private theorem highSymbol_radial (n : ℕ) (δ : ℝ) : (highSymbol (n := n) δ).IsRadial := by
  intro x y h
  simp [highSymbol, lowSymbol, lowCutoff, BochnerRieszSpec.multiplier, h]

private theorem highSymbol_eq_zero {n : ℕ} (δ : ℝ) {ξ : Space n}
    (hξ : ‖ξ‖ ≤ 1 / 2 ∨ 1 ≤ ‖ξ‖) : highSymbol δ ξ = 0 := by
  rcases hξ with h | h
  · simp [highSymbol, lowSymbol, lowCutoff_eq_one h]
  · simp [highSymbol, lowSymbol, BochnerRieszSpec.multiplier, not_lt.mpr h]

private def lowSchwartz (n : ℕ) (δ : ℝ) : SchwartzMap (Space n) ℂ :=
  (lowSymbol_compact n δ).toSchwartzMap (lowSymbol_smooth n δ)

theorem bochnerRiesz_frequencySplit : BochnerRieszShellSpec.frequencySplit := by
  intro n _ δ _
  refine ⟨lowSymbol_smooth n δ, lowSymbol_compact n δ, ⟨𝓕⁻ (lowSchwartz n δ), ?_⟩,
    highSymbol_radial n δ, fun _ h => highSymbol_eq_zero δ (h.imp LT.lt.le LT.lt.le)⟩
  intro x
  rw [SchwartzMap.fourierInv_coe]
  rfl

private theorem highSymbol_integrable (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Integrable (highSymbol (n := n) δ) :=
  (integrable_multiplier n hδ).sub (lowSchwartz n δ).integrable

private theorem highKernel_smooth (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ContDiff ℝ ∞ (highKernel (n := n) δ) := by
  have hi := highSymbol_integrable n hδ
  have hm (k : ℕ) : Integrable (fun x : Space n => ‖x‖ ^ k * ‖highSymbol δ x‖) := by
    apply hi.norm.mono' ((measurable_norm.pow_const _).aestronglyMeasurable.mul hi.norm.aestronglyMeasurable)
    filter_upwards with x
    change ‖‖x‖ ^ k * ‖highSymbol δ x‖‖ ≤ ‖highSymbol δ x‖
    by_cases hx : 1 ≤ ‖x‖
    · simp [highSymbol_eq_zero δ (Or.inr hx)]
    · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg x) k) (norm_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (le_of_not_ge hx))
  change ContDiff ℝ ∞ (fun x : Space n => 𝓕⁻ (highSymbol δ) x)
  simp only [Real.fourierInv_eq_fourier_neg]
  exact (Real.contDiff_fourier (N := ⊤) (fun k _ => hm k)).comp (contDiff_id.neg)

private theorem highKernel_radial (n : ℕ) (δ : ℝ) : (highKernel (n := n) δ).IsRadial := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro A
  have hA : highSymbol δ ∘ A = highSymbol δ := funext fun x =>
    highSymbol_radial n δ (A.norm_map x)
  funext x
  change 𝓕⁻ (highSymbol δ) (A x) = _
  rw [← Real.fourierInv_comp_linearIsometry, hA]
  rfl

private theorem highKernel_sub (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (x : Space n) :
    highKernel δ x = BochnerRieszSpec.kernel δ x - (𝓕⁻ (lowSchwartz n δ)) x := by
  simp only [highKernel, BochnerRieszSpec.kernel, Real.fourierInv_eq, highSymbol,
    SchwartzMap.fourierInv_coe, smul_sub]
  rw [integral_sub]
  · rfl
  · simpa only [inner_neg_right, neg_neg] using
      (Real.fourierIntegral_convergent_iff (-x)).2 (integrable_multiplier n hδ)
  · have hi : Integrable (lowSymbol (n := n) δ) (volume : Measure (Space n)) :=
      (lowSchwartz n δ).integrable
    simpa only [inner_neg_right, neg_neg] using
      (Real.fourierIntegral_convergent_iff (-x)).2 hi

private theorem schwartz_decay_add_one {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-s) := by
  let N := ⌈s⌉₊
  obtain ⟨C₀, h₀, hC₀⟩ := f.decay 0 0
  obtain ⟨C₁, h₁, hC₁⟩ := f.decay N 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hC₀
  simp only [norm_iteratedFDeriv_zero] at hC₁
  refine ⟨2 ^ s * (C₀ + C₁), by positivity, fun x => ?_⟩
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
  by_cases h : ‖x‖ ≤ 1
  · have hpow : (1 + ‖x‖) ^ s ≤ 2 ^ s :=
      Real.rpow_le_rpow hx.le (by linarith) hs
    exact (mul_le_mul (hC₀ x) hpow (Real.rpow_nonneg hx.le _) h₀.le).trans (by
      rw [mul_comm C₀]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · have hr : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge h)
    have hpow : (1 + ‖x‖) ^ s ≤ 2 ^ s * ‖x‖ ^ N := by
      calc
        _ ≤ (2 * ‖x‖) ^ s := Real.rpow_le_rpow hx.le (by linarith) hs
        _ = 2 ^ s * ‖x‖ ^ s := Real.mul_rpow (by norm_num) (norm_nonneg _)
        _ ≤ _ := by
          gcongr
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hr (Nat.le_ceil s)
    calc
      _ ≤ ‖f x‖ * (2 ^ s * ‖x‖ ^ N) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ s * (‖x‖ ^ N * ‖f x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hC₁ x).trans (by linarith)) (by positivity)

private theorem highKernel_decay (n : ℕ) (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space n,
      ‖highKernel δ x‖ ≤ C * (1 + ‖x‖) ^ (-(δ + ((n : ℝ) + 1) / 2)) := by
  obtain ⟨C, hC, hd⟩ := (bochnerRieszKernel_sizeAndOscillation n hn δ hδ).2.2.2
  let s := δ + ((n : ℝ) + 1) / 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  obtain ⟨D, hD, hd'⟩ := schwartz_decay_add_one (𝓕⁻ (lowSchwartz n δ)) hs
  refine ⟨C + D, by positivity, fun x => ?_⟩
  rw [highKernel_sub n hδ]
  have he : -(δ + ((n : ℝ) - 1) / 2) - 1 = -s := by dsimp [s]; ring
  have hd₁ := hd x
  rw [he] at hd₁
  exact (norm_sub_le _ _).trans
    (((add_le_add hd₁ (hd' x))).trans_eq (by rw [add_mul]))

private theorem shellCutoff_support {n : ℕ} {ψ : Space n → ℂ} {a b R : ℝ}
    (hψ : ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0) (hR : 0 < R) :
    Function.support (fun x : Space n => ψ (R⁻¹ • x)) ⊆ closedBall 0 (b * R) := by
  intro x hx
  by_contra hn
  rw [mem_closedBall, dist_zero_right, not_le] at hn
  apply hx
  apply hψ
  right
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul]
  exact (lt_div_iff₀ hR).2 hn

private theorem shellKernel_support {n : ℕ} {ψ : Space n → ℂ} {a b : ℝ}
    (hψ : ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0) (δ : ℝ) (j : ℕ) :
    Function.support (shellKernel δ ψ j) ⊆ closedBall 0 (b * (2 : ℝ) ^ j) :=
  (Function.support_mul_subset_left _ _).trans (shellCutoff_support hψ (by positivity))

private theorem shellKernel_smooth {n : ℕ} {ψ : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    ContDiff ℝ ∞ (shellKernel δ ψ j) :=
  by
  have hd : ContDiff ℝ ∞ (fun x : Space n => ((2 : ℝ) ^ j)⁻¹ • x) :=
    contDiff_const_smul _
  exact (hψ.comp hd).mul (highKernel_smooth n hδ)

private def shellSchwartz {n : ℕ} {ψ : Space n → ℂ} {a b : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hz : ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) : SchwartzMap (Space n) ℂ :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (shellKernel_support hz δ j)).toSchwartzMap (shellKernel_smooth hψ hδ j)

private def dilateSchwartz {n : ℕ} (f : SchwartzMap (Space n) ℂ) {t : ℝ}
    (ht : t ≠ 0) : SchwartzMap (Space n) ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ (Space n) t ht).toContinuousLinearEquiv) f

private theorem fourier_dilate {n : ℕ} (f : Space n → ℂ) {t : ℝ} (ht : 0 < t)
    (ξ : Space n) :
    𝓕 (fun x : Space n => f (t • x)) ξ =
      (((t ^ n)⁻¹ : ℝ) : ℂ) * 𝓕 f (t⁻¹ • ξ) := by
  have hi (x : Space n) : inner ℝ (t • x) (t⁻¹ • ξ) = inner ℝ x ξ := by
    rw [real_inner_smul_left, inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  simp only [Real.fourier_eq]
  calc
    _ = ∫ x : Space n, 𝐞 (-inner ℝ (t • x) (t⁻¹ • ξ)) • f (t • x) := by
      simp only [hi]
    _ = _ := by
      rw [Measure.integral_comp_smul_of_nonneg volume
        (fun x : Space n => 𝐞 (-inner ℝ x (t⁻¹ • ξ)) • f x) t (hR := ht.le)]
      simp [Complex.real_smul]

private theorem fourier_shellKernel_eq_convolve {n : ℕ} {ψ : Space n → ℂ}
    {a b : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hz : ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (j : ℕ) :
    𝓕 (shellKernel δ ψ j) =
      convolve (highSymbol δ) (𝓕 (fun x : Space n => ψ (((2 : ℝ) ^ j)⁻¹ • x))) := by
  have hd : ContDiff ℝ ∞ (fun x : Space n => ((2 : ℝ) ^ j)⁻¹ • x) :=
    contDiff_const_smul _
  let f : SchwartzMap (Space n) ℂ :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (shellCutoff_support hz (R := (2 : ℝ) ^ j) (by positivity))).toSchwartzMap
        (hψ.comp hd)
  let g := (𝓕 f : SchwartzMap (Space n) ℂ)
  have hg : (g : Space n → ℂ) = 𝓕 (fun x : Space n => ψ (((2 : ℝ) ^ j)⁻¹ • x)) :=
    SchwartzMap.fourier_coe f
  have hi := highSymbol_integrable n hδ
  obtain ⟨B, _, hB⟩ := g.decay 0 0
  have hb : BddAbove (range fun x => ‖g x‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa using hB x
  have hc : Continuous (convolve (highSymbol δ) g) :=
    hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hi g.continuous
  have hconvi : Integrable (convolve (highSymbol δ) g) :=
    hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) g.integrable
  have he : 𝓕⁻ (convolve (highSymbol δ) g) = shellKernel δ ψ j := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, convolve,
      Real.fourier_mul_convolution_eq hi g.integrable, ← Real.fourierInv_eq_fourier_neg,
      ← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe, show 𝓕⁻ g = f by simp [g]]
    change highKernel δ x * ψ (((2 : ℝ) ^ j)⁻¹ • x) = _
    exact mul_comm _ _
  rw [← hg, ← he]
  funext x
  apply congrFun (hc.fourier_fourierInv_eq hconvi _) x
  have hneg : 𝓕 (convolve (highSymbol δ) g) = fun x => shellKernel δ ψ j (-x) := by
    funext x
    rw [← he, Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [hneg]
  exact memLp_one_iff_integrable.mp (((shellSchwartz hψ hz hδ j).memLp 1 volume).comp_measurePreserving
    (LinearIsometryEquiv.neg ℝ (E := Space n)).measurePreserving)

private def cutoffSchwartz {n : ℕ} {ψ : Space n → ℂ} {a b : ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hz : ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0) :
    SchwartzMap (Space n) ℂ := by
  have hc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) b)
    intro x hx
    by_contra h
    rw [mem_closedBall, dist_zero_right, not_le] at h
    exact hx (hz x (Or.inr h))
  exact hc.toSchwartzMap hs

private theorem shellKernel_L2 {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {ψ : Space n → ℂ} (hs : ContDiff ℝ ∞ ψ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hz : ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      eLpNorm (shellKernel δ ψ j) 2 volume ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (-δ - 1 / 2)) := by
  let f := cutoffSchwartz hs hz
  obtain ⟨B, hB, hψB⟩ := f.decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hψB
  obtain ⟨D, hD, hdec⟩ := highKernel_decay n hn hδ
  let V := (volume : Measure (Space n)) (ball 0 1)
  let s := δ + ((n : ℝ) + 1) / 2
  let A := B * (D * a ^ (-s))
  let C := b ^ ((n : ℝ) / 2) * V.toReal ^ (1 / 2 : ℝ) * A
  have hb := ha.trans_le hab
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, by dsimp [C]; positivity, fun j => ?_⟩
  let R : ℝ := 2 ^ j
  have hR : 0 < R := by dsimp [R]; positivity
  let k := shellKernel δ ψ j
  have hk := (shellKernel_smooth hs hδ j).continuous.aestronglyMeasurable (μ := volume)
  have hsupp : Function.support k ⊆ closedBall 0 (b * R) := shellKernel_support hz δ j
  have hpoint (x : Space n) : ‖k x‖ ≤ A * R ^ (-s) := by
    by_cases h : ‖R⁻¹ • x‖ < a
    · have he : k x = 0 := by
        change ψ (R⁻¹ • x) * highKernel δ x = 0
        rw [hz _ (Or.inl h), zero_mul]
      rw [he, norm_zero]
      positivity
    · have hax : a * R ≤ ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le),
          ← div_eq_inv_mul] at h
        exact (le_div_iff₀ hR).1 (not_lt.mp h)
      have hpow : (1 + ‖x‖) ^ (-s) ≤ (a * R) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos ha hR) (by linarith) (neg_nonpos.mpr hs₀)
      change ‖ψ (R⁻¹ • x) * highKernel δ x‖ ≤ A * R ^ (-s)
      rw [norm_mul]
      calc
        _ ≤ B * (D * (a * R) ^ (-s)) :=
          mul_le_mul (hψB _) ((hdec x).trans (mul_le_mul_of_nonneg_left hpow hD))
            (norm_nonneg _) hB.le
        _ = _ := by rw [Real.mul_rpow ha.le hR.le]; dsimp [A]; ring
  have hV : V < ⊤ := measure_ball_lt_top
  rw [← eLpNorm_restrict_eq_of_support_subset hk hsupp]
  refine (eLpNorm_le_of_ae_bound hk.restrict (.of_forall hpoint)).trans_eq ?_
  rw [Measure.restrict_apply_univ,
    Measure.addHaar_closedBall volume _ (mul_nonneg hb.le hR.le)]
  norm_num [finrank_euclideanSpace]
  change
    (ENNReal.ofReal ((b * R) ^ n) * V) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (A * R ^ (-s)) = ENNReal.ofReal (C * R ^ (-δ - 1 / 2))
  rw [← ENNReal.ofReal_toReal hV.ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hb.le hR.le]
  have hExp : ((n : ℝ) * (1 / 2)) + -s = -δ - 1 / 2 := by dsimp [s]; ring
  rw [show (n : ℝ) * (1 / 2) = (n : ℝ) / 2 by ring]
  rw [← show (n : ℝ) / 2 + -s = -δ - 1 / 2 by linarith [hExp],
    Real.rpow_add hR]
  dsimp [C]
  ring

private theorem shellKernel_fourier_inner {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {ψ : Space n → ℂ} (hs : ContDiff ℝ ∞ ψ) {a b : ℝ}
    (hz : ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (ξ : Space n), ‖ξ‖ ≤ 1 / 4 →
      ‖𝓕 (shellKernel δ ψ j) ξ‖ ≤ C * ((2 : ℝ) ^ j) ^ (-M) := by
  let ψs := cutoffSchwartz hs hz
  let m := highSymbol (n := n) δ
  have hm : Integrable m := highSymbol_integrable n hδ
  let N := M + (n : ℝ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨B, hB, hdec⟩ := schwartz_decay_add_one (𝓕 ψs) hN
  let A := B * (1 / 4 : ℝ) ^ (-N)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * (∫ y, ‖m y‖), mul_nonneg hA (integral_nonneg fun _ => norm_nonneg _),
    fun j ξ hξ => ?_⟩
  let R : ℝ := 2 ^ j
  have hR : 0 < R := by dsimp [R]; positivity
  have hscaled (z : Space n) :
      𝓕 (fun x : Space n => ψ (R⁻¹ • x)) z = ((R ^ n : ℝ) : ℂ) * 𝓕 ψ (R • z) := by
    rw [fourier_dilate ψ (inv_pos.mpr hR), inv_inv, inv_pow, inv_inv]
  rw [fourier_shellKernel_eq_convolve hs hz hδ j, convolve]
  change ‖∫ y, m y * 𝓕 (fun x : Space n => ψ (R⁻¹ • x)) (ξ - y)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt (y : Space n) :
      ‖m y * 𝓕 (fun x : Space n => ψ (R⁻¹ • x)) (ξ - y)‖ ≤
        (A * R ^ (-M)) * ‖m y‖ := by
    by_cases hy : ‖y‖ ≤ 1 / 2
    · simp [m, highSymbol_eq_zero δ (Or.inl hy)]
    have hsep : 1 / 4 ≤ ‖ξ - y‖ := by
      have ht := norm_sub_norm_le y ξ
      rw [norm_sub_rev] at ht
      linarith
    have hpow : (1 + ‖R • (ξ - y)‖) ^ (-N) ≤ (1 / 4 * R) ^ (-N) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hN)
      rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm (1 / 4 : ℝ) R]
      exact (mul_le_mul_of_nonneg_left hsep hR.le).trans (by linarith)
    have hdec' := hdec (R • (ξ - y))
    rw [SchwartzMap.fourier_coe] at hdec'
    change ‖𝓕 ψ (R • (ξ - y))‖ ≤ _ at hdec'
    rw [hscaled, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR.le _)]
    calc
      _ ≤ ‖m y‖ * (R ^ n * (B * (1 / 4 * R) ^ (-N))) := by
        gcongr
        exact hdec'.trans (mul_le_mul_of_nonneg_left hpow hB)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) hR.le, ← Real.rpow_natCast]
        dsimp [A]
        rw [Real.rpow_neg hR.le]
        have he : (n : ℝ) - N = -M := by dsimp [N]; ring
        rw [← he, Real.rpow_sub hR]
        ring
  have hfi : Integrable (fun y => ‖m y * 𝓕 (fun x : Space n => ψ (R⁻¹ • x)) (ξ - y)‖) := by
    have hc : Continuous (𝓕 (fun x : Space n => ψ (R⁻¹ • x))) := by
      have he : (fun x : Space n => ψ (R⁻¹ • x)) =
          (dilateSchwartz ψs (inv_ne_zero hR.ne') : Space n → ℂ) := rfl
      rw [he, ← SchwartzMap.fourier_coe]
      exact (𝓕 (dilateSchwartz ψs (inv_ne_zero hR.ne'))).continuous
    apply (hm.norm.const_mul (A * R ^ (-M))).mono'
      ((hm.aestronglyMeasurable.mul (hc.comp (by fun_prop)).aestronglyMeasurable).norm)
    exact .of_forall fun y => by
      change ‖‖m y * 𝓕 (fun x : Space n => ψ (R⁻¹ • x)) (ξ - y)‖‖ ≤ _
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpt y
  calc
    _ ≤ ∫ y, (A * R ^ (-M)) * ‖m y‖ :=
      integral_mono hfi (hm.norm.const_mul _) hpt
    _ = _ := by rw [integral_const_mul]; ring

private theorem eLpNorm_dilate {n : ℕ} (f : SchwartzMap (Space n) ℂ) {t p : ℝ}
    (ht : 0 < t) (hp : 0 < p) :
    eLpNorm (dilateSchwartz f ht.ne') (ENNReal.ofReal p) volume =
      ENNReal.ofReal (t ^ (-(n : ℝ) / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  let μ : Measure (Space n) := volume
  have htmap := Measure.map_addHaar_smul μ ht.ne'
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le n))] at htmap
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  change eLpNorm ((f : Space n → ℂ) ∘ (fun x => t • x)) (ENNReal.ofReal p) μ = _
  have htmeas : Measurable (fun x : Space n => t • x) := measurable_id.const_smul t
  rw [← eLpNorm_map_measure (f.continuous.aestronglyMeasurable)
    htmeas.aemeasurable, htmap,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hn ENNReal.ofReal_ne_top]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.inv_rpow (pow_nonneg ht.le n),
    ← Real.rpow_neg (pow_nonneg ht.le n),
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 2
  ring

private abbrev Sphere (n : ℕ) := sphere (0 : Space n) 1

private abbrev sphereVolume (n : ℕ) : Measure (Sphere n) :=
  (volume : Measure (Space n)).toSphere

private theorem restriction_dilate {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (hpMax : p ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : SchwartzMap (Space n) ℂ) {r : ℝ}, 0 < r →
      eLpNorm (fun w : Sphere n => 𝓕 (f : Space n → ℂ) (r • w.val)) 2 (sphereVolume n) ≤
        ENNReal.ofReal (C * r ^ ((n : ℝ) * (1 / p - 1))) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨C, hC, hRestr⟩ := AN06.Restriction.SphereBound.restriction_bound n hn
    (ENNReal.ofReal p) hp₁ (ENNReal.ofReal_le_ofReal hpMax)
  refine ⟨C, hC, fun f r hr => ?_⟩
  let g := dilateSchwartz f (inv_pos.mpr hr).ne'
  let F := fun w : Sphere n => 𝓕 (g : Space n → ℂ) w.val
  let Fr := fun w : Sphere n => 𝓕 (f : Space n → ℂ) (r • w.val)
  have hscaled : F = (↑(r ^ n : ℝ) : ℂ) • Fr := by
    funext w
    change 𝓕 (fun x : Space n => f (r⁻¹ • x)) w.val = _
    rw [fourier_dilate _ (inv_pos.mpr hr), inv_pow, inv_inv, inv_inv]
    rfl
  obtain ⟨hm, hR⟩ := hRestr g
  change MemLp F 2 (sphereVolume n) at hm
  change (eLpNorm F 2 (sphereVolume n)).toReal ≤
    C * (eLpNorm g (ENNReal.ofReal p) volume).toReal at hR
  have hR' : eLpNorm F 2 (sphereVolume n) ≤
      ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
    apply (ENNReal.toReal_le_toReal hm.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.memLp _ _).eLpNorm_ne_top)).1
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using hR
  rw [hscaled, eLpNorm_const_smul, eLpNorm_dilate f (inv_pos.mpr hr) hp₀,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr.le n),
    Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at hR'
  have hcoef : ENNReal.ofReal (r ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
  change eLpNorm Fr 2 (sphereVolume n) ≤ _
  apply (ENNReal.mul_le_mul_iff_right hcoef ENNReal.ofReal_ne_top).mp
  refine hR'.trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le n), ← Real.rpow_natCast]
  congr 2
  rw [mul_left_comm, ← Real.rpow_add hr]
  congr 2
  ring

private theorem lintegral_polar {n : ℕ} (hn : 2 ≤ n) {A : Space n → ℝ≥0∞}
    (hA : Measurable A) :
    ∫⁻ ξ, A ξ =
      ∫⁻ r : Ioi (0 : ℝ), ∫⁻ w : Sphere n, A (r.val • w.val)
        ∂sphereVolume n ∂Measure.volumeIoiPow (n - 1) := by
  let E := Space n
  let μ : Measure E := volume
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Z : Set E := ({0} : Set E)ᶜ
  let e := homeomorphUnitSphereProd E
  let B : Sphere n × Ioi (0 : ℝ) → ℝ≥0∞ := fun z => A (z.2.val • z.1.val)
  have hB : Measurable B := hA.comp (by fun_prop)
  have hvol : μ.restrict ({0} : Set E)ᶜ = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ x ∂μ, x ∉ ({0} : Set E)
    exact ae_iff.mpr (by simp)
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  calc
    (∫⁻ x, A x ∂μ) = ∫⁻ x in ({0} : Set E)ᶜ, A x ∂μ := by rw [hvol]
    _ = ∫⁻ x : Z, A x.val ∂μ.comap Subtype.val :=
      (lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl A).symm
    _ = ∫⁻ x : Z, B (e x) ∂μ.comap Subtype.val := by
      apply lintegral_congr
      intro x
      change A x.val = A ((e x).2.val • (e x).1.val)
      simpa only [homeomorphUnitSphereProd_symm_apply_coe, e] using
        congrArg (fun z : Z => A z.val) (e.symm_apply_apply x).symm
    _ = _ := (hmp.lintegral_comp hB).trans (lintegral_prod_symm' B hB)

private theorem sq_eLpNorm_eq_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using
    eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf

private theorem schwartz_fourier_eLpNorm_two {n : ℕ} (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (𝓕 f : SchwartzMap (Space n) ℂ) 2 volume = eLpNorm f 2 volume := by
  apply (ENNReal.toReal_eq_toReal_iff' ((𝓕 f).memLp 2 volume).eLpNorm_ne_top
    (f.memLp 2 volume).eLpNorm_ne_top).mp
  simpa only [SchwartzMap.norm_toLp] using SchwartzMap.norm_fourier_toL2_eq f

private theorem shellKernel_radial {n : ℕ} {ψ : Space n → ℂ} (hψ : ψ.IsRadial)
    (δ : ℝ) (j : ℕ) : (shellKernel δ ψ j).IsRadial := by
  intro x y hxy
  have he : ψ (((2 : ℝ) ^ j)⁻¹ • x) = ψ (((2 : ℝ) ^ j)⁻¹ • y) :=
    hψ (by
      change ‖((2 : ℝ) ^ j)⁻¹ • x‖ = ‖((2 : ℝ) ^ j)⁻¹ • y‖
      change ‖x‖ = ‖y‖ at hxy
      rw [norm_smul, norm_smul, hxy])
  simp only [shellKernel, he, highKernel_radial n δ hxy]

private theorem fourier_radial {n : ℕ} {f : Space n → ℂ} (hf : f.IsRadial) :
    (𝓕 f).IsRadial := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro A
  have he : f ∘ A = f := funext fun x => hf (A.norm_map x)
  funext x
  change 𝓕 f (A x) = _
  rw [← Real.fourier_comp_linearIsometry, he]

set_option maxHeartbeats 650000 in
private theorem restriction_weighted {n : ℕ} (hn : 2 ≤ n) {p s C : ℝ} (hC : 0 ≤ C)
    (hRestr : ∀ (f : SchwartzMap (Space n) ℂ) {r : ℝ}, 0 < r →
      eLpNorm (fun w : Sphere n => 𝓕 (f : Space n → ℂ) (r • w.val)) 2
        (sphereVolume n) ≤ ENNReal.ofReal (C * r ^ s) *
          eLpNorm f (ENNReal.ofReal p) volume)
    (k f : SchwartzMap (Space n) ℂ) (hk : (k : Space n → ℂ).IsRadial) :
    let T := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f
    let W := ∫⁻ ξ : Space n, ‖(𝓕 k) ξ‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (‖ξ‖ ^ (2 * s))
    (sphereVolume n) univ * eLpNorm T 2 volume ^ (2 : ℕ) ≤
      (ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) ^ (2 : ℕ) * W := by
  let T := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f
  let σ := sphereVolume n
  let : IsFiniteMeasure σ := inferInstanceAs (IsFiniteMeasure (sphereVolume n))
  let P := eLpNorm f (ENNReal.ofReal p) volume
  let F := (𝓕 f : SchwartzMap (Space n) ℂ)
  let K := (𝓕 k : SchwartzMap (Space n) ℂ)
  let L := fun x : Space n => ‖K x * F x‖ₑ ^ (2 : ℕ)
  let A := fun x : Space n => ‖K x‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (‖x‖ ^ (2 * s))
  have hL : Measurable L := (K.continuous.mul F.continuous).measurable.enorm.pow_const _
  have hA : Measurable A := by
    exact (K.continuous.measurable.enorm.pow_const _).mul
      ((measurable_norm.pow_const _).ennreal_ofReal)
  have hT (x : Space n) : (𝓕 T) x = K x * F x := by
    simp [T, K, F, SchwartzMap.fourier_convolution]
  have hK : (K : Space n → ℂ).IsRadial := by
    rw [show (K : Space n → ℂ) = 𝓕 (k : Space n → ℂ) from SchwartzMap.fourier_coe k]
    exact fourier_radial hk
  change σ univ * eLpNorm T 2 volume ^ (2 : ℕ) ≤
    (ENNReal.ofReal C * P) ^ (2 : ℕ) * ∫⁻ x, A x
  rw [← schwartz_fourier_eLpNorm_two T, sq_eLpNorm_eq_lintegral (𝓕 T).continuous.aestronglyMeasurable]
  simp only [hT]
  change σ univ * (∫⁻ x, L x) ≤ (ENNReal.ofReal C * P) ^ (2 : ℕ) * ∫⁻ x, A x
  rw [lintegral_polar hn hL, lintegral_polar hn hA]
  have hLm : Measurable (fun r : Ioi (0 : ℝ) => ∫⁻ w : Sphere n, L (r.val • w.val) ∂σ) :=
    Measurable.lintegral_prod_right' (f := fun z : Ioi (0 : ℝ) × Sphere n =>
      L (z.1.val • z.2.val)) (hL.comp (by fun_prop))
  have hAm : Measurable (fun r : Ioi (0 : ℝ) => ∫⁻ w : Sphere n, A (r.val • w.val) ∂σ) :=
    Measurable.lintegral_prod_right' (f := fun z : Ioi (0 : ℝ) × Sphere n =>
      A (z.1.val • z.2.val)) (hA.comp (by fun_prop))
  rw [← lintegral_const_mul _ hLm, ← lintegral_const_mul _ hAm]
  apply lintegral_mono
  intro r
  let V := fun w : Sphere n => F (r.val • w.val)
  let Q := ENNReal.ofReal (r.val ^ s)
  let e := BochnerRieszSpec.firstAxis (show 0 < n by omega)
  have he : ‖e‖ = 1 := by simp [e, BochnerRieszSpec.firstAxis]
  have S (w : Sphere n) : ‖r.val • w.val‖ = r.val := by
    rw [norm_smul, Real.norm_of_nonneg r.prop.le, mem_sphere_zero_iff_norm.mp w.prop, mul_one]
  have E (w : Sphere n) : K (r.val • w.val) = K (r.val • e) := by
    apply hK
    simp [S w, he, norm_smul, Real.norm_of_nonneg r.prop.le]
  let U := ‖K (r.val • e)‖ₑ ^ (2 : ℕ)
  have hVr : eLpNorm V 2 σ ≤ ENNReal.ofReal C * Q * P := by
    rw [← ENNReal.ofReal_mul hC]
    have hF : (F : Space n → ℂ) = 𝓕 (f : Space n → ℂ) := SchwartzMap.fourier_coe f
    dsimp only [V]
    rw [hF]
    exact hRestr f r.prop
  have hVm : Continuous V := F.continuous.comp
    (show Continuous (fun w : Sphere n => r.val • w.val) from by fun_prop)
  have hL' : ∫⁻ w : Sphere n, L (r.val • w.val) ∂σ =
      U * eLpNorm V 2 σ ^ (2 : ℕ) := by
    simp only [L, enorm_mul, E, mul_pow]
    change (∫⁻ w : Sphere n, U * ‖V w‖ₑ ^ (2 : ℕ) ∂σ) = _
    rw [lintegral_const_mul _ (hVm.measurable.enorm.pow_const _),
      ← sq_eLpNorm_eq_lintegral hVm.aestronglyMeasurable]
  have hA' : ∫⁻ w : Sphere n, A (r.val • w.val) ∂σ = (U * Q ^ (2 : ℕ)) * σ univ := by
    simp only [A, E, S, lintegral_const]
    congr 2
    dsimp [Q]
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg r.prop.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul r.prop.le]
    norm_num [mul_comm]
  dsimp only
  rw [hL', hA']
  calc
    _ ≤ σ univ * (U * (ENNReal.ofReal C * Q * P) ^ (2 : ℕ)) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow]
      simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem shellKernel_weighted {n : ℕ} (hn : 2 ≤ n) {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs₀ : s ≤ 0) (hsn : -(2 * s) < (n : ℝ))
    {ψ : Space n → ℂ} (hψ : IsShellCutoff ψ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j,
      ∫⁻ ξ : Space n, ‖𝓕 (shellKernel δ ψ j) ξ‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (‖ξ‖ ^ (2 * s))
        ≤ B * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-δ - 1 / 2)) ^ (2 : ℕ) := by
  obtain ⟨hs, hr, a, b, ha, hab, hz⟩ := hψ
  obtain ⟨D, hD, hsp⟩ := shellKernel_L2 hn hδ hs ha hab hz
  obtain ⟨F, hF, hfr⟩ := shellKernel_fourier_inner hδ hs hz (δ + 1 / 2) (by positivity)
  let V := ball (0 : Space n) (1 / 4)
  let w : Space n → ℝ := fun x => ‖x‖ ^ (2 * s)
  let W : Space n → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  have hw : Measurable w := measurable_norm.pow_const _
  have hW : Measurable W := hw.ennreal_ofReal
  have hI : IntegrableOn w V volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -(2 * s)) ?_ ?_ ?_ ?_
    · simpa using (show 1 ≤ n by omega)
    · simpa only [finrank_euclideanSpace_fin] using hsn
    · exact .of_forall fun x => by simp [w, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    · exact hw.aestronglyMeasurable
  let J := ∫⁻ ξ in V, W ξ
  let U := ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * s))
  have hJ : J ≠ ⊤ := by
    change (∫⁻ ξ in V, ENNReal.ofReal (w ξ)) ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun x =>
      Real.rpow_nonneg (norm_nonneg x) _)]
    exact ENNReal.ofReal_ne_top
  let B := ENNReal.ofReal F ^ (2 : ℕ) * J + U * ENNReal.ofReal D ^ (2 : ℕ)
  have hB : B ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hJ,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)⟩
  refine ⟨B, hB, fun j => ?_⟩
  let R : ℝ := 2 ^ j
  let ρ := ENNReal.ofReal (R ^ (-δ - 1 / 2))
  let κ := 𝓕 (shellKernel δ ψ j)
  let A := fun x : Space n => ‖κ x‖ₑ ^ (2 : ℕ)
  have hκ : κ = ((𝓕 (shellSchwartz hs hz hδ j) : SchwartzMap (Space n) ℂ) : Space n → ℂ) :=
    (SchwartzMap.fourier_coe (shellSchwartz hs hz hδ j)).symm
  have hAm : Measurable A := by
    dsimp only [A]
    rw [hκ]
    exact (𝓕 (shellSchwartz hs hz hδ j)).continuous.measurable.enorm.pow_const _
  have hA : (∫⁻ ξ, A ξ) ≤ (ENNReal.ofReal D * ρ) ^ (2 : ℕ) := by
    have he : ∫⁻ ξ, A ξ = eLpNorm (shellKernel δ ψ j) 2 volume ^ (2 : ℕ) := by
      dsimp only [A]
      rw [hκ, ← sq_eLpNorm_eq_lintegral (𝓕 (shellSchwartz hs hz hδ j)).continuous.aestronglyMeasurable,
        schwartz_fourier_eLpNorm_two]
      rfl
    rw [he, ← ENNReal.ofReal_mul hD]
    gcongr
    exact hsp j
  have hin : (∫⁻ x in V, A x * W x) ≤ (ENNReal.ofReal F * ρ) ^ (2 : ℕ) * J := by
    change _ ≤ (ENNReal.ofReal F * ρ) ^ (2 : ℕ) * (∫⁻ x in V, W x)
    rw [← lintegral_const_mul _ hW]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp hx).le
    have hh := hfr j x hx'
    rw [show -(δ + 1 / 2) = -δ - 1 / 2 by ring] at hh
    have hh' : ‖κ x‖ₑ ≤ ENNReal.ofReal F * ρ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hF]
      exact ENNReal.ofReal_le_ofReal hh
    exact mul_le_mul_left (ENNReal.pow_le_pow_left (n := 2) hh') _
  have hout : (∫⁻ x in Vᶜ, A x * W x) ≤ U * (ENNReal.ofReal D * ρ) ^ (2 : ℕ) := by
    calc
      _ ≤ ∫⁻ x in Vᶜ, U * A x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
        have hx' : 1 / 4 ≤ ‖x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
        have hh : W x ≤ U :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by norm_num) hx' (by linarith))
        rw [mul_comm]
        exact mul_le_mul_left hh _
      _ ≤ _ := by
        rw [lintegral_const_mul _ hAm]
        exact mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self (le_refl A)).trans hA) _
  change (∫⁻ x, A x * W x) ≤ B * ρ ^ (2 : ℕ)
  calc
    _ = (∫⁻ x in V, A x * W x) + ∫⁻ x in Vᶜ, A x * W x := by
      conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := volume) measurableSet_ball
        (s := V), lintegral_add_measure]
    _ ≤ (ENNReal.ofReal F * ρ) ^ (2 : ℕ) * J +
          U * (ENNReal.ofReal D * ρ) ^ (2 : ℕ) := add_le_add hin hout
    _ = _ := by dsimp only [B]; rw [add_mul, mul_pow, mul_pow]; congr 1 <;> ac_rfl

private theorem shell_schwartz_L2 {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {p : ℝ} (hp : 1 ≤ p) (hpMax : p ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3))
    {ψ : Space n → ℂ} (hψ : IsShellCutoff ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (f : SchwartzMap (Space n) ℂ),
      eLpNorm (convolve (shellKernel δ ψ j) f) 2 volume ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ (-δ - 1 / 2)) *
          eLpNorm f (ENNReal.ofReal p) volume := by
  let s := (n : ℝ) * (1 / p - 1)
  have hp₀ : 0 < p := by linarith
  have hp₂ : p < 2 := hpMax.trans_lt
    ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hs : s ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    rw [sub_nonpos]
    exact (div_le_iff₀ hp₀).mpr (by linarith)
  have hsn : -(2 * s) < (n : ℝ) := by
    have h := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hp₀ hp₂)
      (show 0 < (n : ℝ) by exact_mod_cast (show 0 < n by omega))
    dsimp [s]
    nlinarith
  obtain ⟨C, hC, hRestr⟩ := restriction_dilate hn hp hpMax
  obtain ⟨B, hB, hW⟩ := shellKernel_weighted hn hδ hs hsn hψ
  obtain ⟨hψs, hψr, a, b, ha, hab, hz⟩ := hψ
  let S := (sphereVolume n) univ
  have hStop : S ≠ ⊤ := (measure_lt_top (sphereVolume n) univ).ne
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hS0 : S ≠ 0 := by
    change (sphereVolume n) univ ≠ 0
    rw [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (Space n)))
  let D := S⁻¹ * (ENNReal.ofReal C ^ (2 : ℕ) * B)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top (by simp [hS0])
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hB)
  let D' := D ^ (1 / 2 : ℝ)
  have hD' : D' ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  refine ⟨D'.toReal, ENNReal.toReal_nonneg, fun j f => ?_⟩
  let k := shellSchwartz hψs hz hδ j
  let T := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f
  let ρ := ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-δ - 1 / 2))
  let P := eLpNorm f (ENNReal.ofReal p) volume
  have h := restriction_weighted hn (s := s) hC.le hRestr k f (shellKernel_radial hψr δ j)
  change S * eLpNorm T 2 volume ^ (2 : ℕ) ≤ _ at h
  have hW' : ∫⁻ ξ : Space n, ‖(𝓕 k) ξ‖ₑ ^ (2 : ℕ) * ENNReal.ofReal (‖ξ‖ ^ (2 * s))
      ≤ B * ρ ^ (2 : ℕ) := by
    simp_rw [SchwartzMap.fourier_coe]
    exact hW j
  have hl : S * eLpNorm T 2 volume ^ (2 : ℕ) ≤
      (ENNReal.ofReal C * P) ^ (2 : ℕ) * (B * ρ ^ (2 : ℕ)) :=
    h.trans (mul_le_mul_right hW' _)
  have hconv : (T : Space n → ℂ) = convolve (shellKernel δ ψ j) f :=
    funext (SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) k f)
  rw [← hconv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD']
  change eLpNorm T 2 volume ≤ (D' * ρ) * P
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [mul_pow, mul_pow]
  have hd' : D' ^ (2 : ℕ) = D := by
    dsimp only [D']
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hd']
  apply (ENNReal.mul_le_mul_iff_right hS0 hStop).mp
  refine hl.trans_eq ?_
  rw [mul_pow]
  have he : S * D = ENNReal.ofReal C ^ (2 : ℕ) * B := by
    dsimp only [D]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hS0 hStop, one_mul]
  calc
    _ = (ENNReal.ofReal C ^ (2 : ℕ) * B) * (ρ ^ (2 : ℕ) * P ^ (2 : ℕ)) := by
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by rw [← he]; simp only [mul_assoc]

private theorem young_exponent {p : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ 1 + (2 : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ + q⁻¹ := by
  have hp₀ : 0 < p := by linarith
  have hi₁ : 1 / p ≤ 1 := (div_le_iff₀ hp₀).mpr (by linarith)
  have hi₂ : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp₀ hp₂
  let qinv := 1 + 1 / 2 - 1 / p
  have hqinv : 0 ≤ qinv := by dsimp [qinv]; linarith
  have hqinv' : qinv ≤ 1 := by dsimp [qinv]; linarith
  refine ⟨(ENNReal.ofReal qinv)⁻¹, ENNReal.one_le_inv.mpr ?_, ?_⟩
  · simpa using ENNReal.ofReal_le_ofReal hqinv'
  rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
  rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_inv_of_pos hp₀, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity),
    ← ENNReal.ofReal_add (by positivity) hqinv]
  congr 1
  dsimp [qinv]
  ring

private theorem convolve_congr_right {n : ℕ} (k : Space n → ℂ) {f g : Space n → ℂ}
    (h : f =ᵐ[volume] g) : convolve k f = convolve k g :=
  convolution_congr (ContinuousLinearMap.mul ℂ ℂ) Filter.EventuallyEq.rfl h

private theorem extend_convolution_L2 {n : ℕ} (hn : 0 < n) {p C : ℝ}
    (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hC : 0 ≤ C) (k : SchwartzMap (Space n) ℂ)
    (h : ∀ f : SchwartzMap (Space n) ℂ, eLpNorm (convolve k f) 2 volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume) :
    ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      MemLp (convolve k f) 2 volume ∧ eLpNorm (convolve k f) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  let P := ENNReal.ofReal p
  let μ : Measure (Space n) := volume
  have hp₁ : 1 ≤ P := by simpa [P] using ENNReal.ofReal_le_ofReal hp
  have : Fact (1 ≤ P) := ⟨hp₁⟩
  obtain ⟨q, hq, hpq⟩ := young_exponent hp hp₂
  have hYoung (f : Space n → ℂ) (hf : MemLp f P μ) :
      (∀ᵐ x ∂μ, ConvolutionExistsAt (k : Space n → ℂ) f x
        (ContinuousLinearMap.mul ℂ ℂ) μ) ∧
      MemLp (convolve k f) 2 μ ∧
      eLpNorm (convolve k f) 2 μ ≤ eLpNorm k q μ * eLpNorm f P μ :=
    AN06.Convolution.young hn q P 2 hq hp₁ (by norm_num) (hpq.trans (add_comm _ _))
      k f (k.memLp q μ) hf
  let L0 (f : Lp ℂ P μ) : Lp ℂ 2 μ := (hYoung f (Lp.memLp f)).2.1.toLp (convolve k f)
  have hL0 (f : Lp ℂ P μ) : (L0 f : Space n → ℂ) =ᵐ[μ] convolve k f := MemLp.coeFn_toLp _
  let L : Lp ℂ P μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := L0
      map_add' := fun f g => by
        apply Lp.ext
        have he := convolve_congr_right k (Lp.coeFn_add f g)
        filter_upwards [hL0 (f + g), hL0 f, hL0 g, Lp.coeFn_add (L0 f) (L0 g),
          (hYoung f (Lp.memLp f)).1, (hYoung g (Lp.memLp g)).1] with x hfg hf hg hadd hex hex'
        rw [hfg, hadd, Pi.add_apply, hf, hg, he]
        exact hex.distrib_add hex'
      map_smul' := fun c f => by
        apply Lp.ext
        have he := convolve_congr_right k (Lp.coeFn_smul c f)
        filter_upwards [hL0 (c • f), hL0 f, Lp.coeFn_smul c (L0 f)] with x hcf hf hsmul
        change (L0 (c • f) : Space n → ℂ) x = (c • L0 f : Lp ℂ 2 μ) x
        rw [hcf, hsmul, Pi.smul_apply, hf, he]
        exact congrFun convolution_smul x }
  let B := (eLpNorm k q μ).toReal
  have hb (f : Lp ℂ P μ) : ‖L f‖ ≤ B * ‖f‖ := by
    change ‖L0 f‖ ≤ B * ‖f‖
    dsimp only [L0]
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (k.memLp q μ).eLpNorm_ne_top (Lp.memLp f).eLpNorm_ne_top)
      (hYoung f (Lp.memLp f)).2.2
  let Lc := L.mkContinuous B hb
  have hd := SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (μ := μ)
    (p := P) ENNReal.ofReal_ne_top
  have hc (f : Lp ℂ P μ) : ‖Lc f‖ ≤ C * ‖f‖ := by
    refine hd.induction_on f (isClosed_le Lc.continuous.norm (continuous_const.mul continuous_norm))
      (fun g => ?_)
    change ‖L0 (g.toLp P μ)‖ ≤ C * ‖g.toLp P μ‖
    rw [show ‖L0 (g.toLp P μ)‖ = (eLpNorm (convolve k (g.toLp P μ)) 2 μ).toReal by
      exact Lp.norm_toLp _ _, SchwartzMap.norm_toLp,
      convolve_congr_right k (SchwartzMap.coeFn_toLp g P μ)]
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.memLp P μ).eLpNorm_ne_top) (h g)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hh
  intro f hf
  refine ⟨(hYoung f hf).2.1, ?_⟩
  apply (ENNReal.toReal_le_toReal (hYoung f hf).2.1.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  have hh := hc (hf.toLp f)
  change ‖L0 (hf.toLp f)‖ ≤ C * ‖hf.toLp f‖ at hh
  rw [show ‖L0 (hf.toLp f)‖ = (eLpNorm (convolve k (hf.toLp f)) 2 μ).toReal by
    exact Lp.norm_toLp _ _, Lp.norm_toLp f hf, convolve_congr_right k hf.coeFn_toLp] at hh
  exact hh

private theorem eLpNorm_pow_eq_lintegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ} (hp : 0 < p) {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, lintegral_rpow_enorm_eq_rpow_eLpNorm' hp]

private theorem lintegral_lintegral_ball {n : ℕ} {A : Space n → ℝ≥0∞}
    (hA : Measurable A) (R : ℝ) :
    ∫⁻ y : Space n, ∫⁻ x in ball y R, A x =
      volume (ball (0 : Space n) R) * ∫⁻ x, A x := by
  let B := fun y x : Space n => (ball y R).indicator A x
  have hB : Measurable (Function.uncurry B) := by
    have he : Function.uncurry B =
        fun z : Space n × Space n => if dist z.2 z.1 < R then A z.2 else 0 := by
      funext z
      simp [B, Function.uncurry, mem_ball, Set.indicator]
    rw [he]
    exact (hA.comp measurable_snd).ite (measurableSet_lt
      (measurable_snd.dist measurable_fst) measurable_const) measurable_const
  calc
    _ = ∫⁻ y : Space n, ∫⁻ x : Space n, B y x := by
      apply lintegral_congr
      intro y
      exact (lintegral_indicator measurableSet_ball A).symm
    _ = ∫⁻ x : Space n, ∫⁻ y : Space n, B y x := lintegral_lintegral_swap hB.aemeasurable
    _ = ∫⁻ x : Space n, volume (ball (0 : Space n) R) * A x := by
      apply lintegral_congr
      intro x
      have he : (fun y => B y x) = (ball x R).indicator (fun _ => A x) := by
        funext y
        simp [B, Set.indicator, mem_ball, dist_comm]
      rw [he, lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ,
        Measure.addHaar_ball_center _ x, mul_comm]
    _ = _ := lintegral_const_mul _ hA

private theorem convolve_eqOn_ball {n : ℕ} {k f : Space n → ℂ} {R : ℝ}
    (hk : Function.support k ⊆ closedBall 0 R) (y : Space n) :
    EqOn (convolve k f) (convolve k ((ball y (2 * R)).indicator f)) (ball y R) := by
  intro x hx
  change (∫ z, k z * f (x - z)) =
    ∫ z, k z * (ball y (2 * R)).indicator f (x - z)
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : k z = 0
  · simp [hz]
  · have hzR : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hk hz
    have hxR := mem_ball.mp hx
    rw [dist_eq_norm] at hxR
    have hxy : x - z ∈ ball y (2 * R) := by
      rw [mem_ball, dist_eq_norm, show x - z - y = (x - y) - z by abel]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    rw [indicator_of_mem hxy]

set_option maxHeartbeats 550000 in
private theorem localized_convolution_Lp {n : ℕ} {p R : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (hR : 0 < R) (k : SchwartzMap (Space n) ℂ)
    (hk : Function.support (k : Space n → ℂ) ⊆ closedBall 0 R) {D : ℝ≥0∞}
    (h₂ : ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      MemLp (convolve k f) 2 volume ∧ eLpNorm (convolve k f) 2 volume ≤
        D * eLpNorm f (ENNReal.ofReal p) volume)
    (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (convolve k f) (ENNReal.ofReal p) volume ≤
      ((ENNReal.ofReal ((2 : ℝ) ^ n)) ^ (1 / p) *
        (volume (ball (0 : Space n) R)) ^ (1 / p - 1 / 2) * D) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  let g := convolve k f
  let μ : Measure (Space n) := volume
  let P := ENNReal.ofReal p
  let t := 1 / p - 1 / 2
  let V := μ (ball 0 R)
  let V' := μ (ball 0 (2 * R))
  let U := ENNReal.ofReal ((2 : ℝ) ^ n)
  have hV : V ≠ 0 := isOpen_ball.measure_ne_zero μ (nonempty_ball.mpr hR)
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  have hscale : V' = U * V := by
    dsimp only [V, V', U]
    rw [Measure.addHaar_ball_mul_of_pos μ _ (s := R) (r := 2) (by norm_num),
      finrank_euclideanSpace_fin]
  have hP₂ : P ≤ (2 : ℝ≥0∞) := by
    simpa [P] using ENNReal.ofReal_le_ofReal hp₂
  have hgc : Continuous g := by
    have he : g = (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f :
        SchwartzMap (Space n) ℂ) := (funext (SchwartzMap.convolution_apply _ k f)).symm
    rw [he]
    exact (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f).continuous
  let A (x : Space n) := ‖g x‖ₑ ^ p
  let F (x : Space n) := ‖f x‖ₑ ^ p
  have hA : Measurable A := hgc.measurable.enorm.pow_const _
  have hF : Measurable F := f.continuous.measurable.enorm.pow_const _
  let Q := (V ^ t * D) ^ p
  have hloc (y : Space n) :
      (∫⁻ x in ball y R, A x ∂μ) ≤ Q * ∫⁻ x in ball y (2 * R), F x ∂μ := by
    let B := ball y R
    let B' := ball y (2 * R)
    let fy := B'.indicator (f : Space n → ℂ)
    let gy := convolve k fy
    have hfy : MemLp fy P μ := MemLp.indicator measurableSet_ball.nullMeasurableSet (f.memLp P μ)
    have hgy := h₂ fy hfy
    have hEq : g =ᵐ[μ.restrict B] gy := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact convolve_eqOn_ball hk y hx
    have hh : eLpNorm g P (μ.restrict B) ≤ V ^ t * D * eLpNorm f P (μ.restrict B') := by
      rw [eLpNorm_congr_ae hEq]
      have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hP₂
        (hgy.1.aestronglyMeasurable.restrict (s := B))
      have hball : (μ.restrict B) univ = V := by
        rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
      rw [hball, ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofNat] at hcompare
      refine hcompare.trans ?_
      have hle := (eLpNorm_mono_measure gy (Measure.restrict_le_self (s := B))).trans hgy.2
      rw [show eLpNorm fy P μ = eLpNorm f P (μ.restrict B') from
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet] at hle
      exact (mul_le_mul_left hle _).trans_eq (by ac_rfl)
    dsimp only [A, F, Q]
    rw [← eLpNorm_pow_eq_lintegral hp₀ hgc.aestronglyMeasurable,
      ← eLpNorm_pow_eq_lintegral hp₀ f.continuous.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le]
    exact ENNReal.rpow_le_rpow hh hp₀.le
  have hglobal : V * (∫⁻ x, A x ∂μ) ≤ Q * (V' * ∫⁻ x, F x ∂μ) := by
    have hm : Measurable (fun y : Space n => ∫⁻ x in ball y (2 * R), F x ∂μ) := by
      simp_rw [← lintegral_indicator measurableSet_ball]
      apply Measurable.lintegral_prod_right' (f := fun z : Space n × Space n =>
        (ball z.1 (2 * R)).indicator F z.2)
      have he : (fun z : Space n × Space n => (ball z.1 (2 * R)).indicator F z.2) =
          fun z => if dist z.2 z.1 < 2 * R then F z.2 else 0 := by
        funext z
        simp [Set.indicator, mem_ball]
      rw [he]
      exact (hF.comp measurable_snd).ite (measurableSet_lt
        (measurable_snd.dist measurable_fst) measurable_const) measurable_const
    rw [← lintegral_lintegral_ball hA R, ← lintegral_lintegral_ball hF (2 * R),
      ← lintegral_const_mul _ hm]
    exact lintegral_mono hloc
  change eLpNorm g P μ ≤ (U ^ (1 / p) * V ^ t * D) * eLpNorm f P μ
  apply (ENNReal.rpow_le_rpow_iff hp₀).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
    show U ^ (1 / p) * V ^ t * D = U ^ (1 / p) * (V ^ t * D) by rw [mul_assoc],
    ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
    show 1 / p * p = 1 by field_simp, ENNReal.rpow_one,
    eLpNorm_pow_eq_lintegral hp₀ hgc.aestronglyMeasurable,
    eLpNorm_pow_eq_lintegral hp₀ f.continuous.aestronglyMeasurable]
  apply (ENNReal.mul_le_mul_iff_right hV hVtop).mp
  refine hglobal.trans_eq ?_
  rw [hscale]
  dsimp only [Q, F]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Dyadic Bochner--Riesz shell bounds in the Tomas--Stein range. -/
theorem bochnerRiesz_shellEstimates : BochnerRieszShellSpec.estimates := by
  intro n hn δ hδ p hp hpMax ψ hψ
  obtain ⟨C₂, hC₂, hL₂⟩ := shell_schwartz_L2 hn hδ hp hpMax hψ
  obtain ⟨hs, hr, a, b, ha, hab, hz⟩ := hψ
  have hb : 0 < b := ha.trans_le hab
  have hp₀ : 0 < p := by linarith
  have hp₂ : p ≤ 2 := hpMax.trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  let τ := 1 / p - 1 / 2
  have hτ : 0 ≤ τ := sub_nonneg.mpr (one_div_le_one_div_of_le hp₀ hp₂)
  let V := (volume : Measure (Space n)) (ball 0 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  let Cₚ := ((2 : ℝ) ^ n) ^ (1 / p) * (b ^ n * V.toReal) ^ τ * C₂
  refine ⟨C₂, Cₚ, hC₂, by dsimp [Cₚ]; positivity, fun j _ => ?_⟩
  let R : ℝ := 2 ^ j
  have hR : 0 < R := by dsimp [R]; positivity
  let k := shellSchwartz hs hz hδ j
  let T := convolve (k : Space n → ℂ)
  let D := C₂ * R ^ (-δ - 1 / 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h₂ : ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      MemLp (T f) 2 volume ∧
      eLpNorm (T f) 2 volume ≤ ENNReal.ofReal D * eLpNorm f (ENNReal.ofReal p) volume :=
    extend_convolution_L2 (by omega) hp hp₂ hD k (hL₂ j)
  constructor
  · intro f
    have htwo := h₂ f (f.memLp _ _)
    have hsupport : Function.support (k : Space n → ℂ) ⊆ closedBall 0 (b * R) :=
      shellKernel_support hz δ j
    have hbound := localized_convolution_Lp hp₀ hp₂ (mul_pos hb hR) k hsupport h₂ f
    have hconst :
        ENNReal.ofReal ((2 : ℝ) ^ n) ^ (1 / p) *
          (volume (ball (0 : Space n) (b * R))) ^ τ * ENNReal.ofReal D =
          ENNReal.ofReal (Cₚ * R ^ ((n : ℝ) * τ - δ - 1 / 2)) := by
      rw [Measure.addHaar_ball_of_pos (volume : Measure (Space n)) _ (mul_pos hb hR),
        finrank_euclideanSpace_fin]
      change ENNReal.ofReal ((2 : ℝ) ^ n) ^ (1 / p) *
        (ENNReal.ofReal ((b * R) ^ n) * V) ^ τ * ENNReal.ofReal D = _
      rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hτ,
        ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : ((b * R) ^ n * V.toReal) ^ τ = (b ^ n * V.toReal) ^ τ * R ^ ((n : ℝ) * τ) := by
        rw [mul_pow, mul_right_comm, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le]
      rw [hpow]
      dsimp only [D, Cₚ]
      rw [show (n : ℝ) * τ - δ - 1 / 2 = (n : ℝ) * τ + (-δ - 1 / 2) by ring,
        Real.rpow_add hR]
      ring
    rw [hconst] at hbound
    have hco : T f = (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f :
        SchwartzMap (Space n) ℂ) := (funext (SchwartzMap.convolution_apply _ k f)).symm
    have hm : MemLp (T f) (ENNReal.ofReal p) volume := by
      rw [hco]
      exact (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f).memLp _ _
    exact ⟨htwo.1, htwo.2, hm, hbound⟩
  · intro f hf _
    exact h₂ f hf

end
end FourierAN06.Oscillatory

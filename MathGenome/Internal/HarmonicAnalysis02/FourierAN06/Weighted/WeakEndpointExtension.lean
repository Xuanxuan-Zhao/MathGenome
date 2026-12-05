import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.WeakEndpointExtension
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Weighted.WeakOperatorTests
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.WeakTruncation
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

namespace FourierAN06.Weighted

open AN06.Geometry AN06.Weighted AN06.SingularIntegrals
open AN06.Maximal (extendedWeakSize)
open AN06.Interpolation (weakSize)
open ExpandedFA.SingularIntegrals.CZWeak
  (exists_tendstoInMeasure_of_cauchy tendstoInMeasure_add tendstoInMeasure_const_smul weak_bound_of_tendstoInMeasure)

open private a1_cube_bound ae_cubeEssInf_le weight_cube_ne_zero weight_cube_ne_top
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality
open private dyadic_cover_exterior weightMeasure_finiteOnCompacts radialTruncation_sub
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularMaximalTruncation
open private cutoffKernel_measurable integral_cutoffKernel_mul measurableSet_radial
  from MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.TruncationRealization
open private extendedWeakSize_one_le_iff extendedWeakSize_one_add_le extendedWeakSize_square
  measure_lt_le_liminf
  from MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.WeakTruncation
open private highPart_lintegral_le
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.WeakLorentz
open private cubeMaximal_le_highPart_add weakConstant weakConstant_lt_top
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Maximal
open private smoothTests testToLp testMemLp denseRange_testToLp exists_smooth_approx_pair
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularOperator

noncomputable section

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- An A₁ weight dominates the size of the positively truncated kernel at
each fixed center. The constants may depend on the center and radius. -/
private theorem cutoff_le_weight {w : E → ℝ} (hw : IsAp 1 w) {K : Kernel d}
    {A : ℝ≥0} (hsize : KernelSize K A) (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ᵐ y ∂(volume : Measure E), ‖cutoffKernel K r x y‖ₑ ≤ B * ENNReal.ofReal (w y) := by
  let s (n : ℕ) := r * (2 : ℝ) ^ n
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hrs (n : ℕ) : r ≤ s n := le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
  let Q : Cube d := (x, ⟨2 * r, by positivity⟩)
  let R (n : ℕ) : Cube d := (x, ⟨4 * s n, by positivity [hs n]⟩)
  let m := weightMeasure w (cubeSet Q)
  have hm₀ : m ≠ 0 := weight_cube_ne_zero hw.2.1 Q
  have hm₁ : m ≠ ⊤ := weight_cube_ne_top hw.2.1 Q
  let D := apCharacteristic 1 w * (4 : ℝ≥0∞) ^ d
  let B := (A : ℝ≥0∞) * D / m
  have hB : B ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hw.2.2.ne (by finiteness))) hm₀
  have hQ (n : ℕ) : cubeSet Q ⊆ cubeSet (R n) := by
    intro y hy i
    have hi := hy i
    change |y i - x i| ≤ 2 * r / 2 at hi
    change |y i - x i| ≤ 4 * s n / 2
    linarith [hrs n, hs n]
  have hR (n : ℕ) : ∀ᵐ y ∂(volume : Measure E), y ∈ cubeSet (R n) →
      m ≤ (D * ENNReal.ofReal (s n) ^ d) * ENNReal.ofReal (w y) := by
    rw [← ae_restrict_iff' (isCompact_cubeSet (R n)).measurableSet]
    filter_upwards [ae_cubeEssInf_le (R n) (w := w)] with y hy
    have hv₀ : volume (cubeSet (R n)) ≠ 0 := by
      rw [volume_cubeSet]
      exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (R n).2.property).ne'
    have hv₁ : volume (cubeSet (R n)) ≠ ⊤ := (isCompact_cubeSet (R n)).measure_lt_top.ne
    have h := a1_cube_bound hw (R n)
    rw [weightAverage_eq_measure_div] at h
    calc
      m ≤ weightMeasure w (cubeSet (R n)) := measure_mono (hQ n)
      _ = weightMeasure w (cubeSet (R n)) / volume (cubeSet (R n)) *
          volume (cubeSet (R n)) := (ENNReal.div_mul_cancel hv₀ hv₁).symm
      _ ≤ (apCharacteristic 1 w * ENNReal.ofReal (w y)) * volume (cubeSet (R n)) :=
        mul_le_mul' (h.trans (mul_le_mul' le_rfl hy)) le_rfl
      _ = _ := by
        rw [volume_cubeSet]
        change _ * ENNReal.ofReal (4 * s n) ^ d = _
        rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_ofNat]
        dsimp [D]
        ac_rfl
  refine ⟨B, hB, ?_⟩
  filter_upwards [ae_all_iff.mpr hR] with y hy
  by_cases hyr : r < ‖x - y‖
  · obtain ⟨n, hn⟩ := mem_iUnion.mp (dyadic_cover_exterior x hr hyr)
    have hyn : y ∈ cubeSet (R n) := by
      intro i
      have hi := (PiLp.norm_apply_le (x - y) i).trans hn.2
      change |x i - y i| ≤ r * 2 ^ (n + 1) at hi
      change |y i - x i| ≤ 4 * s n / 2
      rw [abs_sub_comm, pow_succ, ← mul_assoc] at hi
      linarith
    have hne : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans hyr))
    have hb : ‖K x y‖ ≤ (A : ℝ) / s n ^ d :=
      (hsize x y hne).trans (div_le_div₀ A.coe_nonneg le_rfl (pow_pos (hs n) _)
        (pow_le_pow_left₀ (hs n).le hn.1.le _))
    have hs₀ : ENNReal.ofReal (s n) ^ d ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr (hs n)).ne'
    have hs₁ : ENNReal.ofReal (s n) ^ d ≠ ⊤ := by finiteness
    rw [show cutoffKernel K r x y = K x y from indicator_of_mem (show y ∈ {y : E | r < ‖x - y‖} from hyr) _]
    calc
      ‖K x y‖ₑ ≤ (A : ℝ≥0∞) / ENNReal.ofReal (s n) ^ d := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (hs n).le, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_div_of_pos (pow_pos (hs n) _)]
        exact ENNReal.ofReal_le_ofReal hb
      _ = ((A : ℝ≥0∞) / ENNReal.ofReal (s n) ^ d) / m * m :=
        (ENNReal.div_mul_cancel hm₀ hm₁).symm
      _ ≤ ((A : ℝ≥0∞) / ENNReal.ofReal (s n) ^ d) / m *
          ((D * ENNReal.ofReal (s n) ^ d) * ENNReal.ofReal (w y)) :=
        mul_le_mul' le_rfl (hy n hyn)
      _ = B * ENNReal.ofReal (w y) := by
        change _ = (↑A * D / m) * _
        simp only [div_eq_mul_inv]
        calc
          _ = (↑A * D * m⁻¹ * (ENNReal.ofReal (s n) ^ d *
            (ENNReal.ofReal (s n) ^ d)⁻¹)) * ENNReal.ofReal (w y) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel hs₀ hs₁, mul_one]
  · rw [show cutoffKernel K r x y = 0 from indicator_of_notMem (show y ∉ {y : E | r < ‖x - y‖} from hyr) _, enorm_zero]
    exact bot_le

private theorem cutoff_mul_bound {w : E → ℝ} (hw : IsAp 1 w) {K : Kernel d}
    {A : ℝ≥0} (hm : KernelMeasurable K) (hsize : KernelSize K A) (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ {f : E → ℂ}, MemLp f 1 (weightMeasure w) →
      IntegrableOn (fun y => K x y * f y) {y | r < ‖x - y‖} volume ∧
        ‖radialTruncation K f r x‖ₑ ≤ B * eLpNorm f 1 (weightMeasure w) := by
  obtain ⟨B, hB, hcut⟩ := cutoff_le_weight hw hsize x hr
  refine ⟨B, hB, fun {f} hf => ?_⟩
  have hfvol : AEStronglyMeasurable f volume := by
    exact hf.aestronglyMeasurable.mono_ac
      (Measure.ae_le_iff_absolutelyContinuous.mp hw.2.1.ae_weightMeasure_eq.ge)
  have hmeas := (cutoffKernel_measurable hm hr x).aestronglyMeasurable.mul hfvol
  have hnorm : (∫⁻ y, ‖cutoffKernel K r x y * f y‖ₑ) ≤
      B * eLpNorm f 1 (weightMeasure w) := by
    rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    change _ ≤ B * ∫⁻ y, ‖f y‖ₑ ∂(volume.withDensity fun y => ENNReal.ofReal (w y))
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw.2.1.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hfvol.enorm, ← lintegral_const_mul' _ _ hB]
    apply lintegral_mono_ae
    filter_upwards [hcut] with y hy
    change ‖cutoffKernel K r x y * f y‖ₑ ≤ B * (ENNReal.ofReal (w y) * ‖f y‖ₑ)
    rw [enorm_mul, ← mul_assoc]
    exact mul_le_mul' hy le_rfl
  have hi : Integrable (fun y => cutoffKernel K r x y * f y) volume :=
    ⟨hmeas, hasFiniteIntegral_iff_enorm.mpr
      (hnorm.trans_lt (ENNReal.mul_lt_top hB.lt_top hf.eLpNorm_lt_top))⟩
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff (measurableSet_radial r x)]
    convert hi using 1
    funext y
    by_cases hy : y ∈ {y : E | r < ‖x - y‖} <;>
      simp [cutoffKernel, Specs.AN06.SingularIntegrals.cutoffKernel, hy]
  · rw [← integral_cutoffKernel_mul]
    exact (enorm_integral_le_lintegral_enorm _).trans hnorm

private theorem cubeMaximal_one {w : E → ℝ} (hw : IsAp 1 w) {f : E → ℂ}
    (hf : MemLp f 1 (weightMeasure w)) (t : ℝ) (ht : 0 < t) :
    weightMeasure w {x | ENNReal.ofReal t < cubeMaximal f x} ≤
      weakConstant 1 w * eLpNorm f 1 (weightMeasure w) / ENNReal.ofReal t := by
  have h := hw.cubeMaximal_weak_type (by simpa using hf) t ht
  change _ ≤ weakConstant 1 w * ENNReal.ofReal t ^ (-(1 : ℝ)) *
    ∫⁻ x, ‖f x‖ₑ ^ (1 : ℝ) ∂weightMeasure w at h
  simp only [ENNReal.rpow_neg, ENNReal.rpow_one] at h
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, div_eq_mul_inv]
  exact h.trans_eq (mul_right_comm _ _ _)

/-- Truncating above half the test level converts the weighted weak (1,1)
estimate for the maximal operator to its weighted weak (q,q) estimate. -/
private theorem cubeMaximal_weak_lorentz_weighted {w : E → ℝ} (hw : IsAp 1 w)
    {q : ℝ} (hq : 1 < q) (g : E → ℂ) (hg : AEStronglyMeasurable g (weightMeasure w))
    (hgfin : weakSize (weightMeasure w) q g < ⊤) :
    extendedWeakSize (weightMeasure w) q (cubeMaximal g) ≤
      (2 * (weakConstant 1 w * ENNReal.ofReal (q / (q - 1))) ^ (1 / q)) *
        weakSize (weightMeasure w) q g := by
  let μ := weightMeasure w
  let W := weakSize μ q g
  let D := weakConstant 1 w * ENNReal.ofReal (q / (q - 1))
  let L := 2 * D ^ (1 / q)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hroot : 0 ≤ 1 / q := by positivity
  change _ ≤ L * W
  refine iSup_le fun t => iSup_le fun ht => ?_
  let a := t / 2
  let b := ENNReal.ofReal a
  let u := ExpandedFA.Interpolation.highPart a g
  have ha : 0 < a := half_pos ht
  have hb₀ : b ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hb₁ : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have htail : (∫⁻ x, ‖u x‖ₑ ∂μ) ≤
      ENNReal.ofReal (q / (q - 1)) * ((W / b) ^ q * b) :=
    highPart_lintegral_le μ hq g hg hgfin ha
  have hu : MemLp u 1 μ := memLp_one_iff_integrable.mpr
    ⟨ExpandedFA.Interpolation.highPart_aestronglyMeasurable hg a,
      hasFiniteIntegral_iff_enorm.mpr (htail.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hq₀.le (ENNReal.div_ne_top hgfin.ne hb₀)) hb₁.lt_top)))⟩
  have ht' : ENNReal.ofReal t = 2 * b := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
    congr 1
    dsimp [a]
    ring
  have hsub : {x | ENNReal.ofReal t < cubeMaximal g x} ⊆
      {x | b < cubeMaximal u x} := by
    intro x hx
    change ENNReal.ofReal t < cubeMaximal g x at hx
    change b < cubeMaximal u x
    by_contra! h
    have hsum : cubeMaximal g x ≤ cubeMaximal u x + b := cubeMaximal_le_highPart_add a x
    exact (not_lt_of_ge (hsum.trans (by rw [ht', two_mul]; exact add_le_add h le_rfl))) hx
  have hdist : μ {x | ENNReal.ofReal t < cubeMaximal g x} ≤ D * (W / b) ^ q := by
    calc
      _ ≤ weakConstant 1 w * eLpNorm u 1 μ / b :=
        (measure_mono hsub).trans (cubeMaximal_one hw hu a ha)
      _ ≤ weakConstant 1 w * (ENNReal.ofReal (q / (q - 1)) * ((W / b) ^ q * b)) / b := by
        rw [eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable]
        exact ENNReal.div_le_div_right (mul_le_mul' le_rfl htail) _
      _ = _ := by
        rw [show weakConstant 1 w * (ENNReal.ofReal (q / (q - 1)) * ((W / b) ^ q * b)) =
          (D * (W / b) ^ q) * b by dsimp [D]; ac_rfl, ENNReal.mul_div_cancel_right hb₀ hb₁]
  calc
    _ ≤ ENNReal.ofReal t * (D * (W / b) ^ q) ^ (1 / q) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hdist hroot)
    _ = L * ((W / b) * b) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hroot, ← ENNReal.rpow_mul,
        mul_one_div_cancel hq₀.ne', ENNReal.rpow_one, ht']
      dsimp [L]
      ac_rfl
    _ = L * W := by rw [ENNReal.div_mul_cancel hb₀ hb₁]

private theorem weak_truncation_tests {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hd : 0 < d) (hK : StandardKernel T K α A) {w : E → ℝ} (hw : IsAp 1 w)
    {C : ℝ≥0} (hC : ∀ (f : E → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ hf : MemLp f 2 volume, ∀ t : ℝ, 0 < t →
        weightMeasure w {x | t < ‖T (hf.toLp f) x‖} ≤
          ((C : ℝ≥0∞) / ENNReal.ofReal t) * ∫⁻ x, ‖f x‖ₑ ∂weightMeasure w) :
    ∃ B : ℝ≥0, ∀ (f : E → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t : ℝ, 0 < t → weightMeasure w {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
        ((B : ℝ≥0∞) / ENNReal.ofReal t) * eLpNorm f 1 (weightMeasure w) := by
  let μ := weightMeasure w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hδ : 0 < (1 / 2 : ℝ) := by norm_num
  have hq : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  obtain ⟨D, hDpos, hD⟩ := cotlar_inequality d hd T K α A hK _ hδ (by norm_num)
  let L := 2 * (weakConstant 1 w * ENNReal.ofReal ((2 : ℝ) / (2 - 1))) ^ (1 / (2 : ℝ))
  have hL : L < ⊤ := ENNReal.mul_lt_top (by norm_num)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (weakConstant_lt_top hw).ne ENNReal.ofReal_ne_top))
  refine ⟨D * 2 * (L.toNNReal ^ 2 * C + (weakConstant 1 w).toNNReal), ?_⟩
  intro f hf hc t ht
  have hf₁ : MemLp f 1 μ := hf.continuous.memLp_of_hasCompactSupport hc
  let hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  let Tf := T (hf₂.toLp f)
  let g (x : E) : ℂ := ↑(‖Tf x‖ ^ (1 / 2 : ℝ))
  have hTf : weakSize μ 1 Tf ≤ (C : ℝ≥0∞) * eLpNorm f 1 μ := by
    rw [← AN06.Maximal.extendedWeakSize_enorm, extendedWeakSize_one_le_iff]
    intro s hs
    simp only [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le]
    rw [eLpNorm_one_eq_lintegral_enorm hf₁.aestronglyMeasurable]
    exact (hC f hf hc hf₂ s hs).trans_eq (by simp only [div_eq_mul_inv]; ac_rfl)
  have hg : weakSize μ 2 g = (weakSize μ 1 Tf) ^ (1 / 2 : ℝ) := by
    have heq := weakSize_norm_rpow (X := E) μ Tf _ hδ (by norm_num)
    simpa only [hq] using heq
  have hTfmeas := (Lp.aestronglyMeasurable Tf).mono_ac (withDensity_absolutelyContinuous _ _ :
    μ ≪ (volume : Measure E))
  have hgmeas : AEStronglyMeasurable g μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hTfmeas.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hgfin : weakSize μ 2 g < ⊤ := by
    rw [hg]
    exact ENNReal.rpow_lt_top_of_nonneg hδ.le
      (hTf.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₁.eLpNorm_lt_top)).ne
  have hpower : extendedWeakSize μ 1 (fun x => cubeMaximal g x ^ 2) ≤
      L ^ 2 * (C : ℝ≥0∞) * eLpNorm f 1 μ := by
    have hLorentz := cubeMaximal_weak_lorentz_weighted hw (by norm_num : (1 : ℝ) < 2)
      g hgmeas hgfin
    rw [extendedWeakSize_square]
    calc
      _ ≤ (L * weakSize μ 2 g) ^ (2 : ℕ) := by
        exact pow_le_pow_left' hLorentz 2
      _ = L ^ 2 * weakSize μ 1 Tf := by
        rw [mul_pow, hg, ← ENNReal.rpow_two (weakSize μ 1 Tf ^ (1 / 2 : ℝ)),
          ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl hTf
  have hMf : extendedWeakSize μ 1 (cubeMaximal f) ≤
      weakConstant 1 w * eLpNorm f 1 μ := by
    rw [extendedWeakSize_one_le_iff]
    exact fun s hs => cubeMaximal_one hw hf₁ s hs
  have hpoint (x : E) :
      maximalTruncation K f x ≤ (D : ℝ≥0∞) * (cubeMaximal g x ^ 2 + cubeMaximal f x) := by
    have hx := hD f hf hc x
    change maximalTruncation K f x ≤
      (D : ℝ≥0∞) * (cubeMaximal g x ^ (1 / (1 / 2 : ℝ)) + cubeMaximal f x) at hx
    rwa [hq, ENNReal.rpow_two] at hx
  have hbound : extendedWeakSize μ 1 (maximalTruncation K f) ≤
      (D : ℝ≥0∞) * 2 * (L ^ 2 * (C : ℝ≥0∞) + weakConstant 1 w) * eLpNorm f 1 μ := by
    calc
      _ ≤ (D : ℝ≥0∞) * extendedWeakSize μ 1 (fun x => cubeMaximal g x ^ 2 + cubeMaximal f x) :=
        AN06.Maximal.extendedWeakSize_le_mul_of_le_mul μ zero_lt_one
          (ENNReal.coe_pos.mpr hDpos) ENNReal.coe_lt_top hpoint
      _ ≤ (D : ℝ≥0∞) * (2 * (extendedWeakSize μ 1 (fun x => cubeMaximal g x ^ 2) +
          extendedWeakSize μ 1 (cubeMaximal f))) :=
        mul_le_mul' le_rfl (extendedWeakSize_one_add_le _ _ _)
      _ ≤ _ := by
        calc
          _ ≤ (D : ℝ≥0∞) * (2 * (L ^ 2 * (C : ℝ≥0∞) * eLpNorm f 1 μ +
              weakConstant 1 w * eLpNorm f 1 μ)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add hpower hMf))
          _ = _ := by rw [← add_mul]; ac_rfl
  have h := (extendedWeakSize_one_le_iff _ _ _).mp hbound t ht
  simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat,
    ENNReal.coe_toNNReal hL.ne, ENNReal.coe_toNNReal (weakConstant_lt_top hw).ne,
    div_eq_mul_inv, mul_right_comm _ (eLpNorm f 1 μ)] using h

/-- A weak estimate for a linear map on a dense test space gives a linear
extension whose outputs are limits in measure along every test approximation. -/
private theorem extend_in_measure {X U Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [AddCommGroup U] [Module ℂ U] [MeasurableSpace Y] {μ : Measure Y}
    (ι : U →ₗ[ℂ] X) (hι : DenseRange ι) (P : U →ₗ[ℂ] (Y →ₘ[μ] ℂ)) (C : ℝ≥0)
    (hP : ∀ u t, 0 < t →
      μ {x | t < ‖P u x‖} ≤ ENNReal.ofReal ((C : ℝ) / t) * ENNReal.ofReal ‖ι u‖) :
    ∃ S : X →ₗ[ℂ] (Y →ₘ[μ] ℂ),
      (∀ f (u : ℕ → U), Tendsto (fun n => ι (u n)) atTop (𝓝 f) →
        TendstoInMeasure μ (fun n => (P (u n) : Y → ℂ)) atTop (S f)) ∧
      (∀ f t, 0 < t →
        μ {x | t < ‖S f x‖} ≤ ENNReal.ofReal (2 * (C : ℝ) / t) * ENNReal.ofReal ‖f‖) := by
  classical
  have hdiff (u v : U) (ε : ℝ) (hε : 0 < ε) :
      μ {x | ε ≤ ‖P u x - P v x‖} ≤
        ENNReal.ofReal ((C : ℝ) / (ε / 2)) * ENNReal.ofReal ‖ι u - ι v‖ := by
    have ha := AEEqFun.coeFn_sub (P u) (P v)
    rw [← map_sub] at ha
    refine (measure_mono_ae (t := {x | ε / 2 < ‖P (u - v) x‖}) ?_).trans ?_
    · filter_upwards [ha] with x hx h
      change ε ≤ ‖P u x - P v x‖ at h
      rw [hx]
      change ε / 2 < ‖P u x - P v x‖
      linarith
    · simpa only [map_sub] using hP (u - v) (ε / 2) (half_pos hε)
  have hex (f : X) : ∃ u : ℕ → U, Tendsto (fun n => ι (u n)) atTop (𝓝 f) := by
    obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp (hι f)
    choose u hu using hv
    exact ⟨u, hvlim.congr (fun n => (hu n).symm)⟩
  choose u hu using hex
  have hlim (f : X) : ∃ g : Y →ₘ[μ] ℂ,
      TendstoInMeasure μ (fun n => (P (u f n) : Y → ℂ)) atTop g := by
    obtain ⟨g, hg, h⟩ := exists_tendstoInMeasure_of_cauchy μ
      (fun n => (P (u f n) : Y → ℂ)) (fun n => (P (u f n)).aestronglyMeasurable) (by
        intro ε hε δ hδ
        let c := (C : ℝ) / (ε / 2)
        have hc : 0 ≤ c := div_nonneg C.coe_nonneg (half_pos hε).le
        have hc' : 0 < c + 1 := by positivity
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hu f).cauchySeq (δ / (c + 1))
          (div_pos hδ hc')
        refine ⟨N, fun m n hm hn => (hdiff _ _ ε hε).trans ?_⟩
        change ENNReal.ofReal c * _ ≤ _
        rw [← ENNReal.ofReal_mul hc]
        apply ENNReal.ofReal_le_ofReal
        have hdist : ‖ι (u f m) - ι (u f n)‖ ≤ δ / (c + 1) := by
          simpa only [dist_eq_norm] using (hN m hm n hn).le
        refine (mul_le_mul_of_nonneg_left hdist hc).trans ?_
        rw [← mul_div_assoc, div_le_iff₀ hc']
        nlinarith)
    exact ⟨AEEqFun.mk g hg, h.congr_right (AEEqFun.coeFn_mk g hg).symm⟩
  choose F hF using hlim
  have hall (f : X) (v : ℕ → U) (hv : Tendsto (fun n => ι (v n)) atTop (𝓝 f)) :
      TendstoInMeasure μ (fun n => (P (v n) : Y → ℂ)) atTop (F f) := by
    have hzero : TendstoInMeasure μ
        (fun n x => P (v n) x - P (u f n) x) atTop (fun _ => 0) := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      have hn : Tendsto (fun n => ‖ι (v n) - ι (u f n)‖) atTop (𝓝 (0 : ℝ)) := by
        simpa only [sub_self, norm_zero] using (hv.sub (hu f)).norm
      have hb : Tendsto (fun n => ENNReal.ofReal ((C : ℝ) / (ε / 2)) *
          ENNReal.ofReal ‖ι (v n) - ι (u f n)‖) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, mul_zero] using
          ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hn) (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun _ => bot_le) fun n => ?_
      simpa only [sub_zero] using hdiff (v n) (u f n) ε hε
    apply (tendstoInMeasure_add hzero (hF f)).congr
    · intro n
      exact ae_of_all _ fun x => sub_add_cancel _ _
    · exact ae_of_all _ fun x => zero_add _
  let S : X →ₗ[ℂ] (Y →ₘ[μ] ℂ) :=
    { toFun := F
      map_add' := fun f g => by
        have h := hall (f + g) (fun n => u f n + u g n) (by
          simpa only [map_add] using (hu f).add (hu g))
        have h' := (tendstoInMeasure_add (hF f) (hF g)).congr
          (f' := fun n => (P (u f n + u g n) : Y → ℂ))
          (g' := (F f + F g : Y →ₘ[μ] ℂ))
          (fun n => by rw [map_add]; exact (AEEqFun.coeFn_add _ _).symm)
          (AEEqFun.coeFn_add _ _).symm
        exact AEEqFun.ext (tendstoInMeasure_ae_unique h h')
      map_smul' := fun c f => by
        have h := hall (c • f) (fun n => c • u f n) (by
          simpa only [map_smul] using (hu f).const_smul c)
        have h' := (tendstoInMeasure_const_smul (hF f) c).congr
          (f' := fun n => (P (c • u f n) : Y → ℂ))
          (g' := (c • F f : Y →ₘ[μ] ℂ))
          (fun n => by
            rw [map_smul]
            filter_upwards [AEEqFun.coeFn_smul c (P (u f n))] with x hx
            exact hx.symm)
          (by
            filter_upwards [AEEqFun.coeFn_smul c (F f)] with x hx
            exact hx.symm)
        exact AEEqFun.ext (tendstoInMeasure_ae_unique h h') }
  exact ⟨S, hall, fun f => weak_bound_of_tendstoInMeasure (hF f) (hu f).norm
    (fun n => hP (u f n))⟩

/-- A common smooth approximation in two norms, obtained using the sum
of the locally finite measures. -/
private theorem smooth_approx_pair_seq {μ ν : Measure E}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] (hae : ae μ = ae ν)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {f : E → ℂ}
    (h₁ : MemLp f 1 μ) (hp' : MemLp f p ν) :
    ∃ u : ℕ → smoothTests d,
      Tendsto (fun n => testToLp 1 μ (u n)) atTop (𝓝 (h₁.toLp f)) ∧
      Tendsto (fun n => testToLp p ν (u n)) atTop (𝓝 (hp'.toLp f)) := by
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose g hgs hgc hg₁ hgp using fun n => exists_smooth_approx_pair hae
    le_rfl (Fact.out : 1 ≤ p) ENNReal.one_ne_top hp h₁ hp' (he n)
  let u (n : ℕ) : smoothTests d := ⟨g n, hgs n, hgc n⟩
  have helim : Tendsto (fun n => ENNReal.ofReal (e n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim {q : ℝ≥0∞} {ρ : Measure E} [IsFiniteMeasureOnCompacts ρ] [Fact (1 ≤ q)]
      (hq : MemLp f q ρ) (hg : ∀ n, eLpNorm (g n - f) q ρ ≤ ENNReal.ofReal (e n)) :
      Tendsto (fun n => testToLp q ρ (u n)) atTop (𝓝 (hq.toLp f)) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    simp_rw [← edist_eq_enorm_sub]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds helim
      (fun _ => bot_le) fun n => ?_
    change edist ((testMemLp q ρ (u n)).toLp (g n)) (hq.toLp f) ≤ _
    rw [Lp.edist_toLp_toLp]
    exact hg n
  exact ⟨u, hlim h₁ hg₁, hlim hp' hgp⟩

private def testAction (T : Operator d) {μ : Measure E} (hμ : μ ≪ volume) :
    smoothTests d →ₗ[ℂ] (E →ₘ[μ] ℂ) := by
  let R := T.toLinearMap.comp (testToLp 2 volume)
  let h (g : smoothTests d) := (Lp.aestronglyMeasurable (R g)).mono_ac hμ
  refine { toFun := fun g => AEEqFun.mk (R g) (h g), map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply AEEqFun.ext
    have ha : (R (f + g) : E → ℂ) =ᵐ[μ] fun x => R f x + R g x := by
      rw [map_add]
      exact (Lp.coeFn_add _ _).filter_mono hμ.ae_le
    filter_upwards [AEEqFun.coeFn_mk _ (h (f + g)), ha, AEEqFun.coeFn_mk _ (h f),
      AEEqFun.coeFn_mk _ (h g), AEEqFun.coeFn_add (AEEqFun.mk _ (h f)) (AEEqFun.mk _ (h g))]
      with x hfg hfg' hf hg hadd
    simp only [hfg, hfg', hadd, Pi.add_apply, hf, hg]
  · intro c f
    apply AEEqFun.ext
    have ha : (R (c • f) : E → ℂ) =ᵐ[μ] fun x => c • R f x := by
      rw [map_smul]
      exact (Lp.coeFn_smul _ _).filter_mono hμ.ae_le
    filter_upwards [AEEqFun.coeFn_mk _ (h (c • f)), ha, AEEqFun.coeFn_mk _ (h f),
      AEEqFun.coeFn_smul c (AEEqFun.mk _ (h f))] with x hcf hcf' hf hsmul
    simp only [hcf, hcf', RingHom.id_apply, hsmul, Pi.smul_apply, hf]

private theorem testAction_ae (T : Operator d) {μ : Measure E} (hμ : μ ≪ volume)
    (g : smoothTests d) :
    (testAction T hμ g : E → ℂ) =ᵐ[μ] (T (testToLp 2 volume g) : E → ℂ) :=
  AEEqFun.coeFn_mk _ _

private theorem eq_of_two_measure_limits {μ ν : Measure E} (hae : ae μ = ae ν)
    {u v : ℕ → E → ℂ} {f g : E → ℂ}
    (hu : TendstoInMeasure μ u atTop f) (hv : TendstoInMeasure ν v atTop g)
    (heq : ∀ n, u n =ᵐ[μ] v n) : f =ᵐ[μ] g := by
  obtain ⟨s, hs, hs'⟩ := hu.exists_seq_tendsto_ae
  obtain ⟨t, ht, ht'⟩ := (hv.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  rw [← hae] at ht'
  filter_upwards [hs', ht', ae_all_iff.mpr heq] with x hfx hgx hx
  exact tendsto_nhds_unique ((hfx.comp ht.tendsto_atTop).congr fun n => hx (s (t n))) hgx

private theorem truncation_properties {K : Kernel d} {A : ℝ≥0} (hm : KernelMeasurable K)
    (hsize : KernelSize K A) {w : E → ℝ} (hw : IsAp 1 w) {f : E → ℂ}
    (hf : MemLp f 1 (weightMeasure w)) :
    (∀ x : E, ∀ r : ℝ, 0 < r →
      IntegrableOn (fun y => K x y * f y) {y | r < ‖x - y‖} volume) ∧
    (∀ x : E, ContinuousOn (fun r => radialTruncation K f r x) (Ioi 0)) ∧
    (∀ r : ℝ, 0 < r → Measurable (radialTruncation K f r)) ∧
    Measurable (maximalTruncation K f) := by
  have hi (x : E) (r : ℝ) (hr : 0 < r) :
      IntegrableOn (fun y => K x y * f y) {y | r < ‖x - y‖} volume := by
    obtain ⟨B, hB, hb⟩ := cutoff_mul_bound hw hm hsize x hr
    exact (hb hf).1
  have hc (x : E) : ContinuousOn (fun r => radialTruncation K f r x) (Ioi 0) :=
    fun r hr => (radialTruncation_continuousAt_of_integrable K f x (hi x) hr).continuousWithinAt
  have hfvol := hf.aestronglyMeasurable.mono_ac
    (Measure.ae_le_iff_absolutelyContinuous.mp hw.2.1.ae_weightMeasure_eq.ge)
  have hr (r : ℝ) (hr : 0 < r) : Measurable (radialTruncation K f r) :=
    radialTruncation_measurable hm hfvol hr
  refine ⟨hi, hc, hr, ?_⟩
  have heq : maximalTruncation K f = fun x =>
      ⨆ (q : ℚ) (_ : 0 < q), ‖radialTruncation K f (q : ℝ) x‖ₑ :=
    funext fun x => maximalTruncation_eq_rat K f x (hc x)
  rw [heq]
  exact Measurable.iSup fun q => Measurable.iSup fun hq => (hr q (by exact_mod_cast hq)).enorm

/-- Fixed-radius convergence follows from the weighted L¹ kernel majorant.
Taking the supremum gives the pointwise lower-limit bound. -/
private theorem truncation_liminf {K : Kernel d} {A : ℝ≥0} (hm : KernelMeasurable K)
    (hsize : KernelSize K A) {w : E → ℝ} (hw : IsAp 1 w) {f : E → ℂ}
    (hf : MemLp f 1 (weightMeasure w)) {u : ℕ → E → ℂ}
    (hu : ∀ n, MemLp (u n) 1 (weightMeasure w))
    (hlim : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hf.toLp f))) (x : E) :
    maximalTruncation K f x ≤ liminf (fun n => maximalTruncation K (u n) x) atTop := by
  have hdiff : Tendsto (fun n => eLpNorm (u n - f) 1 (weightMeasure w)) atTop (𝓝 0) := by
    simpa only [← edist_eq_enorm_sub, Lp.edist_toLp_toLp] using
      tendsto_iff_enorm_sub_tendsto_zero.mp hlim
  refine iSup_le fun r => iSup_le fun hr => ?_
  obtain ⟨B, hB, hb⟩ := cutoff_mul_bound hw hm hsize x hr
  have htr : Tendsto (fun n => radialTruncation K (u n) r x) atTop
      (𝓝 (radialTruncation K f r x)) := by
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    have hb_lim : Tendsto (fun n => B * eLpNorm (u n - f) 1 (weightMeasure w)) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hdiff (Or.inr hB)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb_lim
      (fun _ => bot_le) fun n => ?_
    rw [← radialTruncation_sub (hb (hu n)).1 (hb hf).1]
    exact (hb ((hu n).sub hf)).2
  rw [← htr.enorm.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun n =>
    le_iSup₂_of_le r hr le_rfl)

private theorem weak_truncation_of_tests {K : Kernel d} {A : ℝ≥0} (hm : KernelMeasurable K)
    (hsize : KernelSize K A) {w : E → ℝ} (hw : IsAp 1 w) {B : ℝ≥0}
    (hB : ∀ (f : E → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ t : ℝ, 0 < t → weightMeasure w {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
        ((B : ℝ≥0∞) / ENNReal.ofReal t) * eLpNorm f 1 (weightMeasure w))
    {f : E → ℂ} (hf : MemLp f 1 (weightMeasure w)) (t : ℝ) (ht : 0 < t) :
    weightMeasure w {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
      ((B : ℝ≥0∞) / ENNReal.ofReal t) * eLpNorm f 1 (weightMeasure w) := by
  let μ := weightMeasure w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_testToLp ENNReal.one_ne_top μ (hf.toLp f))
  choose g hg using hu
  have hgLp (n : ℕ) : MemLp (g n : E → ℂ) 1 μ := testMemLp 1 μ (g n)
  have hg_lim : Tendsto (fun n => (hgLp n).toLp (g n)) atTop (𝓝 (hf.toLp f)) :=
    hlim.congr (fun n => (hg n).symm)
  have hmom : Tendsto (fun n => eLpNorm (g n : E → ℂ) 1 μ) atTop (𝓝 (eLpNorm f 1 μ)) := by
    simpa only [Lp.enorm_toLp] using hg_lim.enorm
  have hconst : (B : ℝ≥0∞) / ENNReal.ofReal t ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr ht).ne'
  have hR := ENNReal.Tendsto.const_mul hmom (Or.inr hconst)
  exact (measure_lt_le_liminf μ (fun n => (truncation_properties hm hsize hw (hgLp n)).2.2.2)
    (truncation_properties hm hsize hw hf).2.2.2
    (truncation_liminf hm hsize hw hf hgLp hg_lim) (ENNReal.ofReal t)).trans
    ((liminf_le_liminf (Eventually.of_forall fun n =>
      hB (g n) (g n).2.1 (g n).2.2 t ht)).trans_eq hR.liminf_eq)

set_option maxHeartbeats 800000 in
/-- The compatible weighted weak endpoint and the estimate for the same
radial maximal truncations on all of weighted L¹. -/
theorem weakEndpointExtension : Specs.FourierAN06.Weighted.WeakEndpointExtension := by
  intro d hd T K α A hK w hw
  change IsAp 1 w at hw
  let μ := weightMeasure w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hae : ae μ = ae volume := hw.2.1.ae_weightMeasure_eq
  obtain ⟨C, hC⟩ := weakOperatorTests hd T K α A hK w hw
  obtain ⟨B, hB⟩ := weak_truncation_tests hd hK hw hC
  let P := testAction T hμ
  have hP (g : smoothTests d) (t : ℝ) (ht : 0 < t) :
      μ {x | t < ‖P g x‖} ≤ ENNReal.ofReal ((C : ℝ) / t) *
        ENNReal.ofReal ‖testToLp 1 μ g‖ := by
    have heq := testAction_ae T hμ g
    have he : μ {x | t < ‖P g x‖} =
        μ {x | t < ‖T (testToLp 2 volume g) x‖} := by
      apply measure_congr
      filter_upwards [heq] with x hx
      rw [hx]
    rw [he, ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    change _ ≤ _ * ‖(testMemLp 1 μ g).toLp g.1‖ₑ
    rw [Lp.enorm_toLp, eLpNorm_one_eq_lintegral_enorm (testMemLp 1 μ g).aestronglyMeasurable]
    exact hC g g.2.1 g.2.2 (testMemLp 2 volume g) t ht
  obtain ⟨S, hS, hweak⟩ := extend_in_measure (testToLp 1 μ)
    (denseRange_testToLp ENNReal.one_ne_top μ) P C hP
  refine ⟨S, 2 * C + B, ?_, ?_, ?_⟩
  · intro f h₁ h₂
    obtain ⟨u, hu₁, hu₂⟩ := smooth_approx_pair_seq hae (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) h₁ h₂
    have ht := tendstoInMeasure_of_tendsto_Lp ((T.continuous.tendsto _).comp hu₂)
    exact eq_of_two_measure_limits hae (hS _ u hu₁) ht (fun n => testAction_ae T hμ (u n))
  · intro p hp
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    intro R hR f h₁ hr
    obtain ⟨u, hu₁, hur⟩ := smooth_approx_pair_seq (rfl : ae μ = ae μ)
      ENNReal.ofReal_ne_top h₁ hr
    have hRlim := tendstoInMeasure_of_tendsto_Lp ((R.continuous.tendsto _).comp hur)
    apply tendstoInMeasure_ae_unique (hS _ u hu₁)
    apply hRlim.congr_left
    intro n
    have he := hR (u n) (testMemLp 2 volume (u n)) (testMemLp (ENNReal.ofReal p) μ (u n))
    exact (he.filter_mono hμ.ae_le).trans (testAction_ae T hμ (u n)).symm
  · intro f hf
    change MemLp f 1 μ at hf
    obtain ⟨hi, hc, hr, hm⟩ := truncation_properties hK.measurable hK.size hw hf
    refine ⟨hi, hc, hr, hm, fun t ht => ?_⟩
    have hs := hweak (hf.toLp f) t ht
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_coe_nnreal, ofReal_norm, Lp.enorm_toLp] at hs
    have htr := weak_truncation_of_tests hK.measurable hK.size hw hB hf t ht
    change μ {x | t < ‖S (hf.toLp f) x‖} + μ {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
      (↑(2 * C + B) : ℝ≥0∞) / ENNReal.ofReal t * ∫⁻ x, ‖f x‖ₑ ∂μ
    rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_ofNat, add_mul,
      ENNReal.add_div] using add_le_add hs htr

end

end FourierAN06.Weighted

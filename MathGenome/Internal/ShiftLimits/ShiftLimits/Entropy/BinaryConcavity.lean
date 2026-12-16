import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory Set

namespace ShiftLimits

private theorem binaryEntropy_eq_nats (t : ℝ) :
    binaryEntropy t = Real.binEntropy t / Real.log 2 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rfl

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem continuous_binaryEntropy : Continuous binaryEntropy := by
  rw [show binaryEntropy = (fun t => Real.binEntropy t / Real.log 2) from
    funext binaryEntropy_eq_nats]
  exact Real.binEntropy_continuous.div_const _

theorem binaryEntropy_one_sub (t : ℝ) : binaryEntropy (1 - t) = binaryEntropy t := by
  simp only [binaryEntropy_eq_nats, Real.binEntropy_one_sub]

theorem binaryEntropy_monotoneOn : MonotoneOn binaryEntropy (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  simp only [binaryEntropy_eq_nats]
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictMonoOn.monotoneOn
      (by simpa only [one_div] using hx) (by simpa only [one_div] using hy) hxy)
    log_two_pos.le

theorem binaryEntropy_quadratic_concaveOn :
    ConcaveOn ℝ (Icc 0 1) (fun t : ℝ => binaryEntropy t + (2 / Real.log 2) * t ^ 2) := by
  -- Check the curvature in nats and use continuity at both endpoints.
  have hn : ConcaveOn ℝ (Icc 0 1) (fun t : ℝ => Real.binEntropy t + 2 * t ^ 2) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (by fun_prop) (f' := fun t => Real.log (1 - t) - Real.log t + 4 * t)
      (f'' := fun t => -(1 - t)⁻¹ - t⁻¹ + 4) ?_ ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      apply HasDerivAt.hasDerivWithinAt
      convert (Real.hasDerivAt_binEntropy ht.1.ne' ht.2.ne).add
        (((hasDerivAt_id t).pow 2).const_mul (2 : ℝ)) using 1
      · rfl
      · simp
        ring
    · intro t ht
      rw [interior_Icc] at ht
      have h₀ : t ≠ 0 := ht.1.ne'
      have h₁ : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
      apply HasDerivAt.hasDerivWithinAt
      convert ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h₁).sub
        ((hasDerivAt_id t).log h₀)).add ((hasDerivAt_id t).const_mul (4 : ℝ)) using 1
      · rfl
      · simp [div_eq_mul_inv, Pi.sub_apply]
    · intro t ht
      rw [interior_Icc] at ht
      have h₁ : 0 < 1 - t := sub_pos.mpr ht.2
      have hp : 0 < t * (1 - t) := mul_pos ht.1 h₁
      have hrewrite : -(1 - t)⁻¹ - t⁻¹ + 4 = (4 * (t * (1 - t)) - 1) / (t * (1 - t)) := by
        field_simp [ht.1.ne', h₁.ne']
        ring
      rw [hrewrite]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (2 * t - 1)]) hp.le
  convert hn.smul (inv_nonneg.mpr log_two_pos.le) using 1
  funext t
  simp only [smul_eq_mul, binaryEntropy_eq_nats, div_eq_mul_inv]
  ring

section ConditionalExpectation

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure[m] Ω} [IsProbabilityMeasure μ]

private theorem integrable_comp_of_ae_unitInterval {f : Ω → ℝ}
    (hf : AEMeasurable f μ) (hr : ∀ᵐ ω ∂μ, f ω ∈ Icc 0 1)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : Integrable (fun ω => φ (f ω)) μ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hφ.norm.continuousOn
  apply (integrable_const M).mono' (hφ.measurable.comp_aemeasurable hf).aestronglyMeasurable
  filter_upwards [hr] with ω hω
  exact hM (mem_image_of_mem _ hω)

private theorem integrable_sq_sub_of_ae_unitInterval {f g : Ω → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfr : ∀ᵐ ω ∂μ, f ω ∈ Icc 0 1) (hgr : ∀ᵐ ω ∂μ, g ω ∈ Icc 0 1) :
    Integrable (fun ω => (f ω - g ω) ^ 2) μ := by
  apply (integrable_const (1 : ℝ)).mono' ((hf.sub hg).pow_const 2).aestronglyMeasurable
  filter_upwards [hfr, hgr] with ω hfω hgω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f ω - g ω)^2 ≤ 1
  exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith [hfω.1, hgω.2],
    by linarith [hfω.2, hgω.1]⟩)

theorem binaryEntropy_condExp_gap (μ : Measure[m] Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ m) {B : Ω → ℝ}
    (hB : AEMeasurable B μ) (hBr : ∀ᵐ ω ∂μ, B ω ∈ Icc 0 1) :
    (2 / Real.log 2) * (∫ ω, (B ω - μ[B | G] ω) ^ 2 ∂μ) ≤
      (∫ ω, binaryEntropy (μ[B | G] ω) ∂μ) - (∫ ω, binaryEntropy (B ω) ∂μ) := by
  let _ : MeasurableSpace Ω := m
  let C := μ[B | G]
  have hCs : StronglyMeasurable[G] C := stronglyMeasurable_condExp
  have hC : AEMeasurable C μ := (hCs.mono hG).measurable.aemeasurable
  have hBi : Integrable B μ := integrable_comp_of_ae_unitInterval hB hBr continuous_id
  have hCr : ∀ᵐ ω ∂μ, C ω ∈ Icc (0 : ℝ) 1 :=
    Convex.condExp_mem hG hBi isClosed_Icc (convex_Icc 0 1) hBr
  have hB₂ : Integrable (fun ω => B ω ^ 2) μ :=
    integrable_comp_of_ae_unitInterval hB hBr (continuous_id.pow 2)
  have hC₂ : Integrable (fun ω => C ω ^ 2) μ :=
    integrable_comp_of_ae_unitInterval hC hCr (continuous_id.pow 2)
  have hBC : Integrable (C * B) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hC.mul hB).aestronglyMeasurable
    filter_upwards [hBr, hCr] with ω hb hc
    change ‖C ω * B ω‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.1 hb.1)]
    exact (mul_le_mul_of_nonneg_right hc.2 hb.1).trans (by simpa using hb.2)
  -- Pull out the conditional mean to compute the mixed moment.
  have hcross : (∫ ω, C ω * B ω ∂μ) = ∫ ω, C ω ^ 2 ∂μ := calc
    _ = ∫ ω, μ[C * B | G] ω ∂μ := (integral_condExp hG).symm
    _ = _ := integral_congr_ae
      ((condExp_mul_of_stronglyMeasurable_left hCs hBC hBi).mono fun ω hω =>
        hω.trans (pow_two (C ω)).symm)
  have hvariance : (∫ ω, (B ω - C ω)^2 ∂μ) =
      (∫ ω, B ω ^ 2 ∂μ) - (∫ ω, C ω ^ 2 ∂μ) := by
    calc
      _ = ∫ ω, (B ω ^ 2 + C ω ^ 2) - 2 * (C ω * B ω) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
      _ = _ := by
        have hsum : Integrable (fun ω => B ω ^ 2 + C ω ^ 2) μ := hB₂.add hC₂
        have hdouble : Integrable (fun ω => 2 * (C ω * B ω)) μ := hBC.const_mul 2
        rw [integral_sub hsum hdouble, integral_add hB₂ hC₂, integral_const_mul, hcross]
        ring
  let k : ℝ := 2 / Real.log 2
  let φ : ℝ → ℝ := fun t => binaryEntropy t + k * t ^ 2
  have hφ : Continuous φ :=
    continuous_binaryEntropy.add (continuous_const.mul (continuous_id.pow 2))
  have hφB := integrable_comp_of_ae_unitInterval hB hBr hφ
  have hφC := integrable_comp_of_ae_unitInterval hC hCr hφ
  -- Conditional Jensen for the quadratically corrected entropy.
  have hj : (∫ ω, φ (B ω) ∂μ) ≤ ∫ ω, φ (C ω) ∂μ := calc
    _ = ∫ ω, μ[φ ∘ B | G] ω ∂μ := (integral_condExp hG).symm
    _ ≤ _ := integral_mono_ae integrable_condExp hφC
      (ConcaveOn.condExp_map_le hG binaryEntropy_quadratic_concaveOn
        hφ.continuousOn.upperSemicontinuousOn hBr isClosed_Icc hBi hφB)
  have heB := integrable_comp_of_ae_unitInterval hB hBr continuous_binaryEntropy
  have heC := integrable_comp_of_ae_unitInterval hC hCr continuous_binaryEntropy
  change (∫ ω, binaryEntropy (B ω) + k * B ω ^ 2 ∂μ) ≤
    (∫ ω, binaryEntropy (C ω) + k * C ω ^ 2 ∂μ) at hj
  rw [integral_add heB (hB₂.const_mul k), integral_add heC (hC₂.const_mul k),
    integral_const_mul, integral_const_mul] at hj
  change k * (∫ ω, (B ω - C ω)^2 ∂μ) ≤ _
  rw [hvariance]
  linarith

/-- The scalar Jensen gap for the entropy of a random Bernoulli parameter. -/
theorem binaryEntropy_integral_gap (μ : Measure[m] Ω) [IsProbabilityMeasure μ] {B : Ω → ℝ}
    (hB : AEMeasurable B μ) (hBr : ∀ᵐ ω ∂μ, B ω ∈ Icc 0 1) :
    (2 / Real.log 2) * (∫ ω, (B ω - (∫ x, B x ∂μ)) ^ 2 ∂μ) ≤
      binaryEntropy (∫ ω, B ω ∂μ) - (∫ ω, binaryEntropy (B ω) ∂μ) := by
  simpa only [condExp_bot, integral_const, probReal_univ, one_smul] using
    binaryEntropy_condExp_gap μ bot_le hB hBr

theorem binaryEntropy_condExp_eq_of_integral_eq (μ : Measure[m] Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ m) {B : Ω → ℝ}
    (hB : AEMeasurable B μ) (hBr : ∀ᵐ ω ∂μ, B ω ∈ Icc 0 1)
    (heq : (∫ ω, binaryEntropy (μ[B | G] ω) ∂μ) = ∫ ω, binaryEntropy (B ω) ∂μ) :
    ∃ C : Ω → ℝ, Measurable[G] C ∧ B =ᵐ[μ] C := by
  let _ : MeasurableSpace Ω := m
  let C := μ[B | G]
  have hCs : StronglyMeasurable[G] C := stronglyMeasurable_condExp
  have hBi : Integrable B μ := integrable_comp_of_ae_unitInterval hB hBr continuous_id
  have hCr : ∀ᵐ ω ∂μ, C ω ∈ Icc (0 : ℝ) 1 :=
    Convex.condExp_mem hG hBi isClosed_Icc (convex_Icc 0 1) hBr
  have hgap := binaryEntropy_condExp_gap μ hG hB hBr
  rw [heq, sub_self] at hgap
  have hk : 0 < 2 / Real.log 2 := div_pos (by norm_num) log_two_pos
  have hzero : (∫ ω, (B ω - C ω)^2 ∂μ) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hgap hk) (integral_nonneg fun _ => sq_nonneg _)
  have hsq := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => sq_nonneg (B ω - C ω))
    (integrable_sq_sub_of_ae_unitInterval hB (hCs.mono hG).measurable.aemeasurable hBr hCr)).mp hzero
  refine ⟨C, hCs.measurable, ?_⟩
  filter_upwards [hsq] with ω hω
  exact sub_eq_zero.mp (by simpa using hω)

end ConditionalExpectation

end ShiftLimits

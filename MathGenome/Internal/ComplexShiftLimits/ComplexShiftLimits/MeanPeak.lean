import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MeanPeak
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MeanBands
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BandIntegral
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mellin
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Finset MeasureTheory
open scoped Topology ContDiff

namespace ComplexShiftLimits.MeanPeak

noncomputable section

private def line (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

@[simp] private theorem line_re (σ t : ℝ) : (line σ t).re = σ := by
  simp [line, Complex.mul_re]

private theorem continuous_line (σ : ℝ) : Continuous (line σ) := by
  unfold line
  fun_prop

private def coeff (v : ShiftSpec.Phase) (n : ℕ) : ℂ := v n

@[simp] private theorem norm_coeff (v : ShiftSpec.Phase) (n : ℕ) : ‖coeff v n‖ = 1 :=
  Circle.norm_coe _

private theorem phase_term_norm (v : ShiftSpec.Phase) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term (coeff v) (line σ t) n‖ =
      if n = 0 then 0 else (n : ℝ) ^ (-σ) := by
  rw [LSeries.norm_term_eq, line_re, norm_coeff]
  split_ifs with hn
  · rfl
  · rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]

private theorem phase_term_summable (v : ShiftSpec.Phase) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    LSeriesSummable (coeff v) (line σ t) :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => (norm_coeff v n).le) (by simpa using hσ)

private theorem phase_series_bound (v : ShiftSpec.Phase) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries (coeff v) (line σ t)‖ ≤ 1 + 1 / (σ - 1) := by
  have hs := (phase_term_summable v hσ t).norm
  have ha : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici (1 : ℝ)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have hlt : -σ < -1 := by linarith
  have hi := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa only [Nat.cast_one] using ha)
    (integrableOn_Ioi_rpow_of_lt hlt (by norm_num : (0 : ℝ) < ↑(1 : ℕ)))
    (fun x hx => Real.rpow_nonneg (zero_le_one.trans (by simpa only [Nat.cast_one] using Set.mem_Ioi.mp hx |>.le)) _)
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt hlt zero_lt_one] at hi
  have hshift : (∑' n : ℕ, ‖LSeries.term (coeff v) (line σ t) (n + 2)‖) ≤ 1 / (σ - 1) := by
    simp only [phase_term_norm, show ∀ n : ℕ, n + 2 ≠ 0 by omega, ite_false]
    rw [Real.one_rpow, show -σ + 1 = -(σ - 1) by ring, div_neg, ← neg_div, neg_neg] at hi
    simpa only [Nat.reduceAdd, add_assoc] using hi
  calc
    ‖LSeries (coeff v) (line σ t)‖ ≤ ∑' n : ℕ, ‖LSeries.term (coeff v) (line σ t) n‖ :=
      norm_tsum_le_tsum_norm hs
    _ = 1 + ∑' n : ℕ, ‖LSeries.term (coeff v) (line σ t) (n + 2)‖ := by
      rw [← hs.sum_add_tsum_nat_add 2]
      simp [sum_range_succ, phase_term_norm]
    _ ≤ _ := add_le_add_right hshift _

private theorem continuous_cpow_line {x : ℂ} (hx : x ≠ 0) (σ : ℝ) :
    Continuous (fun t => x ^ line σ t) :=
  (continuous_const_cpow' hx).comp (continuous_line σ)

private theorem continuous_term (v : ShiftSpec.Phase) (σ : ℝ) (n : ℕ) :
    Continuous (fun t => LSeries.term (coeff v) (line σ t) n) := by
  by_cases hn : n = 0
  · simpa [hn] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div (continuous_cpow_line (Nat.cast_ne_zero.mpr hn) σ)
      (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))

private theorem measurable_series (v : ShiftSpec.Phase) (σ : ℝ) :
    Measurable (fun t => LSeries (coeff v) (line σ t)) :=
  Measurable.tsum (fun n => (continuous_term v σ n).measurable)

private theorem primeBands_eq (N : ℕ) (a b : ℝ) :
    MeanBandsSpec.primeBand N a b = BandIntegralSpec.primeBand N a b := by
  ext p
  have mem_lower : p ∈ LocalUniformity.primesUpTo ((N : ℝ) ^ a) ↔
      p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ a := by
    simp only [LocalUniformity.primesUpTo, mem_filter, mem_Icc,
      Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_lt.le, h.2⟩, h.1⟩⟩
  constructor
  · intro hp
    obtain ⟨hu, hl⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨hu, lt_of_not_ge (fun hle => hl (mem_lower.mpr ⟨(mem_filter.mp hu).2, hle⟩))⟩
  · intro hp
    obtain ⟨hu, hl⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hu, fun he => hl.not_ge (mem_lower.mp he).2⟩

private theorem prime_of_mem_band {N p : ℕ} {a b : ℝ}
    (hp : p ∈ BandIntegralSpec.primeBand N a b) : p.Prime :=
  (mem_filter.mp (mem_filter.mp hp).1).2

private def polynomial (N : ℕ) (a b : ℝ) (v : ShiftSpec.Phase) (σ t : ℝ) : ℂ :=
  BandIntegralSpec.bandPolynomial N a b (coeff v) (line σ t)

private theorem continuous_polynomial (N : ℕ) (a b : ℝ) (v : ShiftSpec.Phase) (σ : ℝ) :
    Continuous (polynomial N a b v σ) := by
  unfold polynomial BandIntegralSpec.bandPolynomial
  apply continuous_finsetSum
  intro p hp
  exact continuous_const.mul ((continuous_const_cpow'
    (Nat.cast_ne_zero.mpr (prime_of_mem_band hp).ne_zero)).comp (continuous_line σ).neg)

private theorem polynomial_bound (N : ℕ) (a b : ℝ) (v : ShiftSpec.Phase) {σ : ℝ}
    (hσ : 0 ≤ σ) (t : ℝ) :
    ‖polynomial N a b v σ t‖ ≤ (BandIntegralSpec.primeBand N a b).card := by
  unfold polynomial BandIntegralSpec.bandPolynomial
  refine (norm_sum_le _ _).trans ?_
  trans ∑ _p ∈ BandIntegralSpec.primeBand N a b, (1 : ℝ)
  swap
  · simp
  apply sum_le_sum
  intro p hp
  rw [norm_mul, norm_coeff, one_mul, Complex.norm_natCast_cpow_of_pos (prime_of_mem_band hp).pos,
    Complex.neg_re, line_re]
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
    (show (1 : ℝ) ≤ p by exact_mod_cast (prime_of_mem_band hp).one_lt.le) (neg_nonpos.mpr hσ)


private def weight (t : ℝ) : ℝ := 1 / (1 + |t|) ^ 2

private theorem weight_nonneg (t : ℝ) : 0 ≤ weight t := by unfold weight; positivity

private theorem continuous_weight : Continuous weight := by
  unfold weight
  exact continuous_const.div ((continuous_const.add continuous_abs).pow 2)
    (fun _ => by positivity)

private theorem integrable_weight : Integrable weight := by
  have h := integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by simp)
  convert h using 1
  ext t
  rw [weight, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, one_div]

private theorem summable_weight : Summable (fun k : ℤ => weight (k : ℝ)) := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have hn : Summable (fun k : ℕ => weight (k : ℝ)) := by
    convert h using 1
    ext n
    simp [weight, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), add_comm]
  apply Summable.of_nat_of_neg
  · simpa using hn
  · simpa [weight] using hn

private theorem weight_interval (k : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (k : ℝ) (k + 1)) :
    weight t ≤ 4 * weight k := by
  have hb : |(k : ℝ)| ≤ |t| + 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [ht.2, neg_abs_le t]
    · linarith [ht.1, le_abs_self t]
  unfold weight
  have h : 1 + |(k : ℝ)| ≤ 2 * (1 + |t|) := by linarith [abs_nonneg t]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 1 + |(k : ℝ)| by positivity) h 2]

private theorem weighted_square_integrable {P : ℝ → ℂ} (hP : Continuous P)
    {B : ℝ} (hB : ∀ t, ‖P t‖ ≤ B) :
    Integrable (fun t => weight t * ‖P t‖ ^ 2) := by
  refine (integrable_weight.mul_const (B ^ 2)).mono'
    (continuous_weight.mul (hP.norm.pow 2)).aestronglyMeasurable ?_
  exact ae_of_all _ fun t => by
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB _) _) (weight_nonneg _)

private theorem weighted_square_bound {P : ℝ → ℂ} (hP : Continuous P)
    (hI : Integrable (fun t => weight t * ‖P t‖ ^ 2))
    {D : ℝ} (h : ∀ u : ℝ, (∫ t in u..(u + 1), ‖P t‖ ^ 2) ≤ D) :
    (∫ t : ℝ, weight t * ‖P t‖ ^ 2) ≤ 4 * (∑' k : ℤ, weight k) * D := by
  have hs := hI.hasSum_intervalIntegral 0
  simp only [zero_add] at hs
  rw [← hs.tsum_eq]
  have hsum := (summable_weight.mul_left 4).mul_right D
  rw [← summable_weight.tsum_mul_left, ← (summable_weight.mul_left 4).tsum_mul_right]
  apply hs.summable.tsum_le_tsum _ hsum
  intro k
  have hk : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  calc
    _ ≤ ∫ t in (k : ℝ)..((k : ℝ) + 1), (4 * weight k) * ‖P t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hk hI.intervalIntegrable
        ((continuous_const.mul (hP.norm.pow 2)).intervalIntegrable _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_right (weight_interval k ht) (sq_nonneg _)
    _ ≤ 4 * weight k * D := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h _) (by positivity [weight_nonneg k])

private theorem integrable_mul_bounded {K g : ℝ → ℂ} (hK : Integrable K)
    (hg : Measurable g) {B : ℝ} (hB : ∀ t, ‖g t‖ ≤ B) :
    Integrable (fun t => K t * g t) :=
  (hK.norm.mul_const B).mono' (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _))

private theorem term_norm_constant (v : ShiftSpec.Phase) (σ t : ℝ) (n : ℕ) :
    ‖LSeries.term (coeff v) (line σ t) n‖ = ‖LSeries.term (coeff v) (line σ 0) n‖ := by
  simp only [phase_term_norm]

private theorem integrable_mul_term {K : ℝ → ℂ} (hK : Integrable K)
    (v : ShiftSpec.Phase) (σ : ℝ) (n : ℕ) :
    Integrable (fun t => K t * LSeries.term (coeff v) (line σ t) n) :=
  integrable_mul_bounded hK (continuous_term v σ n).measurable
    (fun t => (term_norm_constant v σ t n).le)

private theorem integrable_mul_series {K : ℝ → ℂ} (hK : Integrable K)
    (v : ShiftSpec.Phase) {σ : ℝ} (hσ : 1 < σ) :
    Integrable (fun t => K t * LSeries (coeff v) (line σ t)) :=
  integrable_mul_bounded hK (measurable_series v σ) (phase_series_bound v hσ)

private theorem exchange_series {K : ℝ → ℂ} (hK : Integrable K)
    (v : ShiftSpec.Phase) {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ∫ t : ℝ, K t * LSeries.term (coeff v) (line σ t) n) =
      ∫ t : ℝ, K t * LSeries (coeff v) (line σ t) := by
  suffices hs : Summable (fun n : ℕ => ∫ t : ℝ, ‖K t * LSeries.term (coeff v) (line σ t) n‖) by
    rw [integral_tsum_of_summable_integral_norm (integrable_mul_term hK v σ) hs]
    simp only [LSeries, tsum_mul_left]
  simp_rw [norm_mul, term_norm_constant v σ _ _, integral_mul_const]
  exact ((phase_term_summable v hσ 0).norm).mul_left _

private theorem cpow_cutoff (N p q l : ℕ) (s : ℂ) :
    (((p : ℝ) * q * l / N : ℝ) : ℂ) ^ (-s) =
      (N : ℂ) ^ s * ((p : ℂ) ^ s)⁻¹ * ((q : ℂ) ^ s)⁻¹ * ((l : ℂ) ^ s)⁻¹ := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg N),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg l),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)]
  push_cast
  simp only [Complex.cpow_neg, div_eq_mul_inv, inv_inv]
  ring

private theorem smooth_complex_weight {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (hs : tsupport W ⊆ Set.Ioo 0 1) :
    IsSmoothMellinWeight (fun x => (W x : ℂ)) := by
  refine ⟨(Complex.ofRealCLM.contDiff.comp hW).contDiffOn, ?_⟩
  by_cases hne : (tsupport W).Nonempty
  · obtain ⟨a, ha, hamin⟩ := hc.exists_isMinOn hne continuous_id.continuousOn
    refine ⟨a, 1, (hs ha).1, ?_⟩
    intro x hx
    have hw : W x ≠ 0 := by
      intro hz
      apply hx
      by_cases h : x ∈ Set.Ioi (0 : ℝ) <;> simp [Set.indicator, h, hz]
    have hx' := subset_tsupport W hw
    exact ⟨hamin hx', (hs hx').2.le⟩
  · refine ⟨1, 1, zero_lt_one, ?_⟩
    intro x hx
    exfalso
    apply hne
    refine ⟨x, subset_tsupport W ?_⟩
    intro hz
    apply hx
    by_cases h : x ∈ Set.Ioi (0 : ℝ) <;> simp [Set.indicator, h, hz]

private def kernel (W : ℝ → ℝ) (N : ℕ) (σ t : ℝ) : ℂ :=
  mellin (fun x => (W x : ℂ)) (line σ t) * (N : ℂ) ^ line σ t

private theorem integrable_kernel {W : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {σ : ℝ} (hW : IsSmoothMellinWeight (fun x => (W x : ℂ))) :
    Integrable (kernel W N σ) := by
  have hK : Integrable (fun t => mellin (fun x => (W x : ℂ)) (line σ t)) :=
    (smoothWeightInversion _ hW σ).2.1
  refine integrable_mul_bounded hK (continuous_cpow_line (Nat.cast_ne_zero.mpr hN.ne') _).measurable
    (B := (N : ℝ) ^ σ) (fun t => ?_)
  rw [Complex.norm_natCast_cpow_of_pos hN, line_re]

private theorem polynomial_eq_terms (N : ℕ) (a b : ℝ) (v : ShiftSpec.Phase) (σ t : ℝ) :
    polynomial N a b v σ t =
      ∑ p ∈ BandIntegralSpec.primeBand N a b, LSeries.term (coeff v) (line σ t) p := by
  unfold polynomial BandIntegralSpec.bandPolynomial
  apply sum_congr rfl
  intro p hp
  rw [LSeries.term_of_ne_zero (prime_of_mem_band hp).ne_zero, Complex.cpow_neg, div_eq_mul_inv]

private theorem band_inversion {W : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {a b c σ : ℝ} (hσ : 1 < σ) (hS : tsupport W ⊆ Set.Ioo 0 1)
    (hW : IsSmoothMellinWeight (fun x => (W x : ℂ))) (v : ShiftSpec.Phase) :
    MeanBandsSpec.bandSum W v N a b c =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        kernel W N σ t * polynomial N a b v σ t * polynomial N b c v σ t *
          LSeries (coeff v) (line σ t) := by
  let P := BandIntegralSpec.primeBand N a b
  let Q := BandIntegralSpec.primeBand N b c
  let A (n : ℕ) (t : ℝ) := LSeries.term (coeff v) (line σ t) n
  let F (t : ℝ) := LSeries (coeff v) (line σ t)
  let K := kernel W N σ
  have hK : Integrable K := integrable_kernel hN hW
  have hpq (p q : ℕ) : Integrable (fun t => K t * A p t * A q t) :=
    integrable_mul_term (integrable_mul_term hK v σ p) v σ q
  have hF p q : Integrable (fun t => K t * A p t * A q t * F t) :=
    integrable_mul_series (hpq p q) v hσ
  have he :
      (∫ t : ℝ, K t * polynomial N a b v σ t * polynomial N b c v σ t * F t) =
        ∑ p ∈ P, ∑ q ∈ Q, ∫ t : ℝ, K t * A p t * A q t * F t := by
    simp only [polynomial_eq_terms, mul_sum, sum_mul]
    change (∫ t, ∑ q ∈ Q, ∑ p ∈ P, K t * A p t * A q t * F t) = _
    rw [integral_finsetSum Q (fun q _ => integrable_finsetSum P (fun p _ => hF p q))]
    rw [sum_comm (s := P)]
    exact sum_congr rfl (fun q _ => integral_finsetSum P (fun p _ => hF p q))
  rw [MeanBands.bandSum_eq_tsum hN hS, primeBands_eq N a b, primeBands_eq N b c,
    he, smul_sum]
  apply sum_congr rfl
  intro p hp
  rw [smul_sum]
  apply sum_congr rfl
  intro q hq
  rw [← exchange_series (hpq p q) v hσ, ← tsum_const_smul'']
  congr 1
  funext l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hzero : W 0 = 0 := by
      by_contra hz
      exact (lt_irrefl (0 : ℝ)) (hS (subset_tsupport W hz)).1
    simp [hzero, A]
  · have hp' := (prime_of_mem_band hp).pos
    have hq' := (prime_of_mem_band hq).pos
    have hx : 0 < (p : ℝ) * q * l / N := by positivity
    have hinv := (smoothWeightInversion _ hW σ).2.2 _ hx
    have heq (t : ℝ) :
        K t * A p t * A q t * A l t =
          ((p : ℝ) * q * l / N : ℝ) ^ (-line σ t) *
            mellin (fun x => (W x : ℂ)) (line σ t) * (coeff v p * coeff v q * coeff v l) := by
      rw [cpow_cutoff]
      simp only [K, kernel, A, LSeries.term_of_ne_zero hp'.ne',
        LSeries.term_of_ne_zero hq'.ne', LSeries.term_of_ne_zero hl.ne', div_eq_mul_inv]
      ring
    change coeff v p * coeff v q * coeff v l * (W ((p : ℝ) * q * l / N) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, K t * A p t * A q t * A l t)
    simp_rw [heq]
    rw [integral_mul_const, ← smul_mul_assoc]
    change _ = mellinInv σ (mellin (fun x => (W x : ℂ))) _ * _
    rw [hinv.2]
    ring

private theorem cutoff_cpow_norm (N : ℕ) (hN : 0 < N) (hlog : 0 < Real.log (N : ℝ))
    (t : ℝ) :
    ‖(N : ℂ) ^ line (1 + 1 / Real.log (N : ℝ)) t‖ = Real.exp 1 * (N : ℝ) := by
  rw [Complex.norm_natCast_cpow_of_pos hN, line_re,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr hN), mul_add, mul_one, mul_one_div_cancel hlog.ne',
    Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hN), mul_comm]

private theorem bandSum_bound {W : ℝ → ℝ} {N : ℕ} (hN : 0 < N)
    {a b c : ℝ} (hS : tsupport W ⊆ Set.Ioo 0 1)
    (hW : IsSmoothMellinWeight (fun x => (W x : ℂ))) (v : ShiftSpec.Phase)
    (hlog : 0 < Real.log (N : ℝ)) {C η D₁ D₂ : ℝ} (hC : 0 ≤ C) (hη : 0 < η)
    (hdecay : ∀ t : ℝ, ‖mellin (fun x => (W x : ℂ))
      (line (1 + 1 / Real.log (N : ℝ)) t)‖ ≤ C / (1 + |t|) ^ 3)
    (hseries : ∀ t : ℝ, ‖LSeries (coeff v) (line (1 + 1 / Real.log (N : ℝ)) t)‖ ≤
      η * Real.log (N : ℝ) * (1 + |t|))
    (hunit₁ : ∀ u : ℝ, (∫ t in u..(u + 1),
      ‖polynomial N a b v (1 + 1 / Real.log (N : ℝ)) t‖ ^ 2) ≤ D₁)
    (hunit₂ : ∀ u : ℝ, (∫ t in u..(u + 1),
      ‖polynomial N b c v (1 + 1 / Real.log (N : ℝ)) t‖ ^ 2) ≤ D₂) :
    ‖MeanBandsSpec.bandSum W v N a b c‖ ≤
      (Real.exp 1 * (N : ℝ) * C * η * Real.log (N : ℝ)) *
        (4 * (∑' k : ℤ, weight k) * (D₁ + D₂)) := by
  let σ := 1 + 1 / Real.log (N : ℝ)
  have hσ : 1 < σ := lt_add_of_pos_right 1 (one_div_pos.mpr hlog)
  let P := polynomial N a b v σ
  let Q := polynomial N b c v σ
  let G (t : ℝ) := kernel W N σ t * P t * Q t * LSeries (coeff v) (line σ t)
  let R (t : ℝ) := weight t * ‖P t‖ ^ 2 + weight t * ‖Q t‖ ^ 2
  let B := Real.exp 1 * (N : ℝ) * C * η * Real.log (N : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp := continuous_polynomial N a b v σ
  have hq := continuous_polynomial N b c v σ
  have hpb := polynomial_bound N a b v (by linarith : 0 ≤ σ)
  have hqb := polynomial_bound N b c v (by linarith : 0 ≤ σ)
  have hIP := weighted_square_integrable hp hpb
  have hIQ := weighted_square_integrable hq hqb
  have hG : Integrable G := integrable_mul_series
    (integrable_mul_bounded (integrable_mul_bounded (integrable_kernel hN hW)
      hp.measurable hpb) hq.measurable hqb) v hσ
  have hR : Integrable R := hIP.add hIQ
  have hIR : (∫ t : ℝ, R t) ≤ 4 * (∑' k : ℤ, weight k) * (D₁ + D₂) := by
    change (∫ t : ℝ, (fun x => weight x * ‖P x‖ ^ 2) t +
      (fun x => weight x * ‖Q x‖ ^ 2) t) ≤ _
    rw [integral_add hIP hIQ, mul_add]
    exact add_le_add (weighted_square_bound hp hIP hunit₁) (weighted_square_bound hq hIQ hunit₂)
  have hGR (t : ℝ) : ‖G t‖ ≤ B * R t := by
    have ht : 0 < 1 + |t| := by positivity
    have hprod : ‖P t‖ * ‖Q t‖ ≤ ‖P t‖ ^ 2 + ‖Q t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖P t‖ - ‖Q t‖), sq_nonneg ‖P t‖, sq_nonneg ‖Q t‖]
    calc
      ‖G t‖ =
          ‖mellin (fun x => (W x : ℂ)) (line σ t)‖ *
            ‖LSeries (coeff v) (line σ t)‖ *
              (Real.exp 1 * (N : ℝ)) * (‖P t‖ * ‖Q t‖) := by
        simp only [G, kernel, norm_mul, σ, cutoff_cpow_norm N hN hlog]
        ring
      _ ≤ (C / (1 + |t|) ^ 3) * (η * Real.log (N : ℝ) * (1 + |t|)) *
            (Real.exp 1 * (N : ℝ)) * (‖P t‖ ^ 2 + ‖Q t‖ ^ 2) := by
        gcongr
        · exact hdecay t
        · exact hseries t
      _ = B * R t := by
        dsimp [B, R, weight]
        field_simp [ht.ne']
  rw [band_inversion hN hσ hS hW v]
  change ‖(1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, G t)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr Real.two_pi_pos.le)]
  have hπ : (1 : ℝ) / (2 * Real.pi) ≤ 1 :=
    (div_le_iff₀ Real.two_pi_pos).mpr (by linarith [Real.one_le_pi_div_two])
  calc
    _ ≤ ‖∫ t : ℝ, G t‖ := mul_le_of_le_one_left (norm_nonneg _) hπ
    _ ≤ ∫ t : ℝ, ‖G t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, B * R t := integral_mono hG.norm (hR.const_mul B) hGR
    _ = B * (∫ t : ℝ, R t) := integral_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hIR hB

/-- A phase with a large ordinary mean has a bounded-frequency Dirichlet-series peak. -/
theorem meanPeak : MeanPeakSpec.meanPeakStatement := by
  intro δ hδ
  let d := min δ 1
  have hd : 0 < d := lt_min hδ zero_lt_one
  obtain ⟨W, _, a, b, c, NW, hWdiff, hWcompact, hWsupport, _, _, _, _,
    ha, hab, hbc, hc, _, hW⟩ := MeanBands.meanBands d hd (min_le_right _ _)
  have hWd := smooth_complex_weight hWdiff hWcompact hWsupport
  obtain ⟨C, hC, hdecay⟩ := smoothWeightDecay _ hWd 1 2 3
  obtain ⟨C₁, N₁, hC₁, hN₁, hB₁⟩ := bandIntegral a b ha hab (hbc.trans hc)
  obtain ⟨C₂, N₂, hC₂, _, hB₂⟩ := bandIntegral b c (ha.trans hab) hbc hc
  let l₁ := Real.log (b / a) / 2
  let l₂ := Real.log (c / b) / 2
  have hl₁ : 0 < l₁ := half_pos (Real.log_pos ((one_lt_div₀ ha).mpr hab))
  have hl₂ : 0 < l₂ := half_pos (Real.log_pos ((one_lt_div₀ (ha.trans hab)).mpr hbc))
  have ht₁ : ∀ᶠ N : ℕ in atTop, l₁ < MeanBandsSpec.bandMass N a b :=
    (MeanBands.bandMassTendsto a b ha hab).eventually_const_lt (by dsimp [l₁] at *; linarith)
  have ht₂ : ∀ᶠ N : ℕ in atTop, l₂ < MeanBandsSpec.bandMass N b c :=
    (MeanBands.bandMassTendsto b c (ha.trans hab) hbc).eventually_const_lt
      (by dsimp [l₂] at *; linarith)
  have htlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht₁.and (ht₂.and (htlog.and
    ((eventually_ge_atTop NW).and ((eventually_ge_atTop N₁).and (eventually_ge_atTop N₂))))))
  let D := 4 * (∑' k : ℤ, weight k) * (C₁ + C₂)
  have hD : 0 ≤ D := by
    dsimp [D]
    have hs : 0 ≤ ∑' k : ℤ, weight k := tsum_nonneg (fun k : ℤ => weight_nonneg k)
    positivity
  let m := d * l₁ * l₂ / 2
  have hm : 0 < m := by dsimp [m]; positivity
  let η := m / (2 * Real.exp 1 * (C + 1) * (D + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  let T := 2 / η
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨η, T, N₀, hη, hT, hN₁.trans (hN₀ N₀ le_rfl).2.2.2.2.1, ?_⟩
  intro N hN v hv
  obtain ⟨hm₁, hm₂, hL, hNW, hN1, hN2⟩ := hN₀ N hN
  have hNpos : 0 < N := by omega
  let L := Real.log (N : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let σ := 1 + 1 / L
  have hσ : 1 < σ := lt_add_of_pos_right 1 (one_div_pos.mpr hLpos)
  have hσ₂ : σ ≤ 2 := by
    dsimp [σ]
    linarith [(div_le_iff₀ hLpos).mpr (show (1 : ℝ) ≤ 1 * L by simpa using hL)]
  have hmean : d * (N : ℝ) ≤ ‖∑ n ∈ Icc 1 N, (v n : ℂ)‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left δ 1) (Nat.cast_nonneg N)).trans hv
  have hlower : m * (N : ℝ) ≤ ‖MeanBandsSpec.bandSum W v N a b c‖ := by
    refine le_trans ?_ ((hW N hNW).2.2 v hmean)
    dsimp [m]
    calc
      d * l₁ * l₂ / 2 * (N : ℝ) = d * l₁ * l₂ * (N : ℝ) / 2 := by ring
      _ ≤ _ := by gcongr; positivity [hl₁.trans hm₁]
  change ∃ t : ℝ, |t| ≤ T ∧ η * L ≤ ‖LSeries (coeff v) (line σ t)‖
  by_contra! hpeak
  -- The linear loss outside [-T,T] consumes one power of Mellin decay.
  have hseries (t : ℝ) : ‖LSeries (coeff v) (line σ t)‖ ≤ η * L * (1 + |t|) := by
    by_cases ht : |t| ≤ T
    · exact (hpeak t ht).le.trans (le_mul_of_one_le_right (by positivity)
        (by linarith [abs_nonneg t]))
    · have htail : 2 ≤ η * |t| := by
        have hh : 2 / η ≤ |t| := (lt_of_not_ge ht).le
        rw [div_le_iff₀ hη, mul_comm] at hh
        exact hh
      have hbnd := phase_series_bound v hσ t
      have hrecip : 1 / (σ - 1) = L := by
        rw [show σ - 1 = 1 / L by dsimp [σ]; ring, one_div_one_div]
      rw [hrecip] at hbnd
      calc
        _ ≤ 1 + L := hbnd
        _ ≤ 2 * L := by linarith
        _ ≤ (η * |t|) * L := mul_le_mul_of_nonneg_right htail hLpos.le
        _ ≤ _ := by nlinarith [mul_nonneg hη.le hLpos.le]
  have hupper := bandSum_bound hNpos hWsupport hWd v hLpos hC hη
    (fun t => hdecay σ ⟨hσ.le, hσ₂⟩ t) hseries
    (hB₁ N hN1 (coeff v) (fun p _ => (norm_coeff v p).le))
    (hB₂ N hN2 (coeff v) (fun p _ => (norm_coeff v p).le))
  have htotal :
      (Real.exp 1 * (N : ℝ) * C * η * L) *
        (4 * (∑' k : ℤ, weight k) * (C₁ / L + C₂ / L)) =
      (Real.exp 1 * C * η * D) * (N : ℝ) := by
    dsimp [D]
    field_simp [hLpos.ne']
  rw [htotal] at hupper
  have hsmall : Real.exp 1 * C * η * D ≤ m / 2 := by
    have he : Real.exp 1 * (C + 1) * (D + 1) * η = m / 2 := by
      dsimp [η]
      field_simp
    calc
      _ = Real.exp 1 * C * D * η := by ring
      _ ≤ Real.exp 1 * (C + 1) * (D + 1) * η := by gcongr <;> linarith
      _ = _ := he
  have hh := hlower.trans (hupper.trans (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg N)))
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (by linarith : m / 2 < m) (Nat.cast_pos.mpr hNpos))) hh

end
end ComplexShiftLimits.MeanPeak

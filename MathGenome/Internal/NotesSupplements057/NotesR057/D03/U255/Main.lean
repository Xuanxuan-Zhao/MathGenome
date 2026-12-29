import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U255.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D03.U255.Majorant
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch13.Reciprocal

/-! R057-D03-255. Quantitative inversion at a prescribed radius. -/
open SingleVariableAnalysis SingleVariableAnalysis.Composition SingleVariableAnalysis.Reciprocal
namespace NotesR057.D03.U255
variable {K : Type*} [RCLike K] (a : ℕ → K)

private theorem normalized {s : ℝ} (ha : Summable (fun j => ‖a j‖ * s^j)) :
    Summable (fun j => ‖b a j‖ * s^j) := by
  simpa only [b, norm_mul, norm_neg, mul_assoc] using ha.mul_left ‖(a 0)⁻¹‖

private theorem shrink {s : ℝ} (hs : 0 < s) (ha : Summable (fun j => ‖a j‖ * s^j)) :
    Summable (fun j : ℕ => (‖a (j+1)‖ / ‖a 0‖) * s^(j+1)) ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ V a r ≤ (r/s)*V a s ∧ (r/s)*V a s < 1 := by
  constructor
  · simpa only [div_eq_mul_inv, mul_right_comm _ ‖a 0‖⁻¹] using
      ((summable_nat_add_iff 1).mpr ha).mul_right ‖a 0‖⁻¹
  have hn : 0 ≤ V a s := majorant_nonneg _ hs.le
  let r := s / (V a s + 1)
  have hr : 0 < r := by unfold r; positivity
  have hrs : r ≤ s := div_le_self hs.le (by linarith)
  refine ⟨r, hr, hrs, majorant_le _ hs hr.le hrs (normalized a ha), ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hs]
  have he : r * (V a s + 1) = s := div_mul_cancel₀ _ (by positivity)
  linarith

private theorem compare_terms {r : ℝ} (h : K) (hh : ‖h‖ ≤ r) (k : ℕ) :
    ‖a k * h^k‖ ≤ ‖a k‖ * r^k := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hh k) (norm_nonneg _)

variable {r : ℝ} (h0 : a 0 ≠ 0) (hr : 0 < r)
  (ha : Summable (fun j => ‖a j‖ * r^j)) (hv : V a r < 1)

include h0 hr ha hv in
private theorem disk (h : K) (hh : ‖h‖ ≤ r) :
    ∃ F : K, F ≠ 0 ∧ HasSum (fun n => a n * h^n) F ∧
      0 < ‖a 0‖ * (1 - V a r) ∧ ‖a 0‖ * (1 - V a r) ≤ ‖F‖ ∧
      HasSum (fun n => q a n * h^n) F⁻¹ := by
  have hb := majorant_summable _ hr.le le_rfl (normalized a ha)
  have ht := monomial_summable _ hb h hh
  let v := ∑' j, positivePart (b a) j * h^j
  have hle : ‖v‖ ≤ V a r :=
    (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (compare_terms _ h hh) hb)
  have hpos := mul_pos (norm_pos_iff.mpr h0) (sub_pos.mpr hv)
  have lower : ‖a 0‖ * (1 - V a r) ≤ ‖a 0 * (1-v)‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (sub_le_sub_left hle 1).trans (by simpa using norm_sub_norm_le (1 : K) v)
  refine ⟨_, norm_pos_iff.mp (hpos.trans_le lower), ?_, hpos, lower, ?_⟩
  · rw [mul_sub, mul_one]
    refine ((hasSum_ite_eq (0 : ℕ) (a 0)).sub
      (ht.of_norm.hasSum.mul_left (a 0))).congr_fun ?_
    intro n
    by_cases hn : n = 0
    · simp [hn, positivePart]
    · simp [hn, positivePart, b, ← mul_assoc, h0]
  · have hg := hasSum_geometric_of_lt_one (majorant_nonneg (b a) hr.le) hv
    have he := (Composition.evaluate (fun _ => (1 : K)) (b a) hr.le hb
      (by simpa only [norm_one, one_mul] using hg.summable) h hh).2
    have geom := hasSum_geometric_of_norm_lt_one (hle.trans_lt hv)
    rw [mul_inv]
    simpa only [q, mul_assoc, one_mul, v, geom.tsum_eq] using he.mul_left (a 0)⁻¹

include h0 hr ha hv in
private theorem convolution (h : K) (hh : ‖h‖ ≤ r) :
    HasSum (fun n => (∑ j ∈ Finset.range (n+1), a j * q a (n-j)) * h^n) 1 := by
  obtain ⟨F, hn, hf, _, _, hq⟩ := disk a h0 hr ha hv h hh
  simpa only [mul_inv_cancel₀ hn] using product_hasSum a (q a) h F F⁻¹
    (monomial_summable _ ha h hh)
    (monomial_summable _ (q_bound a h0 r hr ha hv).1 h hh) hf hq


theorem real_reciprocal_bounds : expected_real_reciprocal_bounds := by
  intro a c _ h0
  constructor
  · intro s hs hsR
    exact shrink a hs (Recentering.real_majorant a s hs.le hsR)
  intro r hr hrR hv
  have ha := Recentering.real_majorant a r hr.le hrR
  obtain ⟨hs, hu⟩ := q_bound a h0 r hr ha hv
  let p := fun n => ∑ j ∈ Finset.range (n+1), a j * q a (n-j)
  have hp : p = (fun n => if n = 0 then 1 else 0) := by
    apply real_powerSeries_coefficients_unique p _ 0 (fun _ => 1)
    · refine ⟨r, hr, fun x hx => ?_⟩
      have hh : ‖x‖ ≤ r := by
        simpa only [Real.norm_eq_abs, sub_zero] using hx.le
      change RealPowerSeriesHasSum p 0 x 1
      unfold RealPowerSeriesHasSum realPowerSeriesTerm
      simpa only [sub_zero, p] using
        real_series_hasSum_of_hasSum (convolution a h0 hr ha hv x hh)
    · refine ⟨r, hr, fun x _ => ?_⟩
      change RealPowerSeriesHasSum (fun n => if n = 0 then 1 else 0) 0 x 1
      unfold RealPowerSeriesHasSum realPowerSeriesTerm
      simpa only [sub_zero] using
        real_series_hasSum_of_hasSum (unit_hasSum x)
  obtain ⟨hz, hk⟩ := coefficients_of_product a (q a) h0 (fun n => congrFun hp n)
  refine ⟨real_radius_lower_bound _ _ hr.le hs, hz, hk, hs, hu, ?_⟩
  intro h hh
  obtain ⟨F, hn, hf, hpos, hl, hq⟩ := disk a h0 hr ha hv h hh
  have hab := monomial_summable _ hs h hh
  refine ⟨F, hn, ?_, hpos, hl, ?_, ?_, hab.tsum_le_tsum (compare_terms _ h hh) hs⟩
  · unfold RealPowerSeriesHasSum realPowerSeriesTerm
    simpa only [add_sub_cancel_left] using
      real_series_hasSum_of_hasSum hf
  · unfold RealPowerSeriesHasSum realPowerSeriesTerm
    simpa only [add_sub_cancel_left, one_div] using
      real_series_hasSum_of_hasSum hq
  · unfold RealPowerSeriesAbsolutelyConverges
    simp only [realPowerSeriesTerm, add_sub_cancel_left]
    exact ⟨_, real_series_hasSum_of_hasSum hab.hasSum⟩


theorem complex_reciprocal_bounds : expected_complex_reciprocal_bounds := by
  intro a c _ h0
  constructor
  · intro s hs hsR
    exact shrink a hs (Recentering.complex_majorant a s hs.le hsR)
  intro r hr hrR hv
  have ha := Recentering.complex_majorant a r hr.le hrR
  obtain ⟨hs, hu⟩ := q_bound a h0 r hr ha hv
  let p := fun n => ∑ j ∈ Finset.range (n+1), a j * q a (n-j)
  have hp : p = (fun n => if n = 0 then 1 else 0) := by
    apply complex_powerSeries_coefficients_unique p _ 0 (fun _ => 1)
    · refine ⟨r, hr, fun x hx => ?_⟩
      have hh : ‖(x : ℂ)‖ ≤ r := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, sub_zero] using hx.le
      change ComplexPowerSeriesHasSum p 0 (x : ℂ) 1
      unfold ComplexPowerSeriesHasSum complexPowerSeriesTerm
      simpa only [Complex.ofReal_zero, sub_zero, p] using
        complex_series_hasSum_of_hasSum (convolution a h0 hr ha hv (x : ℂ) hh)
    · refine ⟨r, hr, fun x _ => ?_⟩
      change ComplexPowerSeriesHasSum (fun n => if n = 0 then 1 else 0) 0 (x : ℂ) 1
      unfold ComplexPowerSeriesHasSum complexPowerSeriesTerm
      simpa only [Complex.ofReal_zero, sub_zero] using
        complex_series_hasSum_of_hasSum (unit_hasSum (x : ℂ))
  obtain ⟨hz, hk⟩ := coefficients_of_product a (q a) h0 (fun n => congrFun hp n)
  refine ⟨complex_radius_lower_bound _ _ hr.le hs, hz, hk, hs, hu, ?_⟩
  intro h hh
  obtain ⟨F, hn, hf, hpos, hl, hq⟩ := disk a h0 hr ha hv h hh
  have hab := monomial_summable _ hs h hh
  refine ⟨F, hn, ?_, hpos, hl, ?_, ?_, hab.tsum_le_tsum (compare_terms _ h hh) hs⟩
  · unfold ComplexPowerSeriesHasSum complexPowerSeriesTerm
    simpa only [add_sub_cancel_left] using
      complex_series_hasSum_of_hasSum hf
  · unfold ComplexPowerSeriesHasSum complexPowerSeriesTerm
    simpa only [add_sub_cancel_left, one_div] using
      complex_series_hasSum_of_hasSum hq
  · unfold ComplexPowerSeriesAbsolutelyConverges
    simp only [complexPowerSeriesTerm, add_sub_cancel_left]
    exact ⟨_, real_series_hasSum_of_hasSum hab.hasSum⟩

end NotesR057.D03.U255

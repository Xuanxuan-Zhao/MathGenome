import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant
import Mathlib.Tactic.Linarith

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.Quant

noncomputable section

abbrev temperatureFilter := @QuantSpec.temperatureFilter
abbrev QBound := @QuantSpec.QBound
abbrev Negligible := @QuantSpec.Negligible
abbrev Subpower := @QuantSpec.Subpower
abbrev GrowthRegime := @QuantSpec.GrowthRegime
abbrev PrimeBandLaw := QuantSpec.PrimeBandLaw
abbrev LocalScale := @QuantSpec.LocalScale
abbrev PreviousPrimeBand := @QuantSpec.PreviousPrimeBand
abbrev locationRange := QuantSpec.locationRange
abbrev IntervalRegime := @QuantSpec.IntervalRegime
abbrev locationMeasure := QuantSpec.locationMeasure
abbrev currentWeight := QuantSpec.currentWeight
abbrev previousWeight := QuantSpec.previousWeight

theorem current_weight_formula : QuantSpec.currentWeightFormulaStatement :=
  primeDrawWeight_one

theorem previous_weight_formula : QuantSpec.previousWeightFormulaStatement :=
  ⟨fun _ => rfl, primeDrawWeight_two⟩

theorem previous_weight_dilation : QuantSpec.previousWeightDilationStatement := by
  intro P primes ν old hprimes hold p hp n
  cases old with
  | none => rfl
  | some data =>
    obtain ⟨band, law⟩ := data
    obtain ⟨hdisjoint, hprime⟩ := hold band law rfl
    apply primeDrawWeight_coprime_dilation
    intro r hr
    apply (Nat.coprime_primes (hprime r hr) (hprimes.2 p hp).1).mpr
    intro heq
    exact Finset.disjoint_left.mp hdisjoint hp (heq ▸ hr)

theorem residue_coordinate : QuantSpec.residueCoordinateStatement := by
  intro I n
  simp only [ShortInterval.integers, Finset.mem_Ioc, Int.card_Ioc, initialSegment, Finset.mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨(n - ⌊I.v⌋).toNat, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨i, ⟨hl, hu⟩, rfl⟩
    omega

variable {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}

private theorem log_log_h_bounds (hs : GrowthRegime l t h P) :
    ∀ᶠ i in l, (Real.log (t i)) ^ 2 / 2 ≤ Real.log (Real.log (h i)) ∧
      Real.log (Real.log (h i)) ≤ 2 * (Real.log (t i)) ^ 2 := by
  have hratio := tendsto_order.mp hs.2.2.1
  filter_upwards [(Real.tendsto_log_atTop.comp hs.1).eventually_gt_atTop 0,
    hratio.1 (1 / 2) (by norm_num), hratio.2 2 (by norm_num)] with i ht hlo hhi
  change 0 < Real.log (t i) at ht
  have hlo' := (lt_div_iff₀ (sq_pos_of_pos ht)).mp hlo
  have hhi' := (div_lt_iff₀ (sq_pos_of_pos ht)).mp hhi
  exact ⟨by linarith, hhi'.le⟩

private theorem log_log_P_bounds (hs : GrowthRegime l t h P) :
    ∀ᶠ i in l, t i / 2 ≤ Real.log (Real.log (P i)) ∧
      Real.log (Real.log (P i)) ≤ 2 * t i := by
  obtain ⟨K, hK, herr⟩ := hs.2.2.2
  have hsqrt := Real.tendsto_sqrt_atTop.comp hs.1
  filter_upwards [herr, hs.1.eventually_ge_atTop 0,
    hsqrt.eventually_ge_atTop 1, hsqrt.eventually_ge_atTop (4 * K)] with i he ht hs1 hsK
  change 1 ≤ Real.sqrt (t i) at hs1
  change 4 * K ≤ Real.sqrt (t i) at hsK
  have hs2 := Real.sq_sqrt ht
  have hprod := mul_nonneg (Real.sqrt_nonneg (t i)) (sub_nonneg.mpr hsK)
  have hsum := mul_nonneg hK (sub_nonneg.mpr hs1)
  obtain ⟨he₁, he₂⟩ := abs_le.mp he
  constructor <;> nlinarith

private theorem log_P_tendsto (hs : GrowthRegime l t h P) :
    Tendsto (fun i => Real.log (P i)) l atTop := by
  apply tendsto_atTop_mono' l _ (Real.tendsto_exp_atTop.comp (hs.1.atTop_div_const two_pos))
  filter_upwards [log_log_P_bounds hs, hs.2.1] with i hi hp
  exact (Real.exp_le_exp.mpr hi.1).trans_eq (Real.exp_log (Real.log_pos hp.2))

private theorem log_h_le_exp (hs : GrowthRegime l t h P) :
    ∀ᶠ i in l, Real.log (h i) ≤ Real.exp (t i / 4) := by
  have hsmall : Tendsto (fun i => (Real.log (t i)) ^ (2 : ℕ) / t i) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, ← Real.rpow_natCast, Nat.cast_ofNat] using
      ((isLittleO_log_rpow_rpow_atTop 2 zero_lt_one).tendsto_div_nhds_zero.comp hs.1)
  filter_upwards [log_log_h_bounds hs, hs.2.1, hs.1.eventually_gt_atTop 0,
    (tendsto_order.mp hsmall).2 (1 / 8) (by norm_num)] with i hb hh ht hi
  have hpow := (div_lt_iff₀ ht).mp hi
  rw [← Real.exp_log (Real.log_pos hh.1)]
  exact Real.exp_le_exp.mpr (hb.2.trans (by linarith))

theorem short_length_subpower : QuantSpec.shortLengthSubpowerStatement := by
  intro ι l t h P hs
  refine ⟨hs.2.1.mono fun _ hi => ⟨zero_lt_one.trans hi.1, hi.2⟩, ?_⟩
  have hdecay : Tendsto (fun i => Real.exp (-(t i / 4))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hs.1.atTop_div_const (show 0 < (4 : ℝ) by norm_num)))
  apply squeeze_zero' _ _ hdecay
  · filter_upwards [hs.2.1] with i hi
    exact div_nonneg (Real.log_pos hi.1).le (Real.log_pos hi.2).le
  · filter_upwards [hs.2.1, log_h_le_exp hs, log_log_P_bounds hs] with i hp hh hP
    have hlo := (Real.exp_le_exp.mpr hP.1).trans_eq (Real.exp_log (Real.log_pos hp.2))
    calc
      _ ≤ Real.exp (t i / 4) / Real.exp (t i / 2) :=
        div_le_div₀ (Real.exp_nonneg _) hh (Real.exp_pos _) hlo
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring

theorem comparison_length : QuantSpec.comparisonLengthStatement := by
  intro ι l t h P hs
  have hsmall := (tendsto_order.mp (short_length_subpower l t h P hs).2).2 (1 / 2)
    (by norm_num)
  have hdecay : Tendsto (fun i => Real.exp (-(Real.log (P i) / 2))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((log_P_tendsto hs).atTop_div_const two_pos))
  apply squeeze_zero' _ _ hdecay
  · filter_upwards [hs.2.1] with i hi
    exact div_nonneg (zero_lt_one.trans hi.1).le (zero_lt_one.trans hi.2).le
  · filter_upwards [hs.2.1, hsmall] with i hi hsmall
    have hh := (div_lt_iff₀ (Real.log_pos hi.2)).mp hsmall
    rw [← Real.exp_log (zero_lt_one.trans hi.1),
      ← Real.exp_log (zero_lt_one.trans hi.2), ← Real.exp_sub, Real.log_exp]
    exact Real.exp_le_exp.mpr (by linarith)

/-- At the shortest level, dividing the window by two labels gives length
comparable to `h / P`, uniformly in the location and the two labels. -/
theorem shortest_comparison_windows (hs : GrowthRegime l t h P)
    {S : ι → Set ℝ} {V : ι → ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hV : ∀ᶠ i in l, ∀ z ∈ S i, c * (h i * P i) ≤ V i z ∧ V i z ≤ d * (h i * P i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ S i, ∀ (p q : ℝ), p ∈ Set.Icc (P i) (2 * P i) →
      q ∈ Set.Icc (P i) (2 * P i) →
      let length := ((⟨z, V i z⟩ : ShortInterval).divide (p * q)).length
      c / 4 * (h i / P i) ≤ length ∧ length ≤ d * (h i / P i) ∧ length < ε := by
  have hlim : Tendsto (fun i => d * (h i / P i)) l (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (comparison_length l t h P hs)
  filter_upwards [hV, hs.2.1, (tendsto_order.mp hlim).2 ε hε] with i hV hpos hsmall
  intro z hz p q hp hq
  obtain ⟨hlo, hhi⟩ := hV z hz
  have hh : 0 < h i := zero_lt_one.trans hpos.1
  have hP : 0 < P i := zero_lt_one.trans hpos.2
  have hp0 := hP.trans_le hp.1
  have hq0 := hP.trans_le hq.1
  have hprodLo := mul_le_mul hp.1 hq.1 hP.le hp0.le
  have hprodHi := mul_le_mul hp.2 hq.2 hq0.le (by positivity : 0 ≤ 2 * P i)
  have hnum : 0 ≤ V i z := (mul_pos hc (mul_pos hh hP)).le.trans hlo
  change c / 4 * (h i / P i) ≤ V i z / (p * q) ∧
    V i z / (p * q) ≤ d * (h i / P i) ∧ V i z / (p * q) < ε
  have hupper : V i z / (p * q) ≤ d * (h i / P i) := calc
    _ ≤ V i z / (P i * P i) :=
      div_le_div_of_nonneg_left hnum (mul_pos hP hP) hprodLo
    _ ≤ d * (h i * P i) / (P i * P i) :=
      div_le_div_of_nonneg_right hhi (mul_pos hP hP).le
    _ = _ := by field_simp
  refine ⟨?_, hupper, hupper.trans_lt hsmall⟩
  calc
    _ = c * (h i * P i) / ((2 * P i) * (2 * P i)) := by field_simp; ring
    _ ≤ c * (h i * P i) / (p * q) :=
      div_le_div_of_nonneg_left (mul_pos hc (mul_pos hh hP)).le (mul_pos hp0 hq0) hprodHi
    _ ≤ _ := div_le_div_of_nonneg_right hlo (mul_pos hp0 hq0).le

private theorem log_h_ge_rpow (hs : GrowthRegime l t h P) (C : ℝ) :
    ∀ᶠ i in l, t i ^ C ≤ Real.log (h i) := by
  filter_upwards [log_log_h_bounds hs, hs.2.1, hs.1.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hs.1).eventually_ge_atTop (max 0 (2 * C))] with i hb hh ht hlog
  change max 0 (2 * C) ≤ Real.log (t i) at hlog
  have hmul := mul_nonneg ((le_max_left _ _).trans hlog)
    (sub_nonneg.mpr ((le_max_right _ _).trans hlog))
  rw [Real.rpow_def_of_pos ht, ← Real.exp_log (Real.log_pos hh.1)]
  exact Real.exp_le_exp.mpr (by nlinarith [hb.1])

theorem exponential_subpower : QuantSpec.exponentialSubpowerStatement := by
  intro ι l t h P hs C
  refine ⟨hs.2.1.mono fun _ hi => ⟨Real.exp_pos _, hi.1⟩, ?_⟩
  have hdecay : Tendsto (fun i => t i ^ (-(1 : ℝ))) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hs.1
  apply squeeze_zero' _ _ hdecay
  · filter_upwards [hs.2.1, hs.1.eventually_gt_atTop 0] with i hi ht
    rw [Real.log_exp]
    exact div_nonneg (Real.rpow_nonneg ht.le _) (Real.log_pos hi.1).le
  · filter_upwards [hs.1.eventually_gt_atTop 0, log_h_ge_rpow hs (C + 1)] with i ht hi
    rw [Real.log_exp]
    calc
      _ ≤ t i ^ C / t i ^ (C + 1) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) (Real.rpow_pos_of_pos ht _) hi
      _ = _ := by rw [← Real.rpow_sub ht]; congr 1; ring

private theorem inverse_power_negligible (ht : Tendsto t l atTop) {b : ι → ℝ}
    (hb : ∀ᶠ i in l, 1 < b i)
    (hgrow : ∀ C : ℝ, ∀ᶠ i in l, t i ^ C ≤ Real.log (b i)) {c : ℝ} (hc : 0 < c) :
    Negligible l t (fun i => b i ^ (-c)) := by
  intro A _
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hb, hgrow (A + 1), ht.eventually_ge_atTop (max 1 c⁻¹)] with i hb hg ht
  have ht0 : 0 < t i := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hct : 1 ≤ c * t i := by
    have hinv := (le_max_right 1 c⁻¹).trans ht
    have h := mul_le_mul_of_nonneg_left hinv hc.le
    rwa [mul_inv_cancel₀ hc.ne'] at h
  have hp := mul_le_mul_of_nonneg_left hg hc.le
  rw [Real.rpow_add ht0, Real.rpow_one] at hp
  have hbound : t i ^ A ≤ c * Real.log (b i) := calc
    _ = t i ^ A * 1 := (mul_one _).symm
    _ ≤ t i ^ A * (c * t i) := mul_le_mul_of_nonneg_left hct (Real.rpow_nonneg ht0.le _)
    _ = c * (t i ^ A * t i) := by ring
    _ ≤ _ := hp
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hb), abs_of_pos (Real.exp_pos _), one_mul]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem inverse_powers_negligible : QuantSpec.inversePowersNegligibleStatement := by
  intro ι l t h P hs c hc
  refine ⟨inverse_power_negligible hs.1 (hs.2.1.mono fun _ hi => hi.1) (log_h_ge_rpow hs) hc,
    inverse_power_negligible hs.1 (hs.2.1.mono fun _ hi => hi.2) (fun C => ?_) hc⟩
  filter_upwards [log_h_ge_rpow hs C, log_h_le_exp hs, log_log_P_bounds hs, hs.2.1,
    hs.1.eventually_ge_atTop 0] with i hg hh hP hp ht
  calc
    _ ≤ Real.log (h i) := hg
    _ ≤ Real.exp (t i / 4) := hh
    _ ≤ Real.exp (t i / 2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ Real.log (P i) := (Real.exp_le_exp.mpr hP.1).trans_eq
      (Real.exp_log (Real.log_pos hp.2))

theorem log_powers_qBound : QuantSpec.logPowersQBoundStatement := by
  intro ι l t h P hs c
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [hs.2.1, log_log_P_bounds hs,
    hs.1.eventually_ge_atTop (max 0 (2 * max c 0))] with i hp hP ht
  have ht0 := (le_max_left _ _).trans ht
  have hlog : 0 ≤ Real.log (Real.log (P i)) := by linarith [hP.1]
  rw [Real.rpow_def_of_pos (Real.log_pos hp.2), abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [mul_comm (Real.log (Real.log (P i))) c]
  calc
    _ ≤ max c 0 * Real.log (Real.log (P i)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
    _ ≤ max c 0 * (2 * t i) := mul_le_mul_of_nonneg_left hP.2 (le_max_right _ _)
    _ = (2 * max c 0) * t i := by ring
    _ ≤ t i ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ht) ht0

theorem previous_band_disjoint : QuantSpec.previousBandDisjointStatement := by
  intro ι l t h P R primes old ν μ hs hprev hcur
  have hr := (tendsto_order.mp hprev.2.1).2 2 (by norm_num)
  have hh := (tendsto_order.mp (short_length_subpower l t h P hs).2).2 (1 / 4)
    (by norm_num)
  filter_upwards [hprev.1, hcur, hs.2.1, hr, hh,
    (log_P_tendsto hs).eventually_gt_atTop (2 * Real.log 2)] with i ho hc hp hr hh hP
  have hr' := (div_lt_iff₀ (Real.log_pos hp.1)).mp hr
  have hh' := (div_lt_iff₀ (Real.log_pos hp.2)).mp hh
  have hsep : 2 * R i < P i := by
    apply (Real.log_lt_log_iff (mul_pos two_pos ho.2.1) (zero_lt_one.trans hp.2)).mp
    rw [Real.log_mul (by norm_num) ho.2.1.ne']
    linarith
  exact Finset.disjoint_left.mpr fun p hpcur hpold =>
    (not_lt_of_ge ((hc.2 p hpcur).2.1.trans (ho.2.2.2 p hpold).2.2.1)) hsep

end
end LocalUniformity.Quant

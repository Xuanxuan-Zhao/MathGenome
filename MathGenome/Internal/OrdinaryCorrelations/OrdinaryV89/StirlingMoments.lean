import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.StirlingMoments
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrdinaryV89.StirlingMoments

open Real
open OrdinaryV89.Specs.StirlingMoments

theorem logFactorialBound : LogFactorialBound := by
  let lower : ℝ := 1 - (12 : ℝ)⁻¹ - log 2 / 2
  let upper := log (Stirling.stirlingSeq 1)
  let B := max |lower| |upper| + |log 2 / 2| + 1
  have hmax : 0 ≤ max |lower| |upper| := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨B, by change 0 < max |lower| |upper| + |log 2 / 2| + 1; positivity, ?_⟩
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hmpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlow := Stirling.log_stirlingSeq_bounded_by_constant n
  have hupp := Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
  change log (Stirling.stirlingSeq (n + 1)) ≤ log (Stirling.stirlingSeq 1) at hupp
  have hformula := Stirling.log_stirlingSeq_formula (n + 1)
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hmpos.ne', log_div hmpos.ne' (exp_pos 1).ne',
    log_exp] at hformula
  have herr : log ((n + 1 : ℕ).factorial : ℝ) -
      ((((n + 1 : ℕ) : ℝ) + 1 / 2) * log (n + 1 : ℕ) - (n + 1 : ℕ)) =
      log (Stirling.stirlingSeq (n + 1)) + log 2 / 2 := by
    rw [hformula]
    ring
  have hseq : |log (Stirling.stirlingSeq (n + 1))| ≤ max |lower| |upper| :=
    abs_le_max_abs_abs hlow hupp
  rw [herr]
  calc
    _ ≤ |log (Stirling.stirlingSeq (n + 1))| + |log 2 / 2| := abs_add_le _ _
    _ ≤ max |lower| |upper| + |log 2 / 2| := add_le_add hseq le_rfl
    _ ≤ B := le_add_of_nonneg_right zero_le_one

private theorem factorialBounds :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ m : ℕ, 1 ≤ m →
      L * (exp (-(m : ℝ)) * (m : ℝ) ^ m * sqrt m) ≤ (m.factorial : ℝ) ∧
      (m.factorial : ℝ) ≤ U * (exp (-(m : ℝ)) * (m : ℝ) ^ m * sqrt m) := by
  obtain ⟨B, _, hB⟩ := logFactorialBound
  refine ⟨exp (-B), exp B, exp_pos _, exp_pos _, ?_⟩
  intro m hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hfac : (0 : ℝ) < m.factorial := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hB m hm)
  have hlog :
      log (exp (-(m : ℝ)) * (m : ℝ) ^ m * sqrt m) =
        ((m : ℝ) + 1 / 2) * log m - m := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_exp, Real.log_pow, log_sqrt hmpos.le]
    ring
  constructor
  · apply (log_le_log_iff (by positivity) hfac).mp
    rw [log_mul (by positivity) (by positivity), log_exp, hlog]
    linarith
  · apply (log_le_log_iff hfac (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_exp, hlog]
    linarith

private theorem rpow_three_halves (x : ℝ) (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * sqrt x := by
  rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one]

private theorem momentKernel_peak (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    exp (-z) * z ^ n ≤ exp (-(n : ℝ)) * (n : ℝ) ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using (exp_le_exp.mpr (show -z ≤ 0 by linarith))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rcases hz.eq_or_lt with rfl | hzpos
  · simp [zero_pow hn, show 0 ≤ exp (-(n : ℝ)) * (n : ℝ) ^ n by positivity]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_exp, Real.log_pow, Real.log_pow]
  have h := log_le_sub_one_of_pos (div_pos hzpos hnpos)
  rw [log_div hzpos.ne' hnpos.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h hnpos.le
  simp only [mul_sub, mul_div_cancel₀ _ hnpos.ne', mul_one] at hmul
  linarith

theorem momentKernelBound : MomentKernelBound := by
  obtain ⟨L, _, hL, _, hfac⟩ := factorialBounds
  refine ⟨exp 1 / L, by positivity, fun m hm => ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpow : (m : ℝ) ^ m = (m : ℝ) ^ (m - 1) * m := by
    conv_lhs =>
      arg 2
      rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) hm)
  have hpoint (z : ℝ) (hz : 0 ≤ z) :
      exp (-z) * z ^ (m - 1) / (m.factorial : ℝ) ≤
        (exp 1 / L) * (m : ℝ) ^ (-(3 / 2) : ℝ) := by
    have hpeak := momentKernel_peak (m - 1) hz
    have hpower : ((m - 1 : ℕ) : ℝ) ^ (m - 1) ≤ (m : ℝ) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le m 1) _
    rw [rpow_neg hmpos.le, rpow_three_halves _ hmpos]
    calc
      _ ≤ (exp (-(m : ℝ)) * exp 1 * (m : ℝ) ^ (m - 1)) / (m.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine hpeak.trans ?_
        rw [show (-((m - 1 : ℕ) : ℝ)) = -(m : ℝ) + 1 by rw [hsub]; ring, exp_add]
        exact mul_le_mul_of_nonneg_left hpower (by positivity)
      _ ≤ (exp (-(m : ℝ)) * exp 1 * (m : ℝ) ^ (m - 1)) /
          (L * (exp (-(m : ℝ)) * (m : ℝ) ^ m * sqrt m)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hfac m hm).1
      _ = _ := by rw [hpow]; field_simp
  refine ⟨hpoint, csSup_le ?_ ?_⟩
  · exact ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hpoint z hz

private theorem log_floor_bounds {P : ℝ} (hP : exp 1 ≤ P) :
    let m := ⌊log P⌋₊
    1 ≤ m ∧ (m : ℝ) ≤ log P ∧ log P < (m : ℝ) + 1 := by
  have hpos := (exp_pos 1).trans_le hP
  have hlog : 1 ≤ log P := (le_log_iff_exp_le hpos).mpr hP
  exact ⟨Nat.le_floor (by simpa using hlog), Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩

private theorem mul_exp_neg_log_floor_le {P : ℝ} (hP : exp 1 ≤ P) :
    P * exp (-(⌊log P⌋₊ : ℝ)) ≤ exp 1 := by
  have hPpos := (exp_pos 1).trans_le hP
  have h := (log_floor_bounds hP).2.2
  have he : exp (log P + -(⌊log P⌋₊ : ℝ)) ≤ exp 1 :=
    exp_le_exp.mpr (by linarith)
  rwa [exp_add, exp_log hPpos] at he

theorem localizationFactorBound : LocalizationFactorBound := by
  obtain ⟨_, U, _, hU, hfac⟩ := factorialBounds
  refine ⟨2 * exp 1 * U, exp 1, by positivity, le_rfl, ?_⟩
  intro P hP
  let y := log P
  let m := ⌊y⌋₊
  change P ^ 2 * (m.factorial : ℝ) * y ^ (1 - (m : ℝ)) ≤
    2 * exp 1 * U * P * (m : ℝ) ^ (3 / 2 : ℝ)
  obtain ⟨hm, hmy, hym⟩ := log_floor_bounds hP
  change 1 ≤ m at hm
  change (m : ℝ) ≤ y at hmy
  change y < (m : ℝ) + 1 at hym
  have hPpos := (exp_pos 1).trans_le hP
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hypos := hmpos.trans_le hmy
  have hy_le : y ≤ 2 * (m : ℝ) := by linarith
  have hPexp : P * exp (-(m : ℝ)) ≤ exp 1 := mul_exp_neg_log_floor_le hP
  have hpow : (m : ℝ) ^ m ≤ y ^ m := pow_le_pow_left₀ hmpos.le hmy _
  rw [rpow_sub_natCast hypos.ne', rpow_one, rpow_three_halves _ hmpos]
  calc
    _ ≤ P ^ 2 * (U * (exp (-(m : ℝ)) * y ^ m * sqrt m)) * (y / y ^ m) := by
      gcongr
      exact (hfac m hm).2.trans (by gcongr)
    _ = (P * exp (-(m : ℝ))) * (U * P * sqrt m * y) := by
      field_simp
    _ ≤ exp 1 * (U * P * sqrt m * (2 * (m : ℝ))) := by gcongr
    _ = _ := by ring

theorem primeWeightBound : PrimeWeightBound := by
  obtain ⟨_, U, _, hU, hfac⟩ := factorialBounds
  refine ⟨(4 * U * exp 1)⁻¹, exp 1, by positivity, le_rfl, ?_⟩
  intro P hP
  let m := ⌊log P⌋₊
  change ∀ p : ℝ, P ≤ p → p ≤ 2 * P →
    (4 * U * exp 1)⁻¹ / (P * sqrt m) ≤ log p ^ m / ((m.factorial : ℝ) * p ^ 2)
  intro p hPp hpP
  obtain ⟨hm, hlog, _⟩ := log_floor_bounds hP
  change 1 ≤ m at hm
  change (m : ℝ) ≤ log P at hlog
  have hPpos := (exp_pos 1).trans_le hP
  have hppos := hPpos.trans_le hPp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmp : (m : ℝ) ≤ log p := hlog.trans (log_le_log hPpos hPp)
  have hpow : (m : ℝ) ^ m ≤ log p ^ m := pow_le_pow_left₀ hmpos.le hmp _
  have hPexp : P * exp (-(m : ℝ)) ≤ exp 1 := mul_exp_neg_log_floor_le hP
  have hfac_le : (m.factorial : ℝ) * p ^ 2 ≤
      (4 * U * (m : ℝ) ^ m * (P * sqrt m)) * exp 1 := by
    calc
      _ ≤ (U * (exp (-(m : ℝ)) * (m : ℝ) ^ m * sqrt m)) * (2 * P) ^ 2 := by
        gcongr
        exact (hfac m hm).2
      _ = (4 * U * (m : ℝ) ^ m * (P * sqrt m)) * (P * exp (-(m : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPexp (by positivity)
  calc
    _ = (m : ℝ) ^ m / ((4 * U * (m : ℝ) ^ m * (P * sqrt m)) * exp 1) := by
      field_simp
    _ ≤ (m : ℝ) ^ m / ((m.factorial : ℝ) * p ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
    _ ≤ _ := div_le_div_of_nonneg_right hpow (by positivity)

end OrdinaryV89.StirlingMoments

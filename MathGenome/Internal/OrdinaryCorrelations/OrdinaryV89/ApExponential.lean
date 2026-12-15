import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApExponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OrdinaryV89.ApExponential

open Specs.OrdinaryV89.ApExponential

theorem expSeries : expSeriesType := by
  intro z
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem expCoefficient_geometric (R : ℝ) (hR : 0 ≤ R) (n : ℕ)
    (hn : 2 * R < (n : ℝ)) (k : ℕ) :
    R ^ (n + k) / ((n + k).factorial : ℝ) ≤
      (R ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsize : (n : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ n + k + 1 by omega)
      have hstep : R / ((n + k + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
        (div_le_iff₀ (by positivity)).2 (by linarith)
      rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
      calc
        (R ^ (n + k) * R) / (((n + k + 1 : ℕ) : ℝ) * ((n + k).factorial : ℝ)) =
            (R ^ (n + k) / ((n + k).factorial : ℝ)) *
              (R / ((n + k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ ((R ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) * (1 / 2) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
        _ = _ := mul_assoc ..

theorem expGeometricTail : expGeometricTailType := by
  intro R n hn m z hz
  have hR := (norm_nonneg z).trans hz
  let C : ℝ := (R ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ m
  have hgeom : HasSum (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) (C * 2) := by
    convert (hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).mul_left C
      using 1
    norm_num
  have hbound (k : ℕ) : ‖z ^ (n + m + k) / ((n + m + k).factorial : ℂ)‖ ≤
      C * (1 / 2 : ℝ) ^ k := by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ R ^ (n + m + k) / ((n + m + k).factorial : ℝ) := by gcongr
      _ ≤ C * (1 / 2 : ℝ) ^ k := by
        simpa only [C, Nat.add_assoc, pow_add, mul_assoc] using
          expCoefficient_geometric R hR n hn (m + k)
  have hs := hgeom.summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound
  calc
    _ ≤ ∑' k : ℕ, C * (1 / 2 : ℝ) ^ k := hs.tsum_le_tsum hbound hgeom.summable
    _ = _ := by rw [hgeom.tsum_eq]; dsimp [C]; ring

theorem expAddition : expAdditionType := Complex.exp_add

theorem expNonvanishing : expNonvanishingType := Complex.exp_ne_zero

theorem expDerivative : expDerivativeType := Complex.hasDerivAt_exp

theorem realExp : realExpType :=
  ⟨Complex.ofReal_exp, Real.exp_pos, Real.exp_strictMono, Real.range_exp,
    fun x _ => by simpa only [add_comm 1 x] using Real.add_one_le_exp x, Real.hasDerivAt_exp⟩

theorem realLog : realLogType :=
  ⟨Real.log_exp, fun x hx => ⟨Real.exp_log hx,
    by simpa only [one_div] using Real.hasDerivAt_log hx.ne', Real.log_le_sub_one_of_pos hx⟩⟩

private theorem one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ∈ Complex.slitPlane := by
  simpa only [sub_eq_add_neg] using
    (Complex.mem_slitPlane_of_norm_lt_one (z := -z) (by simpa using hz))

theorem negLogSeries : negLogSeriesType := by
  refine ⟨by simp, fun z hz => ⟨Complex.hasSum_taylorSeries_neg_log' hz, ?_⟩⟩
  have h : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (1 - w)) (-1 / (1 - z)) z :=
    h.clog (one_sub_mem_slitPlane hz)
  have hneg := hlog.neg
  rw [neg_div, neg_neg, one_div] at hneg
  exact hneg

private theorem logTaylor_neg (n : ℕ) (z : ℂ) :
    Complex.logTaylor (n + 1) (-z) = -(∑ j ∈ Finset.range n, z ^ (j + 1) / ((j : ℂ) + 1)) := by
  rw [Complex.logTaylor, Finset.sum_range_succ']
  simp only [pow_zero, zero_add, Nat.cast_zero, div_zero, add_zero]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.cast_add_one, pow_succ' (-1), mul_assoc (-1 : ℂ), ← mul_pow]
  simp [neg_div]

theorem negLogRemainder : negLogRemainderType := by
  intro n z hz
  have h := Complex.norm_log_sub_logTaylor_le n (z := -z) (by simpa using hz)
  rw [norm_sub_rev, sub_neg_eq_add, add_comm, sub_eq_add_neg 1 z]
  simpa only [logTaylor_neg, sub_neg_eq_add, norm_neg, ← div_eq_mul_inv, div_div] using h

theorem negLogExponentiation : negLogExponentiationType := by
  intro z hz
  rw [(negLogSeries.2 z hz).1.tsum_eq, Complex.exp_neg,
    Complex.exp_log (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hz))]

end OrdinaryV89.ApExponential

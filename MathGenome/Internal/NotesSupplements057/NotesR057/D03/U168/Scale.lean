import Mathlib.Order.Filter.ENNReal
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch13.PowerSeries

open SingleVariableAnalysis

namespace NotesR057.D03.U168

/-- R057-D03-168. Scaling of arbitrary coefficients and both endpoint tests. -/
theorem scale :
  ∀ (a : ℕ → ℝ) (c R : ℝ), 0 < R →
    let b := fun n : ℕ => a n / R ^ n
    (∀ n : ℕ, 0 < n → nonnegativeRoot n |b n| = nonnegativeRoot n |a n| / R) ∧
    realPowerSeriesRootGrowth b = realPowerSeriesRootGrowth a / ENNReal.ofReal R ∧
    realPowerSeriesRadius b = ENNReal.ofReal R * realPowerSeriesRadius a ∧
    (∀ n, realPowerSeriesTerm b c (c - R) n = realPowerSeriesTerm a 0 (-1) n) ∧
    (RealPowerSeriesConverges b c (c - R) ↔ RealPowerSeriesConverges a 0 (-1)) ∧
    (RealPowerSeriesAbsolutelyConverges b c (c - R) ↔
      RealPowerSeriesAbsolutelyConverges a 0 (-1)) ∧
    (∀ n, realPowerSeriesTerm b c (c + R) n = realPowerSeriesTerm a 0 1 n) ∧
    (RealPowerSeriesConverges b c (c + R) ↔ RealPowerSeriesConverges a 0 1) ∧
    (RealPowerSeriesAbsolutelyConverges b c (c + R) ↔
      RealPowerSeriesAbsolutelyConverges a 0 1) := by
  intro a c R hR b
  have roots (n : ℕ) (hn : 0 < n) :
      nonnegativeRoot n |b n| = nonnegativeRoot n |a n| / R := by
    symm
    apply nonnegativeRoot_unique n hn _ (abs_nonneg _)
    · exact div_nonneg (nonnegativeRoot_nonneg n hn _ (abs_nonneg _)) hR.le
    · rw [div_pow, nonnegativeRoot_pow n hn _ (abs_nonneg _)]
      simp only [b, abs_div, abs_pow, abs_of_pos hR]
  have h0 := (ENNReal.ofReal_pos.mpr hR).ne'
  have growth : realPowerSeriesRootGrowth b =
      realPowerSeriesRootGrowth a / ENNReal.ofReal R := by
    unfold realPowerSeriesRootGrowth
    simp only [roots _ (Nat.succ_pos _), ENNReal.ofReal_div_of_pos hR, ENNReal.div_eq_inv_mul]
    exact ENNReal.limsup_const_mul_of_ne_top (ENNReal.inv_ne_top.mpr h0)
  have radius : realPowerSeriesRadius b = ENNReal.ofReal R * realPowerSeriesRadius a := by
    unfold realPowerSeriesRadius
    rw [growth, ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl h0), div_eq_mul_inv]
  have transfer (x y : ℝ) (h : x - c = R * y) :
      (∀ n, realPowerSeriesTerm b c x n = realPowerSeriesTerm a 0 y n) ∧
      (RealPowerSeriesConverges b c x ↔ RealPowerSeriesConverges a 0 y) ∧
      (RealPowerSeriesAbsolutelyConverges b c x ↔ RealPowerSeriesAbsolutelyConverges a 0 y) := by
    have terms : realPowerSeriesTerm b c x = realPowerSeriesTerm a 0 y := by
      funext n
      simp only [realPowerSeriesTerm, b, h, sub_zero, mul_pow, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero n hR.ne')]
    refine ⟨congrFun terms, ?_, ?_⟩
    · unfold RealPowerSeriesConverges RealPowerSeriesHasSum
      rw [terms]
    · unfold RealPowerSeriesAbsolutelyConverges
      rw [terms]
  obtain ⟨ht, hc, ha⟩ := transfer (c - R) (-1) (by ring)
  exact ⟨roots, growth, radius, ht, hc, ha, transfer (c + R) 1 (by ring)⟩

end NotesR057.D03.U168

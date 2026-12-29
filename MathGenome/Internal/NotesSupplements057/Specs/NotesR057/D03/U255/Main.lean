import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U255.Majorant

/-! R057-D03-255. Reciprocal estimates on the closed disk. -/
open SingleVariableAnalysis
namespace NotesR057.D03.U255

def expected_real_reciprocal_bounds : Prop :=
  ∀ (a : ℕ → ℝ) (c : ℝ), 0 < realPowerSeriesRadius a → a 0 ≠ 0 →
    (∀ s : ℝ, 0 < s → ENNReal.ofReal s < realPowerSeriesRadius a →
      Summable (fun j : ℕ => (‖a (j+1)‖ / ‖a 0‖) * s^(j+1)) ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ V a r ≤ (r/s)*V a s ∧ (r/s)*V a s < 1) ∧
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < realPowerSeriesRadius a → V a r < 1 →
      ENNReal.ofReal r ≤ realPowerSeriesRadius (q a) ∧
      q a 0 = 1 / a 0 ∧
      (∀ k : ℕ, 0 < k → q a k = -(a 0)⁻¹ *
        ∑ j ∈ Finset.range k, a (j+1) * q a (k-(j+1))) ∧
      Summable (fun k => ‖q a k‖ * r^k) ∧
      (∑' k, ‖q a k‖ * r^k) ≤ 1 / (‖a 0‖ * (1 - V a r)) ∧
      ∀ h : ℝ, ‖h‖ ≤ r → ∃ F : ℝ, F ≠ 0 ∧
        RealPowerSeriesHasSum a c (c+h) F ∧
        0 < ‖a 0‖ * (1 - V a r) ∧ ‖a 0‖ * (1 - V a r) ≤ ‖F‖ ∧
        RealPowerSeriesHasSum (q a) c (c+h) (1/F) ∧
        RealPowerSeriesAbsolutelyConverges (q a) c (c+h) ∧
        (∑' k, ‖q a k * h^k‖) ≤ ∑' k, ‖q a k‖ * r^k

def expected_complex_reciprocal_bounds : Prop :=
  ∀ (a : ℕ → ℂ) (c : ℝ), 0 < complexPowerSeriesRadius a → a 0 ≠ 0 →
    (∀ s : ℝ, 0 < s → ENNReal.ofReal s < complexPowerSeriesRadius a →
      Summable (fun j : ℕ => (‖a (j+1)‖ / ‖a 0‖) * s^(j+1)) ∧
      ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ V a r ≤ (r/s)*V a s ∧ (r/s)*V a s < 1) ∧
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < complexPowerSeriesRadius a → V a r < 1 →
      ENNReal.ofReal r ≤ complexPowerSeriesRadius (q a) ∧
      q a 0 = 1 / a 0 ∧
      (∀ k : ℕ, 0 < k → q a k = -(a 0)⁻¹ *
        ∑ j ∈ Finset.range k, a (j+1) * q a (k-(j+1))) ∧
      Summable (fun k => ‖q a k‖ * r^k) ∧
      (∑' k, ‖q a k‖ * r^k) ≤ 1 / (‖a 0‖ * (1 - V a r)) ∧
      ∀ h : ℂ, ‖h‖ ≤ r → ∃ F : ℂ, F ≠ 0 ∧
        ComplexPowerSeriesHasSum a c (c+h) F ∧
        0 < ‖a 0‖ * (1 - V a r) ∧ ‖a 0‖ * (1 - V a r) ≤ ‖F‖ ∧
        ComplexPowerSeriesHasSum (q a) c (c+h) (1/F) ∧
        ComplexPowerSeriesAbsolutelyConverges (q a) c (c+h) ∧
        (∑' k, ‖q a k * h^k‖) ≤ ∑' k, ‖q a k‖ * r^k

end NotesR057.D03.U255

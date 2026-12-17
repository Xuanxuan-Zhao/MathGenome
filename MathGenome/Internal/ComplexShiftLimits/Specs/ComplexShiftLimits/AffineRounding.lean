import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData

open scoped BigOperators

namespace ComplexShiftLimits.AffineRoundingSpec

noncomputable section

/-- The canonical phase at a prime value, including the prescribed value at a zero. -/
def unitPhase (z : ℂ) : Circle :=
  if h : z = 0 then 1 else
    ⟨z / (‖z‖ : ℂ), (mem_sphere_zero_iff_norm).2 (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      exact div_self (norm_ne_zero_iff.mpr h))⟩

/-- The completely multiplicative phase obtained from the normalized prime values. -/
def canonicalPhase (f : ShiftSpec.Positive → ℂ) : ShiftSpec.Phase :=
  ShiftSpec.ofPrimeValues (fun p => unitPhase (f ⟨max p 1, by omega⟩))

def phaseCorrelation {k : ℕ} (forms : AffineDataSpec.AffineForms k)
    (N : ShiftSpec.Positive) (F : Fin k → ShiftSpec.Phase) (w : ℤ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ),
    if ∀ j, 0 < AffineDataSpec.affineArgument forms j (n : ℤ) then
      w (n : ℤ) * ∏ j, (F j (AffineDataSpec.affineArgument forms j (n : ℤ)).toNat : ℂ)
    else 0) / ((N : ℕ) : ℂ)

/-- Rounding preserves a large affine correlation after enlargement of the fixed period,
with uniform squared prime distance from the canonical phases. -/
def affineRoundingStatement : Prop :=
  ∀ {k : ℕ} (forms : AffineDataSpec.AffineForms k) (q₀ : ShiftSpec.Positive)
    (δ : ℝ), 0 < δ →
    ∃ (Q : ShiftSpec.Positive) (C : ℝ), (q₀ : ℕ) ∣ (Q : ℕ) ∧ 0 ≤ C ∧
      ∀ (N : ShiftSpec.Positive) (row : AffineDataSpec.AffineRow k q₀),
        δ ≤ ‖AffineDataSpec.affineCorrelation forms row N‖ →
        ∃ (F : Fin k → ShiftSpec.Phase) (w : ℤ → ℂ),
          Function.Periodic w ((Q : ℕ) : ℤ) ∧ (∀ n, ‖w n‖ ≤ 1) ∧
          (∀ j, ShiftSpec.delta (N : ℕ) (F j) (canonicalPhase (row.functions j)) ≤ C) ∧
          δ / 2 ≤ ‖phaseCorrelation forms N F w‖

end
end ComplexShiftLimits.AffineRoundingSpec

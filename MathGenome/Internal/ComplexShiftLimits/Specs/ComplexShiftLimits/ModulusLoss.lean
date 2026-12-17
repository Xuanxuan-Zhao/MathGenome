import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData

open scoped BigOperators

namespace ComplexShiftLimits.ModulusLossSpec

noncomputable section

/-- The absolute value at an affine reading, with nonpositive readings omitted. -/
def affineNorm (a : ShiftSpec.Positive) (b : ℤ) (f : ShiftSpec.Positive → ℂ)
    (n : ℕ) : ℝ :=
  let m : ℤ := ((a : ℕ) : ℤ) * (n : ℤ) + b
  if h : 0 < m then ‖f ⟨m.toNat, Int.pos_iff_toNat_pos.mp h⟩‖ else 0

/-- The loss of modulus at primes up to the cutoff is bounded uniformly over
the rows whose affine absolute mean is at least `δ`. -/
def modulusLossStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ a : ShiftSpec.Positive,
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b : ℤ) (N : ShiftSpec.Positive) (f : ShiftSpec.Positive → ℂ),
        ShiftSpec.IsMultiplicative f → f 1 = 1 →
        (∀ m, ‖f m‖ ≤ 1) →
        δ ≤ (∑ n ∈ Finset.Icc 1 (N : ℕ), affineNorm a b f n) / ((N : ℕ) : ℝ) →
        (∑ p ∈ (Finset.Icc 1 (N : ℕ)).filter Nat.Prime,
          (1 - ‖f ⟨max p 1, by omega⟩‖) / (p : ℝ)) ≤ C

end
end ComplexShiftLimits.ModulusLossSpec

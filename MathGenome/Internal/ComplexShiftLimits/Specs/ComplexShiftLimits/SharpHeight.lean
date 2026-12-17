import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData

open scoped BigOperators

namespace ComplexShiftLimits.SharpHeightSpec

open ShiftSpec AffineDataSpec ResidueSpec

/-- Large affine correlations force simultaneous uniform bounds on the
conductors, completed distances, frequencies and the first `k` moments
of the same family of frequencies. -/
def sharpHeightStatement : Prop :=
  ∀ {k : ℕ} (forms : AffineForms k) (q₀ : Positive) (δ : ℝ), 0 < δ →
    ∃ A : ℝ, 0 < A ∧
      ∀ (N : Positive) (row : AffineRow k q₀),
        δ ≤ ‖affineCorrelation forms row N‖ →
        ∃ (χ : Fin k → ModelCharacter) (t : Fin k → ℝ),
          (∀ j, ((χ j).character.conductor : ℝ) ≤ A ∧
            affineDistance (N : ℕ) (row.functions j) (χ j) (t j) ≤ A ∧
            |t j| ≤ A * ((N : ℕ) : ℝ) ^ (k - 1)) ∧
          ∀ l : Fin k, |∑ j, t j * affineRatio forms j ^ l.val| ≤
            A * ((N : ℕ) : ℝ) ^ l.val

end ComplexShiftLimits.SharpHeightSpec

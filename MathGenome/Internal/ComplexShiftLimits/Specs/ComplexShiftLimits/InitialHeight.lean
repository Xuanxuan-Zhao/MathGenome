import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData

namespace ComplexShiftLimits.InitialHeightSpec

/-- Uniform conductor, completed prime distance, and preliminary frequency bounds
for large correlations of one-bounded multiplicative functions on fixed affine forms. -/
def initialHeightStatement : Prop :=
  ∀ {k : ℕ} (forms : AffineDataSpec.AffineForms k) (q₀ : ShiftSpec.Positive)
    (δ : ℝ), 0 < δ →
    ∃ A : ℝ, 0 < A ∧
      ∀ (N : ShiftSpec.Positive) (row : AffineDataSpec.AffineRow k q₀),
        δ ≤ ‖AffineDataSpec.affineCorrelation forms row N‖ →
        ∀ j : Fin k, ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
          (χ.character.conductor : ℝ) ≤ A ∧
          AffineDataSpec.affineDistance (N : ℕ) (row.functions j) χ t ≤ A ∧
          |t| ≤ A * ((N : ℕ) : ℝ) ^ (max 2 k)

end ComplexShiftLimits.InitialHeightSpec

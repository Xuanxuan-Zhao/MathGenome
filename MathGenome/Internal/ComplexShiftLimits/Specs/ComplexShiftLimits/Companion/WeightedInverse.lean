import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

namespace ComplexShiftLimits.Companion.WeightedInverseSpec

open ArrayDataSpec AnalyticDataSpec

/-- Companion Corollary 2.1 at the original cutoff, uniformly in all rows
and all one-bounded weights of the prescribed period. -/
def weightedInverseStatement : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℤ) (d : ℕ+) (δ : ℝ),
    1 ≤ k → Function.Injective h → 0 < δ →
    ∃ (C : ℝ) (N₀ : ℕ+), 0 < C ∧
      ∀ (N : ℕ) (ψ : PeriodicWeight d) (f : Fin k → ShiftSpec.Phase),
        (N₀ : ℕ) ≤ N →
        δ ≤ ‖weightedCorrelation N ψ h (fun j => (f j).toArithmeticSequence)‖ →
        ∀ j : Fin k, ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
          (χ.character.conductor : ℝ) ≤ C ∧
          |t| ≤ C * (N : ℝ) ^ (max 2 k) ∧
          ShiftSpec.delta N (f j) (twistPhase χ t) ≤ C

end ComplexShiftLimits.Companion.WeightedInverseSpec

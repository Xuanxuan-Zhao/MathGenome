import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedInverse

open scoped BigOperators

namespace ComplexShiftLimits.MixedInverseSpec

open Companion.ArrayDataSpec Companion.AnalyticDataSpec

/-- Weighted correlation on the original positive prefix, with the paper's value
one at nonpositive arguments. All factors use the same summation variable. -/
noncomputable def mixedCorrelation {k : ℕ} {d : ℕ+} (N : ℕ+) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (f : Fin k → ShiftSpec.Phase) : ℂ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ),
    weightAt ψ (n : ℤ) * ∏ j, ((f j).circleExtend ((n : ℤ) + h j) : ℂ)) /
    ((N : ℕ) : ℂ)

/-- The mixed form of input (I), uniformly over the weight and phase rows at
every positive cutoff. -/
def mixedInverseStatement : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℤ) (d : ℕ+) (δ : ℝ),
    1 ≤ k → Function.Injective h → 0 < δ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ+) (ψ : PeriodicWeight d) (f : Fin k → ShiftSpec.Phase),
        δ ≤ ‖mixedCorrelation N ψ h f‖ →
        ∀ j : Fin k, ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
          (χ.character.conductor : ℝ) ≤ C ∧
          |t| ≤ C * ((N : ℕ) : ℝ) ^ (max 2 k) ∧
          ShiftSpec.delta (N : ℕ) (f j) (twistPhase χ t) ≤ C

end ComplexShiftLimits.MixedInverseSpec

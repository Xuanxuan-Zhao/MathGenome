import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ScaleData

open scoped ENNReal NNReal
namespace JointExpansions.AN13.GeometricHardySpec

/-- Inputs are the magnitudes of sequence entries, as in ellQ. -/
def statement : Prop :=
  ∀ (ρ : ℝ≥0∞), 0 < ρ → ρ < 1 → ∀ q : ScaleExponent,
    ∃ C : ℝ≥0, 0 < C ∧ ∀ a : ℕ → ℝ≥0∞,
      ScaleDataSpec.ellQ q (fun j : ℕ =>
        ∑' l : ℕ, ρ ^ l * (if l ≤ j then a (j - l) else 0)) ≤ C * ScaleDataSpec.ellQ q a ∧
      ScaleDataSpec.ellQ q (fun j : ℕ =>
        ∑' l : ℕ, ρ ^ l * a (j + l)) ≤ C * ScaleDataSpec.ellQ q a

end JointExpansions.AN13.GeometricHardySpec

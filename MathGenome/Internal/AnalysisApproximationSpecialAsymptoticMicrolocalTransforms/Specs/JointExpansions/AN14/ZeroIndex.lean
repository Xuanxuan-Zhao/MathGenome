import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderGaps

open Set Complex
open scoped Real
namespace JointExpansions.AN14.Specs

/-- Uniform localization with the one-based index fixed throughout the interval. -/
def zeroIndex : Prop :=
  ∀ a b : ℝ, -1 < a →
    ∃ C : ℝ, 0 < C ∧ ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m → ∀ ν ∈ Icc a b,
      let center := ((m : ℝ) + ν / 2 - 1 / 4) * π
      0 < jZero ν m ∧ besselJ ν (jZero ν m) = 0 ∧
      |jZero ν m - center| < π / 6 ∧ |jZero ν m - center| ≤ C / m ∧
      ∀ x : ℝ, 0 < x → besselJ ν x = 0 → |x - center| ≤ π / 6 → x = jZero ν m

end JointExpansions.AN14.Specs

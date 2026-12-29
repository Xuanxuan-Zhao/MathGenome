import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Filter Real

namespace Specs.JointExpansions.AN15

def stirlingFirstCorrection : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, ∃ r : ℝ, |r| ≤ C / t ^ 2 ∧
    Gamma (t + 1) = √(2 * π * t) * (t / exp 1) ^ t * (1 + 1 / (12 * t) + r)

end Specs.JointExpansions.AN15

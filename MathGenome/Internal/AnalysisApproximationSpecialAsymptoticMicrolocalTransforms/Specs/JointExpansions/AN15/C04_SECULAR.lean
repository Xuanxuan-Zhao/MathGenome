import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric

namespace JointExpansions.AN15.Secular
open Complex

noncomputable def solution (ε t : ℝ) : ℂ := exp (I * (1 + ε) * t)

noncomputable def firstOrder (ε t : ℝ) : ℂ := exp (I * t) * (1 + I * (ε * t : ℝ))

def statement : Prop :=
  (∀ ε : ℝ, solution ε 0 = 1 ∧
    ∀ t : ℝ, HasDerivAt (solution ε) (I * (1 + ε) * solution ε t) t) ∧
  (∀ ε t : ℝ, solution ε t = exp (I * t) * exp (I * (ε * t : ℝ))) ∧
  (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / T →
    ∀ t : ℝ, |t| ≤ T → ‖solution ε t - firstOrder ε t‖ ≤ T ^ 2 * ε ^ 2) ∧
  (∀ c : ℝ, 0 < c → 0 < ‖exp (I * c) - 1 - I * c‖ ∧
    ∀ ε : ℝ, 0 < ε →
      ‖solution ε (c / ε) - firstOrder ε (c / ε)‖ = ‖exp (I * c) - 1 - I * c‖)

end JointExpansions.AN15.Secular

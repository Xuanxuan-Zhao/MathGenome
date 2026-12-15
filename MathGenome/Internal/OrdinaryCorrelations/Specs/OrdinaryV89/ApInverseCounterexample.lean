import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Specs.OrdinaryV89.ApInverseCounterexample

open scoped Topology

def functionType : Type := ℝ → ℝ

/-- The function in the supplement to Appendix A.4. -/
noncomputable def functionValue (x : ℝ) : ℝ :=
  if x = 0 then 0 else x + x ^ 2 * Real.sin (1 / x ^ 2)

/-- The function has derivative one at the origin, with derivatives of both signs
arbitrarily close to the origin, and fails to be injective on every neighborhood there. -/
def counterexampleType : Prop :=
  Continuous functionValue ∧
  HasDerivAt functionValue 1 0 ∧
  (∀ ε : ℝ, 0 < ε →
    (∃ x : ℝ, 0 < |x| ∧ |x| < ε ∧ deriv functionValue x < 0) ∧
    (∃ y : ℝ, 0 < |y| ∧ |y| < ε ∧ 0 < deriv functionValue y)) ∧
  (∀ U : Set ℝ, U ∈ 𝓝 0 → ¬ Set.InjOn functionValue U)

end Specs.OrdinaryV89.ApInverseCounterexample

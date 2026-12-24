import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SmoothResolvent
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CauchyWeak

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Specs.YeChenExp.PrincipalDerivative

open Beurling (L2 dz dbar)
open CauchyKernel (cauchyPotential)
open Resolvent (Solves coefficientNorm)
open Base (Jac planeArea)

/-- The two resolvents for a smooth compactly supported Beltrami coefficient
give a principal solution and a logarithm of its complex derivative. -/
def principalDerivative_type : Prop :=
  ∀ (β : ℂ → ℂ) (k : ℝ),
    ContDiff ℝ ∞ β → HasCompactSupport β → coefficientNorm β ≤ k → k < 1 →
    ∃ (u u₂ : L2) (v v₂ : ℂ → ℂ),
      Solves β β u ∧ Solves (dz β) β u₂ ∧
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (v =ᵐ[planeArea] u) ∧
      ContDiff ℝ ∞ v₂ ∧ HasCompactSupport v₂ ∧ (v₂ =ᵐ[planeArea] u₂) ∧
      let H := fun z => z + cauchyPotential v z
      let w := cauchyPotential v₂
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ w ∧
      ∀ z, dbar H z = β z * dz H z ∧
        dbar w z - β z * dz w z = dz β z ∧
        dz H z = Complex.exp (w z) ∧
        Jac H z = (1 - ‖β z‖ ^ 2) * ‖Complex.exp (w z)‖ ^ 2 ∧ 0 < Jac H z

end Specs.YeChenExp.PrincipalDerivative

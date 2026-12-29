import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.WeightedModulus
import Mathlib.Algebra.Polynomial.Derivative

namespace JointExpansions.AN13.Expected
open Polynomial

def weightedDerivative : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ A : ℝ, 0 < A ∧
    ∀ (𝕂 : Type*) [RCLike 𝕂] (m : ℕ), 1 ≤ m →
    ∀ P : 𝕂[X], P.degree ≤ m → ∀ x : SymmInterval,
      endpointWeight x ^ r * ‖((derivative^[r]) P).eval (x.val : 𝕂)‖ ≤
        A * (m : ℝ) ^ r * ‖intervalRestrict 𝕂 (-1) 1 P‖

end JointExpansions.AN13.Expected

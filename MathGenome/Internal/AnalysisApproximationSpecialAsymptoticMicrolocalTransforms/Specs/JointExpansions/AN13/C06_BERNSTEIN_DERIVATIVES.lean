import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TrigBernstein
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.CosineSpace

open Polynomial Polynomial.Chebyshev
namespace JointExpansions.AN13.Expected

def intervalDerivatives (𝕂 : Type*) [RCLike 𝕂] : Prop :=
  ∀ (n : ℕ) (P : 𝕂[X]), P.degree ≤ n →
    (∀ x : ℝ, x ∈ CosInterval →
      Real.sqrt (1 - x ^ 2) * ‖(derivative P).eval (x : 𝕂)‖ ≤
        10 * n * ‖intervalRestrict 𝕂 (-1) 1 P‖) ∧
    ‖intervalRestrict 𝕂 (-1) 1 (derivative P)‖ ≤
      50 * Real.pi * (n : ℝ) ^ 2 * ‖intervalRestrict 𝕂 (-1) 1 P‖

def bernsteinDerivatives : Prop :=
  Specs.JointExpansions.AN13.Periodic.realTrigBernstein ∧
  Specs.JointExpansions.AN13.Periodic.complexTrigBernstein ∧
  intervalDerivatives ℝ ∧ intervalDerivatives ℂ ∧
  ∀ (𝕂 : Type*) [RCLike 𝕂] (n : ℕ),
    (T 𝕂 n).degree = n ∧
    (∀ t : ℝ, (T 𝕂 n).eval (Real.cos t : 𝕂) = (Real.cos (n * t) : 𝕂)) ∧
    ‖intervalRestrict 𝕂 (-1) 1 (T 𝕂 n)‖ = 1 ∧
    (derivative (T 𝕂 n)).eval 1 = (n : 𝕂) ^ 2

end JointExpansions.AN13.Expected

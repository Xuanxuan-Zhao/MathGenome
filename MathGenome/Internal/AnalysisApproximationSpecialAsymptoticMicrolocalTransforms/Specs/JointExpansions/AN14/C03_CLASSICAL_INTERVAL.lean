import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_RODRIGUES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiValues

open Polynomial Polynomial.Chebyshev Real Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN14

def chebyshevTInner : Prop :=
  ∀ i j : ℕ, (∫ x in (-1 : ℝ)..1,
    (T ℝ i).eval x * (T ℝ j).eval x / √(1 - x^2)) =
      if i = j then (if i = 0 then π else π / 2) else 0

def chebyshevUInner : Prop :=
  ∀ i j : ℕ, (∫ x in (-1 : ℝ)..1,
    (U ℝ i).eval x * (U ℝ j).eval x * √(1 - x^2)) =
      if i = j then π / 2 else 0

def jacobiChebyshevU : Prop :=
  ∀ n : ℕ, (∃ c : ℝ, c ≠ 0 ∧ jacobi (1/2) (1/2) n = c • U ℝ n) ∧
    Continuous (fun θ : ℝ => (U ℝ n).eval (cos θ)) ∧
    (∀ θ : ℝ, sin θ ≠ 0 →
      (U ℝ n).eval (cos θ) = sin ((n + 1) * θ) / sin θ) ∧
    ∀ j : ℤ, (U ℝ n).eval (cos (j * π)) = (n + 1 : ℝ) * (-1 : ℝ)^(j * (n : ℤ))

def classicalInterval : Prop :=
  jacobiRodriguesType ∧ jacobiLeadingType ∧ jacobiOrthogonalType ∧ jacobiNormType ∧
  jacobiEndpointsType ∧ (∀ n, legendre n = jacobi 0 0 n) ∧ legendreNormType ∧
  (∀ n : ℕ, (T ℝ n).degree = n ∧ (U ℝ n).degree = n) ∧
  jacobiChebyshev ∧ jacobiChebyshevU ∧ chebyshevTInner ∧ chebyshevUInner

end Specs.JointExpansions.AN14

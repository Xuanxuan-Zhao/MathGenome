import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ThetaFactors

open Complex
open scoped Real
namespace JointExpansions.AN14.Specs

def simpleClass (τ c : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z, (f z = 0 ↔ ∃ m n : ℤ, z = c + m * (π : ℂ) + n * (π * τ)) ∧
    (f z = 0 → deriv f z ≠ 0)

def thetaProductTheorem : Prop :=
  normal ∧ realPeriod ∧ tauPeriod ∧ theta3Product ∧ theta1Product ∧
  ∀ τ : ℂ, 0 < τ.im →
    simpleClass τ 0 (theta1 τ) ∧
    simpleClass τ (π / 2) (theta2 τ) ∧
    simpleClass τ ((π + π * τ) / 2) (theta3 τ) ∧
    simpleClass τ (π * τ / 2) (theta4 τ)

end JointExpansions.AN14.Specs

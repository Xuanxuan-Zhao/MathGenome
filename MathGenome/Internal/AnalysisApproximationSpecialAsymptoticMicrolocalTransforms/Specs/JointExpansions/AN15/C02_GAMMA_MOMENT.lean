import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set

namespace Specs.JointExpansions.AN15

def gammaIntegral : Prop :=
  ∀ β : ℝ, 0 < β →
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (β - 1)) (Ioi 0) ∧
    Real.Gamma β = ∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ (β - 1)

def laplaceGammaMoment : Prop :=
  ∀ β : ℝ, 0 < β → ∀ z : ℂ, 0 < z.re →
    |(Complex.log z).im| < Real.pi / 2 ∧
    IntegrableOn (fun t : ℝ => Complex.exp (-(z * t)) * ↑(t ^ (β - 1))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Complex.exp (-(z * t)) * ↑(t ^ (β - 1))) =
      ↑(Real.Gamma β) * Complex.exp (-(β : ℂ) * Complex.log z)

def gammaFactorial : Prop :=
  ∀ n : ℕ, Real.Gamma (n + 1) = ↑(Nat.factorial n)

end Specs.JointExpansions.AN15

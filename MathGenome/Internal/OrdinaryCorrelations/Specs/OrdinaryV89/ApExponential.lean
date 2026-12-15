import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Specs.OrdinaryV89.ApExponential

/-- The exponential series in Appendix A.1. -/
def expSeriesType : Prop :=
  ∀ z : ℂ, HasSum (fun j : ℕ => z ^ j / (j.factorial : ℂ)) (Complex.exp z)

/-- The absolute tail from index `n + m`, uniformly on the closed disk of radius `R`. -/
def expGeometricTailType : Prop :=
  ∀ (R : ℝ) (n : ℕ), 2 * R < (n : ℝ) →
    ∀ (m : ℕ) (z : ℂ), ‖z‖ ≤ R →
      (∑' k : ℕ, ‖z ^ (n + m + k) / ((n + m + k).factorial : ℂ)‖) ≤
        2 * (R ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ m

def expAdditionType : Prop :=
  ∀ z w : ℂ, Complex.exp (z + w) = Complex.exp z * Complex.exp w

def expNonvanishingType : Prop :=
  ∀ z : ℂ, Complex.exp z ≠ 0

def expDerivativeType : Prop :=
  ∀ z : ℂ, HasDerivAt Complex.exp (Complex.exp z) z

/-- The real restriction and its order and range properties. -/
def realExpType : Prop :=
  (∀ x : ℝ, (Real.exp x : ℂ) = Complex.exp (x : ℂ)) ∧
    (∀ x : ℝ, 0 < Real.exp x) ∧ StrictMono Real.exp ∧
    Set.range Real.exp = Set.Ioi 0 ∧ (∀ x : ℝ, 0 ≤ x → 1 + x ≤ Real.exp x) ∧
    (∀ x : ℝ, HasDerivAt Real.exp (Real.exp x) x)

def realLogType : Prop :=
  (∀ x : ℝ, Real.log (Real.exp x) = x) ∧
    (∀ x : ℝ, 0 < x → Real.exp (Real.log x) = x ∧
      HasDerivAt Real.log (1 / x) x ∧ Real.log x ≤ x - 1)

/-- The logarithm on the disk, with the branch fixed by its value at zero. -/
def negLogSeriesType : Prop :=
  (-(Complex.log (1 - (0 : ℂ))) = 0) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun j : ℕ => z ^ (j + 1) / ((j : ℂ) + 1)) (-Complex.log (1 - z)) ∧
      HasDerivAt (fun w : ℂ => -Complex.log (1 - w)) ((1 - z)⁻¹) z)

/-- The remainder after the first `n` positive-degree terms. -/
def negLogRemainderType : Prop :=
  ∀ (n : ℕ) (z : ℂ), ‖z‖ < 1 →
    ‖-Complex.log (1 - z) - ∑ j ∈ Finset.range n, z ^ (j + 1) / ((j : ℂ) + 1)‖ ≤
      ‖z‖ ^ (n + 1) / ((1 - ‖z‖) * ((n : ℝ) + 1))

def negLogExponentiationType : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 →
    Complex.exp (∑' j : ℕ, z ^ (j + 1) / ((j : ℂ) + 1)) = (1 - z)⁻¹

end Specs.OrdinaryV89.ApExponential

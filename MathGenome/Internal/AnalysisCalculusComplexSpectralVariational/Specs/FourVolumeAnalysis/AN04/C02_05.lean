import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Interval

noncomputable section
open Polynomial
namespace Specs.FourVolumeAnalysis.AN04.C02_05

def indices (n : ℕ) : Finset ℤ := Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1)

def laurent (n : ℕ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ indices n, a j * z ^ j

def reciprocalPolynomial (n : ℕ) (a : ℤ → ℂ) : Polynomial ℂ :=
  X ^ (2*n) + (∑ j ∈ indices n, C (a j) * X ^ (j + (n : ℤ)).toNat) + 1

/-- The strict maximum bound is expressed pointwise on the compact circle,
where the finite Laurent sum is continuous since r is positive. -/
def separation_type : Prop :=
  ∀ (n : ℕ) (r : ℝ) (a : ℤ → ℂ), 2 ≤ n → 0 < r → r < 1 →
    (∀ j ∈ indices n, a (-j) = a j) →
    (∀ z : ℂ, ‖z‖ = r → ‖laurent n a z‖ < (r ^ n)⁻¹ - r ^ n) →
    ∀ z : ℂ, (reciprocalPolynomial n a).IsRoot z →
      r < ‖z‖ ∧ ‖z‖ < r⁻¹ ∧ (reciprocalPolynomial n a).IsRoot z⁻¹ ∧
      (reciprocalPolynomial n a).rootMultiplicity z⁻¹ =
        (reciprocalPolynomial n a).rootMultiplicity z

end Specs.FourVolumeAnalysis.AN04.C02_05

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderLaurent
import Mathlib.Analysis.SpecialFunctions.Arcosh

noncomputable section
open Real
open Complex (I)
namespace JointExpansions.AN14.Decay

def phase (n : ℕ) (z : ℝ) (w : ℂ) :=
  Complex.exp (I * (n * w - n * (z : ℂ) * Complex.sin w))

def kernel (n d x : ℝ) :=
  exp (-(n*d) * (1 - cos x)) * cos (n * (x - sin x))

namespace Specs

def shift : Prop :=
  ∀ (n : ℕ) (z : ℝ), 0 < z → z < 1 →
    let a := arcosh (1/z)
    let d := √(1-z^2)
    ((∫ y : ℝ in 0..a, phase n z (π + y*I)) =
      ∫ y : ℝ in 0..a, phase n z (-π + y*I)) ∧
    Complex.besselJ n (n * (z : ℂ)) =
      (2 * (π : ℂ))⁻¹ * (exp (-(n : ℝ)*(a-d)) : ℂ) *
        ↑(∫ x in -π..π, kernel n d x)

def estimate : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo 0 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ z ∈ K,
      |(∫ x in -π..π, kernel n (√(1-z^2)) x) -
        √(2*π / (n * √(1-z^2)))| ≤ C / (n * √n)

end Specs
end JointExpansions.AN14.Decay

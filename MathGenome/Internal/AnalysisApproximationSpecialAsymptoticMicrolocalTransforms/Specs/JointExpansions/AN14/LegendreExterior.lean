import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiPearson
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
open Polynomial Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN14

def legendreExterior : Set ℂ :=
  {z | ∀ u ∈ Set.Icc (-1 : ℝ) 1, z ≠ (u : ℂ)}

def legendreQ (n : ℕ) (z : ℂ) : ℂ :=
  (1/2 : ℂ) * ∫ u in (-1 : ℝ)..1, Complex.ofReal ((legendre n).eval u) / (z - u)

def legendreExteriorType : Type := Set ℂ
def legendreQType : Type := ℕ → ℂ → ℂ

def legendreQ_holomorphicType : Prop :=
  ∀ n : ℕ, DifferentiableOn ℂ (legendreQ n) legendreExterior

def legendreQ_equationType : Prop :=
  ∀ (n : ℕ) (z : ℂ), z ∈ legendreExterior →
    (1-z^2) * deriv (deriv (legendreQ n)) z - 2*z * deriv (legendreQ n) z +
      n * ((n : ℂ)+1) * legendreQ n z = 0

def legendreQ_decompositionType : Prop :=
  ∀ (n : ℕ) (z : ℂ), z ∈ legendreExterior →
    legendreQ n z =
      (aeval z (legendre n)) / 2 * Complex.log ((z+1)/(z-1)) +
      (1/2 : ℂ) * ∫ u in (-1 : ℝ)..1,
        (Complex.ofReal ((legendre n).eval u) - (aeval z (legendre n))) / (z-u)

end Specs.JointExpansions.AN14

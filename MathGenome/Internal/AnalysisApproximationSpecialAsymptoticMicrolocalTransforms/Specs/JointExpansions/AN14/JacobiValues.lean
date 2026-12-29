import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiParts
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_BETA

open Polynomial Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN14

def jacobiEndpointsType : Prop :=
  ∀ (a b : ℝ) (n : ℕ), -1 < a → -1 < b →
    (jacobi a b n).eval 1 = realBinom (n + a) n ∧
    (jacobi a b n).eval (-1) = (-1 : ℝ)^n * realBinom (n + b) n

def jacobiLeadingType : Prop :=
  ∀ (a b : ℝ) (n : ℕ), -1 < a → -1 < b →
    (jacobi a b n).natDegree = n ∧
    (jacobi a b n).leadingCoeff = ((2 : ℝ)^n)⁻¹ * realBinom (2*n + a + b) n

def jacobiNormType : Prop :=
  ∀ (a b : ℝ) (n : ℕ), -1 < a → -1 < b →
    ((∫ x in (-1 : ℝ)..1, ((jacobi a b n).eval x)^2 * jacobiWeight a b x : ℝ) : ℂ) =
      (((2 : ℝ)^(a+b+1) * realBinom (2*n + a + b) n : ℝ) : ℂ) *
        Complex.betaIntegral (↑(n + a + 1 : ℝ)) (↑(n + b + 1 : ℝ))

end Specs.JointExpansions.AN14

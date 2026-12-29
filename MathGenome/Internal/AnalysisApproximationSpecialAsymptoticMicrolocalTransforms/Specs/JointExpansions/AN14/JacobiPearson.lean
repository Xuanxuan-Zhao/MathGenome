import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiParts

noncomputable section
open Polynomial Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN14

def jacobiOp (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (1 - X^2) * derivative (derivative p) +
    (C (b-a) - C (a+b+2) * X) * derivative p

def jacobiEigenvalue (a b : ℝ) (n : ℕ) : ℝ := n * (n+a+b+1)

def jacobiPearsonType : Prop :=
  ∀ (a b : ℝ) (n : ℕ), -1 < a → -1 < b →
    jacobiOp a b (jacobi a b n) + C (jacobiEigenvalue a b n) * jacobi a b n = 0

def jacobiSolutionsType : Prop :=
  ∀ (a b : ℝ) (n : ℕ), -1 < a → -1 < b → ∀ p : ℝ[X],
    jacobiOp a b p + C (jacobiEigenvalue a b n) * p = 0 ↔
      ∃ c : ℝ, p = C c * jacobi a b n

def jacobiGreenType : Prop :=
  ∀ (a b : ℝ), -1 < a → -1 < b → ∀ f g : ℝ[X],
    (∫ x in (-1 : ℝ)..1, g.eval x * (jacobiOp a b f).eval x * jacobiWeight a b x) =
      -(∫ x in (-1 : ℝ)..1, (1-x^2) * (derivative f).eval x *
        (derivative g).eval x * jacobiWeight a b x)

end Specs.JointExpansions.AN14

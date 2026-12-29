import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set Polynomial
namespace Specs.JointExpansions.AN13

/-- Derivatives at the endpoints are taken from inside the interval. -/
def legendreL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (x : ℝ) : E :=
  -derivWithin (fun t => (1 - t^2) • derivWithin f (Icc (-1) 1) t) (Icc (-1) 1) x

def legendreEigenType : Prop :=
  ∀ n : ℕ, -derivative ((1 - X^2) * derivative (legendre n)) =
    C ((n:ℝ) * (n+1)) * legendre n

def legendreBoundType : Prop :=
  ∀ (n : ℕ) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 → |(legendre n).eval x| ≤ 1

def legendreTransferType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (f : ℝ → E), ContDiffOn ℝ 2 f (Icc (-1) 1) →
    (∫ x in (-1 : ℝ)..1, (legendre n).eval x • legendreL f x) =
      ((n:ℝ) * (n+1)) • ∫ x in (-1 : ℝ)..1, (legendre n).eval x • f x

end Specs.JointExpansions.AN13

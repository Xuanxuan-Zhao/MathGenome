import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Jacobi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Specs.JointExpansions.AN13

def legendreAtOneType : Prop :=
  ∀ n : ℕ, (legendre n).eval 1 = 1

def legendreAtNegOneType : Prop :=
  ∀ n : ℕ, (legendre n).eval (-1) = (-1 : ℝ)^n

def legendreNormType : Prop :=
  ∀ n : ℕ, (∫ x in (-1 : ℝ)..1, (legendre n).eval x ^ 2) = 2 / (2 * (n : ℝ) + 1)

end Specs.JointExpansions.AN13

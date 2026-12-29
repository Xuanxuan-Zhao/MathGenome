import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ContourData
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped Real
namespace JointExpansions.AN15.Watson

def InverseMonomials : Prop :=
  ∀ (β L : ℝ) (s : ℂ) (n : ℕ), 0 < β → β < π / 2 → 0 < L →
    s ≠ 0 → |s.arg| < β →
    HasIntegral β L (fun w => Complex.exp (s * w) / w ^ (n + 1))
      (2 * (π : ℂ) * Complex.I * (s ^ n / (n.factorial : ℂ)))

end JointExpansions.AN15.Watson

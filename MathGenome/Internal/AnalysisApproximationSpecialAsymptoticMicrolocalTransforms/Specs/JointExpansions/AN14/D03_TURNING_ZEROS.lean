import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C06_AIRY_ZEROS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C06_CYLINDER_ZEROS
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter JointExpansions.AN15.Airy
namespace JointExpansions.AN14

/-- The sequence a lists the reflected zeros, so the paper's negative zero is -a k. -/
def Expected.turningZeros : Prop :=
  ∀ a : ℕ → ℝ, ZeroSequence AiReal a → ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |jZero n k - ((n : ℝ) - (2 : ℝ) ^ (-(1/3 : ℝ)) * (-a k) *
        (n : ℝ) ^ (1/3 : ℝ))| ≤ C * (n : ℝ) ^ (-(1/3 : ℝ))

end JointExpansions.AN14

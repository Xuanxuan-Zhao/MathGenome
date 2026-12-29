import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData

open JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.Expected

/-- Uniform pointwise form of the closed unit ball supremum estimate in AN16-C06-02. -/
def lowFrequencyControl : Prop :=
  ∀ {n : ℕ} (s : ℝ) (K : Set (E n)), IsCompact K →
    ∃ C : ℝ, 0 < C ∧ ∀ f : E n → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      ∀ ξ : E n, ‖ξ‖ ≤ 1 → ‖fourier f ξ‖ ≤ C * sobolevFourierNorm s (fourier f)

end JointExpansions.AN16.Expected

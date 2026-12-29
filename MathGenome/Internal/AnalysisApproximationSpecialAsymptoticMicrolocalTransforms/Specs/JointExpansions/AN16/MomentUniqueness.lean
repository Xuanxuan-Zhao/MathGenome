import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData

open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16.MomentUniqueness.Expected

def euclidean : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ f : E n → ℂ, Continuous f → HasCompactSupport f →
    (∀ α : Fin n → ℕ, (∫ x : E n, (∏ j, (x j : ℂ) ^ α j) * f x) = 0) → f = 0

def real : Prop :=
  ∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f →
    (∀ k : ℕ, (∫ x : ℝ, (x : ℂ) ^ k * f x) = 0) → f = 0

end JointExpansions.AN16.MomentUniqueness.Expected

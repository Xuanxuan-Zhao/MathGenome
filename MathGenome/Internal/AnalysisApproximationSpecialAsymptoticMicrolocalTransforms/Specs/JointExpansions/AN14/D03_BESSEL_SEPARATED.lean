import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeparatedOscillation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.SeparatedDecay

open Real
namespace JointExpansions.AN14.Specs

def besselSeparated : Prop :=
  separatedOscillation ∧
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo 0 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ z ∈ K,
      let d := √(1-z^2)
      let A := arcosh (1/z) - d
      ∃ r : ℝ, |r| ≤ C / n ∧
        Complex.besselJ n (n * (z : ℂ)) =
          ↑(exp (-(n : ℝ) * A) / √(2*π*n*d) * (1+r))

end JointExpansions.AN14.Specs

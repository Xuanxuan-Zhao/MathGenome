import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Extrema

namespace JointExpansions.AN13.Expected

def rationalDescent : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} (f r : C(Set.Icc a b, ℝ)),
    r ∈ rationalClass a b m n → 0 < ‖f - r‖ →
    ¬ HasIntervalAlternant (f - r) (m + n - rationalDefect m n r + 2) →
    ∃ g ∈ rationalClass a b m n, ‖f - g‖ < ‖f - r‖

end JointExpansions.AN13.Expected

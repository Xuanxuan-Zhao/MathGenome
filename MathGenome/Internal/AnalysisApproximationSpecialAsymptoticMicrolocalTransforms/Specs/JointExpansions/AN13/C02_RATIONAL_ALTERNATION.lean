import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_EXISTENCE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Extrema

namespace JointExpansions.AN13.Expected

def rationalAlternation : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} (f r : C(Set.Icc a b, ℝ)),
    r ∈ rationalClass a b m n → 0 < ‖f - r‖ →
    (Specs.JointExpansions.AN13.IsBest f (rationalClass a b m n) r ↔
      HasIntervalAlternant (f - r) (m + n - rationalDefect m n r + 2))

def rationalUniqueBest : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (m n : ℕ) (f : C(Set.Icc a b, ℝ)),
    ∃! r, Specs.JointExpansions.AN13.IsBest f (rationalClass a b m n) r

end JointExpansions.AN13.Expected

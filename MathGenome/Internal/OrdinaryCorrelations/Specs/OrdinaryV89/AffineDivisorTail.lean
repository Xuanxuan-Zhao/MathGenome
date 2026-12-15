import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineAbsTail
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.WindowDefs
import Mathlib.Order.LiminfLimsup

open Filter

namespace OrdinaryV89.AffineDivisorTailSpec

/-- The normalized real log average on `(x, R * x]` of the fixed translate
`n ↦ F_D(n + i)`. The same absolute constant works for every `R ≥ 2`. -/
def limsupLogAverageAbsoluteDivisorTailStatement : Prop :=
  ∀ (w : ArithmeticSequence), Summable (fun d : ℕ => ‖w d‖ / (d : ℝ)) →
    ∀ (D : ℕ), 1 ≤ D → ∀ (i : ℕ) (R : ℝ), 2 ≤ R →
      limsup (fun x : ℝ =>
        (logAverage (R * x) R (fun n => (absoluteDivisorTail w D (n + i) : ℂ))).re)
        atTop ≤
      (6 / log 2) * (∑' d : ℕ, if D < d then ‖w d‖ / (d : ℝ) else 0)

end OrdinaryV89.AffineDivisorTailSpec

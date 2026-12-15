import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortRow
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OrdinarySquare

open MeasureTheory Set
open scoped BigOperators

namespace OrdinaryV89.MangoldtSquareSpec

open LocalUniformity (archimedeanTwist initialSegment)

/-- The translated Mangoldt mean square of (G.4), with the exponent from
Part VI and a uniform constant for all centers, cutoffs and coefficients. -/
def mangoldtMeanSquareStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ArithmeticSequence) (u T M : ℝ), 1 ≤ T →
      let s := (initialSegment ⌊M⌋₊).filter
        (fun n : ℕ => T ^ (2 / rho0) ≤ (n : ℝ))
      (∫ t in Icc (u - T) (u + T),
        ‖∑ n ∈ s, a n * (ArithmeticFunction.vonMangoldt n : ℂ) *
          archimedeanTwist (-t) n‖ ^ 2)
      ≤ C * ∑ n ∈ s, (n : ℝ) * ‖a n‖ ^ 2 * ArithmeticFunction.vonMangoldt n

end OrdinaryV89.MangoldtSquareSpec

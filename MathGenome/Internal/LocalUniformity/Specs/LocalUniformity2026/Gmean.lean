import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OrdinarySquare
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeEstimates

open MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.GmeanSpec

/-- The ordinary translated mean square in the short-kernel subsection, with positive radius and cutoff. -/
abbrev ordinaryMeanSquareStatement : Prop := OrdinarySquareSpec.meanSquareStatement

/-- The translated mean square estimate for arbitrary nonnegative weights, with
the logarithmic row window of radius (2/T). -/
abbrev weightedRowStatement : Prop := OrdinarySquareSpec.weightedRowStatement

/-- The Mangoldt-weighted mean square with the inclusive lower and upper cutoffs.
The bound is uniform in the center, radius, cutoff and coefficients at fixed width. -/
def mangoldtMeanSquareStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ArithmeticSequence) (u T M : ℝ), 1 ≤ T →
        let s := (initialSegment ⌊M⌋₊).filter
          (fun n : ℕ => T ^ (2 / WidthSpec.rho0 Δ) ≤ (n : ℝ))
        (∫ t in Icc (u - T) (u + T),
          ‖∑ n ∈ s, a n * (ArithmeticFunction.vonMangoldt n : ℂ) *
            archimedeanTwist (-t) n‖ ^ 2)
        ≤ C * ∑ n ∈ s, (n : ℝ) * ‖a n‖ ^ 2 * ArithmeticFunction.vonMangoldt n

end LocalUniformity.GmeanSpec

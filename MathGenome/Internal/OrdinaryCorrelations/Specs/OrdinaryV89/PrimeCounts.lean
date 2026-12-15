import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.DyadicPrimes

open scoped BigOperators
open LocalUniformity

namespace OrdinaryV89.PrimeCountsSpec

abbrev psiBoundStatement : Prop := OrdinarySpec.psiBoundStatement

abbrev piBoundStatement : Prop := OrdinarySpec.piBoundStatement

abbrev weightedMertensStatement : Prop := OrdinarySpec.weightedMertensStatement

abbrev reciprocalMertensStatement : Prop := OrdinarySpec.reciprocalMertensStatement

abbrev primeProductStatement : Prop := OrdinarySpec.primeProductStatement

/-- The total von Mangoldt weight of prime powers of exponent at least two.
The summands at nonprime integers that are not prime powers vanish. -/
def higherPrimePowersStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) ≤ C * Real.sqrt x * (Real.log (2 * x)) ^ 2

/-- Mertens' estimate on the real interval `(x,y]`, uniform in both endpoints. -/
def reciprocalPrimeIntervalStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 3 ≤ x → x ≤ y →
    |(∑ p ∈ primesUpTo y \ primesUpTo x, (p : ℝ)⁻¹) -
      Real.log (Real.log y / Real.log x)| ≤ C / Real.log x

abbrev dyadicPrimesHalfOpenStatement : Prop := DyadicPrimesSpec.halfOpenStatement

abbrev dyadicPrimesAllEndpointsStatement : Prop := DyadicPrimesSpec.allEndpointsStatement

abbrev dyadicPrimesStatement : Prop := DyadicPrimesSpec.closedStatement

/-- The bound is uniform once the product `u * log y` has a positive lower bound. -/
def primeTailStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ y u : ℝ, 0 < y → 0 < u → u ≤ 1 → a ≤ u * Real.log y →
      let terms : ℕ → ℝ := fun p =>
        if p.Prime ∧ y < (p : ℝ) then (p : ℝ) ^ (-1 - u) else 0
      Summable terms ∧ (∑' p, terms p) ≤ C

abbrev weightedMangoldtStatement : Prop := OrdinarySpec.weightedMangoldtStatement

end OrdinaryV89.PrimeCountsSpec

import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter
open scoped BigOperators

namespace OrdinaryV89

noncomputable section

/-- The prefix mean in (colcube), with real cutoff and denominator. -/
def cubePrefixAverage (s m : ℕ) (b : ArithmeticSequence) (X : ℝ) : ℝ :=
  (∑ n ∈ prefixIndices X, A s m b n ^ (2 ^ s : ℕ)) / X

namespace CubePrefixSpec

/-- The implied constant in (colcube) depends only on the order. -/
def cubePrefixBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (b : ArithmeticSequence), OneBounded b → B b →
      ∀ m : ℕ, 0 < m →
        limsup (cubePrefixAverage s m b) atTop ≤ C / (m : ℝ)

end CubePrefixSpec

end
end OrdinaryV89

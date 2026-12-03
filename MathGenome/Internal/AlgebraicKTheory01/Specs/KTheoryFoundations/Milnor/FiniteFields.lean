import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra

namespace Specs.KTheoryFoundations.Milnor.FiniteFields

universe u

/-- The Milnor group of a finite field vanishes in every degree at least two. -/
def milnorK_eq_zero : Prop :=
  ∀ (F : Type u) [Field F] [Finite F] (n : ℕ), 2 ≤ n →
    ∀ x : group F n, x = 0

end Specs.KTheoryFoundations.Milnor.FiniteFields

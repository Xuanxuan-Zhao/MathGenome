import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Noetherian.Defs
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.BassStableRange

namespace Specs.KTheoryFoundations.BassDimensionBound

universe u

/-- B07: A commutative Noetherian ring of Krull dimension at most `d`
satisfies the right Bass shortening condition at `d + 1`. -/
def bassStableRangeOfRingKrullDimLe : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (d : ℕ),
    ringKrullDim R ≤ (d : WithBot ℕ∞) →
      BassStableRange.bassStableRangeValue R (d + 1)

end Specs.KTheoryFoundations.BassDimensionBound

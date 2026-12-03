import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Noetherian.Defs

universe u

namespace Specs.KTheoryFoundations

/-- SA02: Every ideal of a commutative Noetherian ring has finitely many minimal primes. -/
def finiteMinimalPrimesType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R),
    I.minimalPrimes.Finite

end Specs.KTheoryFoundations

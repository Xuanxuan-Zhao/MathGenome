import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

namespace KTheoryFoundations

/-- SA02: The set of prime ideals minimal over an ideal of a commutative Noetherian
ring is finite. -/
theorem finiteMinimalPrimes (R : Type*) [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    I.minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing R I

end KTheoryFoundations

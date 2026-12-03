import Mathlib.RingTheory.DedekindDomain.Dvr

namespace KTheoryFoundations

/-- The localization of a Dedekind domain at a nonzero prime ideal is a discrete
valuation ring. -/
theorem isDiscreteValuationRing_atPrime (R : Type*) [CommRing R] [IsDedekindDomain R]
    (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) : IsDiscreteValuationRing (Localization.AtPrime p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp (Localization.AtPrime p)

end KTheoryFoundations

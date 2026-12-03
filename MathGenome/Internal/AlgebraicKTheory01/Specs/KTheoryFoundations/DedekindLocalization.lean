import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace Specs.KTheoryFoundations

universe u

/-- SA04, DVR assertion: the localization of a Dedekind domain at a nonzero prime
ideal is a discrete valuation ring. -/
def dedekindLocalizationDvr : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDedekindDomain R] (p : Ideal R) [p.IsPrime],
    p ≠ ⊥ → IsDiscreteValuationRing (Localization.AtPrime p)

end Specs.KTheoryFoundations

import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.FiniteType

namespace Specs.GeoVolumeTwo.EtaArithmeticNormal
universe u

/-- Normalization in the fraction field of the local domain at any prime. -/
def finiteNormalization : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [Algebra.FiniteType ℤ R]
    (P : Ideal R) [P.IsPrime],
    let B := Localization.AtPrime P
    Module.Finite B (integralClosure B (FractionRing B))

end Specs.GeoVolumeTwo.EtaArithmeticNormal

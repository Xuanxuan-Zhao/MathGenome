import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace Specs.GeoVolumeTwo.NormalOpen
universe u v

def fieldBase : Prop :=
  ∀ (k : Type u) (C : Type v) [Field k] [CommRing C] [IsDomain C] [Algebra k C]
    [Algebra.EssFiniteType k C], ringKrullDim C ≤ 2 →
      IsOpen {p : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)}

def seriesBase : Prop :=
  ∀ (k : Type u) (C : Type v) [Field k] [CommRing C] [IsDomain C]
    [Algebra (MvPowerSeries (Fin 2) k) C] [Algebra.EssFiniteType (MvPowerSeries (Fin 2) k) C],
    ringKrullDim C ≤ 2 →
      IsOpen {p : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime p.asIdeal)}

end Specs.GeoVolumeTwo.NormalOpen

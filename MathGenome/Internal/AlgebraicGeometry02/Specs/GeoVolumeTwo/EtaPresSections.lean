import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBasis
import Mathlib.CategoryTheory.Presentable.Finite

open CategoryTheory Limits AlgebraicGeometry Opposite GeoVolumeTwo.Etale
universe u
namespace Specs.GeoVolumeTwo.EtaPresSections

def sections : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [CommRing R] (U : X.Etale), qcqs X U →
      PreservesFilteredColimitsOfSize.{u,u}
        ((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op U))

def compactFree : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (R : Type u) [CommRing R] (U : X.Etale), qcqs X U →
      IsFinitelyPresentable.{u} (free R U)

end Specs.GeoVolumeTwo.EtaPresSections

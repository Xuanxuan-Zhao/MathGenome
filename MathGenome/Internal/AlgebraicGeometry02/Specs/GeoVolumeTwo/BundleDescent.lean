import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BundleQuotients

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open Specs.SchemeFoundations.RepresentableProjectivePoints

universe u
namespace Specs.GeoVolumeTwo.BundleDescent

def existence : Prop :=
  ∀ {S : Scheme.{u}} (E : S.Modules), IsFiniteLocallyFree E →
    ∃ (P : Over S) (L : LineBundle P.left) (q : (modulePullback P.hom).obj E ⟶ L.val),
      BundleQuotients.Universal E P L q

end Specs.GeoVolumeTwo.BundleDescent

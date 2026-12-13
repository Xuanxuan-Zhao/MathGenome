import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaComparisonDescent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA04

open CategoryTheory AlgebraicGeometry
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u
namespace Specs.GeoVolumeTwo.EtaProjectiveReduction

def reduction : Prop :=
  ∀ (d : continuousChange.{u}) (s : System AddCommGrpCat.{u} d),
    (∀ S : Scheme.{u}, UniversalComparison s (projectiveSpace S 1).hom) →
    ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f], UniversalComparison s f

end Specs.GeoVolumeTwo.EtaProjectiveReduction

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory
universe u
namespace GeoVolumeTwo.MotCompactSize
open Mot

def expected : Prop :=
  ∀ {C J : SSet.{u+1}} [C.Quasicategory], Small.{u} J.N →
    FilteredAt Cardinal.aleph0.{u} J → ∀ (x : Vertex C), Compact.{u+1,u} x →
    ∀ (f : J ⟶ C) (c : Vertex (cocones f)), IsColimit f c →
      (∀ j : Vertex J, SmallMapping.{u+1,u} x (f.app _ j)) →
      SmallMapping.{u+1,u} x (apex f c)

end GeoVolumeTwo.MotCompactSize

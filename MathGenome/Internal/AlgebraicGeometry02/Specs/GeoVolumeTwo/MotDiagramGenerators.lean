import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategories

open CategoryTheory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.DiagramGenerators

abbrev Ambient := Mapping (nerve PointedArity.{u+1}) Categories.{u}

def Expected.generators : Prop :=
  ∃ κ : Cardinal.{u}, κ.IsRegular ∧
    ∃ G : Set (Vertex Ambient.{u}), Small.{u} G ∧ (∀ x ∈ G, CompactAt κ x) ∧
      ∀ y : Vertex Ambient.{u}, ∃ J : SSet.{u+1}, Small.{u} J.N ∧ FilteredAt κ J ∧
        ∃ f : J ⟶ Ambient, (∀ j : Vertex J, f.app _ j ∈ G) ∧
          ∃ c : Vertex (cocones f), IsColimit f c ∧ apex f c = y

end GeoVolumeTwo.Mot.DiagramGenerators

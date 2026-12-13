import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory
open scoped Simplicial
universe u v

namespace GeoVolumeTwo.Mot.RelationsRank.Expected

/-- A common higher compactness rank with a new filtered presentation at that rank. -/
def raised : Prop :=
  ∀ (C : SSet.{u}), Presentable.{u,v} C →
    ∀ S : Set (C _⦋1⦌), Small.{v} S →
    ∃ κ : Cardinal.{v}, κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      (∀ a ∈ S, CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)) ∧
      ∃ G : Set (Vertex C), Small.{v} G ∧
        (∀ x ∈ G, ∀ y : Vertex C, SmallMapping.{u,v} x y) ∧
        (∀ x ∈ G, CompactAt κ x) ∧
        ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
          ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
            ∃ c, IsColimit f c ∧ apex f c = y

end GeoVolumeTwo.Mot.RelationsRank.Expected

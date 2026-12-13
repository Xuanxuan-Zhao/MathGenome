import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory
universe u v
namespace GeoVolumeTwo.MotRelationsRank
open Mot

def ModelFor (C : SSet.{u}) (G : Set (Vertex C)) : Prop :=
  ∃ (D : SSet.{u}) (i : D ⟶ C), (∀ m, Small.{v} (D.obj m)) ∧
    ∀ (K : SSet.{u}) (f : K ⟶ C), (∀ j : Vertex K, f.app _ j ∈ G) →
      ∃ g : K ⟶ D, ∀ c, IsColimit (g ≫ i) c →
        ∃ b, IsColimit f b ∧ apex f b = apex _ c

end GeoVolumeTwo.MotRelationsRank

namespace GeoVolumeTwo.Mot.RelationsRankModel.Expected
open GeoVolumeTwo.MotRelationsRank

def models : Prop :=
  ∀ C : SSet.{u}, Presentable.{u,v} C → ∀ G : Set (Vertex C), Small.{v} G →
    (∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y) → ModelFor.{u,v} C G

end GeoVolumeTwo.Mot.RelationsRankModel.Expected

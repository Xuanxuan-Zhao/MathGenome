import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsTransfer

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial
universe u v

namespace GeoVolumeTwo.Mot.RelationsCells.Expected
open CellTests

/-- Each vertex has a universal arrow to the local objects which is also
inverted by every cocontinuous functor inverting the relations. -/
def cells : Prop :=
  ∀ (C : SSet.{u}), Presentable.{u,v} C →
    ∀ S : Set (C _⦋1⦌), Small.{v} S →
    ∀ κ : Cardinal.{v}, κ.IsRegular → Cardinal.aleph0 < κ →
    (∀ a ∈ S, CompactAt κ (C.δ 1 a) ∧ CompactAt κ (C.δ 0 a)) →
    ∀ G : Set (Vertex C), Small.{v} G →
    (∀ x ∈ G, ∀ y : Vertex C, SmallMapping.{u,v} x y) →
    (∀ x ∈ G, CompactAt κ x) →
    (∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
      ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
        ∃ c, IsColimit f c ∧ apex f c = y) →
    ∀ x : Vertex C, ∃ (y : Vertex C) (b : Vertex (Mapping Δ[1] C)),
      (∀ a ∈ S, Orthogonal a y) ∧
      (evalAt C 1 0).app _ b = x ∧ (evalAt C 1 1).app _ b = y ∧
      let e := SSet.yonedaEquiv ((ρ_ Δ[1]).inv ≫ uncurry (SSet.const (X := 𝟙_ SSet) b))
      (∀ z : Vertex C, (∀ a ∈ S, Orthogonal a z) → Orthogonal e z) ∧
      ∀ (Y : SSet.{u}) [Y.Quasicategory] (F : C ⟶ Y),
        (∀ J : SSet.{u}, Small.{v} J.N → ∀ (f : J ⟶ C) c, IsColimit f c →
          ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d) →
        (∀ a ∈ S, IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (F.app _ a)))) →
        IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (F.app _ e)))

end GeoVolumeTwo.Mot.RelationsCells.Expected

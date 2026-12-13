import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces
noncomputable section
universe u v
namespace GeoVolumeTwo.MotSpaces
open GeoVolumeTwo.Mot CategoryTheory
abbrev Space := @GeoVolumeTwo.Mot.Space.{u}
abbrev InfinityCategory := @GeoVolumeTwo.Mot.InfinityCategory.{u}
abbrev Product := @GeoVolumeTwo.Mot.Product.{u}
abbrev Mapping := @GeoVolumeTwo.Mot.Mapping.{u}
abbrev FunctorMap := @GeoVolumeTwo.Mot.FunctorMap.{u}
abbrev Transformation := @GeoVolumeTwo.Mot.Transformation.{u}
abbrev mappingSpace := @GeoVolumeTwo.Mot.mappingSpace.{u}
abbrev homotopyGroup := @GeoVolumeTwo.Mot.homotopyGroup.{u}
abbrev onGroup := @GeoVolumeTwo.Mot.onGroup.{u}
abbrev WeakEquivalence := @GeoVolumeTwo.Mot.WeakEquivalence.{u}
abbrev cones := @GeoVolumeTwo.Mot.cones.{u}
abbrev cocones := @GeoVolumeTwo.Mot.cocones.{u}
abbrev IsLimit := @GeoVolumeTwo.Mot.IsLimit.{u}
abbrev IsColimit := @GeoVolumeTwo.Mot.IsColimit.{u}
abbrev PreservesAt := @GeoVolumeTwo.Mot.PreservesAt.{u}
abbrev Spaces := @GeoVolumeTwo.Mot.Spaces.{u}
abbrev Categories := @GeoVolumeTwo.Mot.Categories.{u}
abbrev CategoricalEquivalence := @GeoVolumeTwo.Mot.CategoricalEquivalence.{u}
abbrev segalMap := @GeoVolumeTwo.Mot.segalMap.{u}
abbrev SymmetricMonoidal := @GeoVolumeTwo.Mot.SymmetricMonoidal.{u}
abbrev StrongSymmetricMonoidal := @GeoVolumeTwo.Mot.StrongSymmetricMonoidal.{u}
def FilteredAt (κ : Cardinal.{v}) (J : SSet.{u}) : Prop :=
  J.Quasicategory ∧ ∀ (K : SSet.{u}),
    Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ →
    ∀ f : K ⟶ J, Nonempty (Vertex (cocones f))
abbrev CompactAt := @GeoVolumeTwo.Mot.CompactAt.{u,v}
abbrev Compact := @GeoVolumeTwo.Mot.Compact.{u,v}
abbrev HasSmallColimits := @GeoVolumeTwo.Mot.HasSmallColimits.{u,v}
abbrev SmallMapping := @GeoVolumeTwo.Mot.SmallMapping.{u,v}
def AccessibleAt (κ : Cardinal.{v}) (C : SSet.{u}) : Prop :=
  C.Quasicategory ∧ κ.IsRegular ∧
  (∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
    ∀ f : J ⟶ C, ∃ c, IsColimit f c) ∧
  ∃ G : Set (Vertex C), Small.{v} G ∧
    (∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u,v} x y) ∧ (∀ x ∈ G, CompactAt κ x) ∧
    ∀ y : Vertex C, ∃ J : SSet.{u}, Small.{v} J.N ∧ FilteredAt κ J ∧
      ∃ f : J ⟶ C, (∀ j : Vertex J, f.app _ j ∈ G) ∧
        ∃ c, IsColimit f c ∧ apex f c = y
abbrev Accessible := @GeoVolumeTwo.Mot.Accessible.{u,v}
abbrev Presentable := @GeoVolumeTwo.Mot.Presentable.{u,v}
end GeoVolumeTwo.MotSpaces

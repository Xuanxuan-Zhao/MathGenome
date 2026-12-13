import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactTests

open CategoryTheory SSet
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.MotCompactPushout
open Mot

def P {J C : SSet.{u}} (f : J ⟶ C) (c : Vertex (cocones f)) (K : SSet.{u}) : Prop :=
  ∀ D : K ⟶ C, (∀ k : Vertex K, PreservesAt (D.app _ k) f c) →
    ∃ d, MappingPointwise.imageCocone (diagonal K C) f c d ∧
      PreservesAt (Named D) (f ≫ diagonal K C) d

def expected : Prop :=
  ∀ (κ : Cardinal.{v}), κ.IsRegular →
    ∀ (C : SSet.{u}) [C.Quasicategory] (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
    ∀ (f : J ⟶ C) (c : Vertex (cocones f))
      {U V W X : SSet.{u}} {a : U ⟶ V} {b : U ⟶ W} {i : V ⟶ X} {j : W ⟶ X},
      Mono b → IsPushout a b i j → P f c U → P f c V → P f c W → P f c X

end GeoVolumeTwo.MotCompactPushout

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactTests

open CategoryTheory
noncomputable section
universe u v
namespace GeoVolumeTwo.MotCompactTower
open Mot SSet

/-- The mapped cocone is specified by both its apex and its entire transformation. -/
def Works {J C : SSet.{u}} (f : J ⟶ C) (c : Vertex (cocones f)) (K : SSet.{u}) : Prop :=
  ∀ D : K ⟶ C, (∀ k : Vertex K, PreservesAt (D.app _ k) f c) →
    ∃ d, MappingPointwise.imageCocone (diagonal K C) f c d ∧
      PreservesAt (Named D) (f ≫ diagonal K C) d

def expected : Prop :=
  ∀ (κ : Cardinal.{v}), κ.IsRegular →
    ∀ (C : SSet.{u}) [C.Quasicategory] (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
    ∀ (f : J ⟶ C) (c : Vertex (cocones f)), Cardinal.aleph0 < κ →
    ∀ K : SSet.{u}, HasCardinalLT K.N κ →
    ∀ R : ℕ →o K.Subcomplex, (⨆ i, R i) = ⊤ →
      (∀ i, Works f c (R i)) → Works f c K

end GeoVolumeTwo.MotCompactTower

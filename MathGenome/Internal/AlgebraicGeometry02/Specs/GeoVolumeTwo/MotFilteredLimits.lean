import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotFilteredLimits.Expected
open GeoVolumeTwo.Mot

def preservation : Prop :=
  ∀ (κ : Cardinal.{u}), κ.IsRegular → ∀ J : SSet.{u+1}, Small.{u} J.N →
    FilteredAt κ J →
    ∀ P : Mapping J Spaces.{u} ⟶ Spaces.{u},
      (∃ H : Mapping J Spaces.{u} ⟶ Mapping Δ[1] (Mapping J Spaces.{u}),
        H ≫ evalAt _ 1 0 = 𝟙 _ ∧ H ≫ evalAt _ 1 1 = P ≫ diagonal J Spaces ∧
        ∀ f : J ⟶ Spaces.{u}, ∃ c, IsColimit f c ∧ apex f c = P.app _ (Named f) ∧
          c.val.2 = H.app _ (Named f)) →
      ∀ K : SSet.{u+1}, Cardinal.lift.{u} (Cardinal.mk K.N) < Cardinal.lift.{u+1} κ →
      ∀ (D : K ⟶ Mapping J Spaces.{u}) (d : Vertex (cones D)), IsLimit D d →
        ∃ e, Diagram.imageCone P D d e ∧ IsLimit (D ≫ P) e

end GeoVolumeTwo.MotFilteredLimits.Expected

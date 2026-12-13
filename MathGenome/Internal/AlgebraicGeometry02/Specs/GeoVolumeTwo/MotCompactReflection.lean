import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalClosed
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.CompactReflection

def Expected : Prop :=
  ∀ (C D : SSet.{u+1}) [C.Quasicategory] [D.Quasicategory],
    HasSmallColimits.{u+1,u} C →
    ∀ (L : C ⟶ D) (R : D ⟶ C),
    (∀ x y : Vertex D, ∃ e : mappingSpace x y ⟶ mappingSpace (R.app _ x) (R.app _ y),
      e ≫ forgetEndpoints _ _ = forgetEndpoints _ _ ≫ (ihom Δ[1]).map R ∧ WeakEquivalence e) →
    ∀ η : C ⟶ Mapping Δ[1] C, η ≫ evalAt _ 1 0 = 𝟙 _ → η ≫ evalAt _ 1 1 = L ≫ R →
    (∀ (x : Vertex C) (y : Vertex D),
      ∃ (e : mappingSpace ((L ≫ R).app _ x) (R.app _ y) ⟶ mappingSpace x (R.app _ y))
        (h : mappingSpace ((L ≫ R).app _ x) (R.app _ y) ⟶ Mapping Δ[2] C),
        WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const (η.app _ x) ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ∧
        h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) →
    HasSmallColimits.{u+1,u} D ∧
    (∀ J : SSet.{u+1}, Small.{u} J.N → ∀ (f : J ⟶ C) c, IsColimit f c →
      ∃ d, Diagram.imageCocone L f c d ∧ IsColimit _ d) ∧
    ((∀ J : SSet.{u+1}, Small.{u} J.N → FilteredAt Cardinal.aleph0.{u} J →
       ∀ (f : J ⟶ D) c, IsColimit (f ≫ R) c → ∃ y : Vertex D, Nonempty
         (SSet.HomotopyCategory.mk (apex _ c) ≅ SSet.HomotopyCategory.mk (R.app _ y))) →
     ∀ J : SSet.{u+1}, Small.{u} J.N → FilteredAt Cardinal.aleph0.{u} J →
       ∀ (f : J ⟶ D) c, IsColimit f c →
         ∃ d, Diagram.imageCocone R f c d ∧ IsColimit _ d)

end GeoVolumeTwo.Mot.CompactReflection

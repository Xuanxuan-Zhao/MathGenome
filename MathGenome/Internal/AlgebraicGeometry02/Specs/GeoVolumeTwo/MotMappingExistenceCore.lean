import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.MappingExistenceCore.Expected

def isColimit_iff : Prop :=
  ∀ {J C : SSet.{u}} [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cocones f)),
    IsColimit f c ↔ ∀ x : Vertex C,
      ∃ (e : mappingSpace (apex f c) x ⟶ mappingSpace (Named f) ((diagonal J C).app _ x))
        (h : mappingSpace (apex f c) x ⟶ Mapping Δ[2] (Mapping J C)),
        WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (diagonal J C) ∧
        h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

def isLimit_iff : Prop :=
  ∀ {J C : SSet.{u}} [C.Quasicategory] (f : J ⟶ C) (c : Vertex (cones f)),
    IsLimit f c ↔ ∀ x : Vertex C,
      ∃ (e : mappingSpace x c.val.1 ⟶ mappingSpace ((diagonal J C).app _ x) (Named f))
        (h : mappingSpace x c.val.1 ⟶ Mapping Δ[2] (Mapping J C)),
        WeakEquivalence e ∧ h ≫ edgeRestriction _ 0 = SSet.const c.val.2 ∧
        h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (diagonal J C) ∧
        h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

end GeoVolumeTwo.Mot.MappingExistenceCore.Expected

import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.MappingUniversal
namespace Expected
def universalMaps : Prop :=
  ∀ {J C : SSet.{u}} [C.Quasicategory] (f : J ⟶ C) (x : Vertex C),
    (∀ c, IsColimit f c →
      ∃ (e : mappingSpace (apex f c) x ⟶ mappingSpace (Named f) ((diagonal J C).app _ x))
        (h : mappingSpace (apex f c) x ⟶ Mapping Δ[2] (Mapping J C)),
        WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const c.val.2 ∧
        h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (diagonal J C) ∧
        h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _) ∧
    (∀ c, IsLimit f c →
      ∃ (e : mappingSpace x c.val.1 ⟶ mappingSpace ((diagonal J C).app _ x) (Named f))
        (h : mappingSpace x c.val.1 ⟶ Mapping Δ[2] (Mapping J C)),
        WeakEquivalence e ∧ h ≫ edgeRestriction _ 0 = SSet.const c.val.2 ∧
        h ≫ edgeRestriction _ 2 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (diagonal J C) ∧
        h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _)

end Expected
end GeoVolumeTwo.Mot.MappingUniversal

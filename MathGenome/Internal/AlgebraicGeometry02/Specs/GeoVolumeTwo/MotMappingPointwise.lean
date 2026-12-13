import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.MappingPointwise
open MappingCore

variable {A B C J K T : SSet.{u}}

def HasLimits (C : SSet.{u}) : Prop :=
  ∀ (J : SSet.{u}), Small.{v} J.N → ∀ f : J ⟶ C, ∃ c, IsLimit f c

/-- The image apex and the entire image transformation, including higher simplices. -/
def imageCone (p : C ⟶ B) (f : J ⟶ C) (c : Vertex (cones f))
    (d : Vertex (cones (f ≫ p))) : Prop :=
  d.val.1 = p.app _ c.val.1 ∧
  d.val.2 = ((ihom Δ[1]).map ((ihom J).map p)).app _ c.val.2

def imageCocone (p : C ⟶ B) (f : J ⟶ C) (c : Vertex (cocones f))
    (d : Vertex (cocones (f ≫ p))) : Prop :=
  d.val.1 = p.app _ c.val.1 ∧
  d.val.2 = ((ihom Δ[1]).map ((ihom J).map p)).app _ c.val.2

namespace Expected

def pointwiseIso : Prop :=
  ∀ {J C : SSet.{u}} [C.Quasicategory] {x y : (Mapping J C).HomotopyCategory}
    (f : x ⟶ y), IsIso f ↔ ∀ j : Vertex J, IsIso ((SSet.mapHomotopyCategory (evaluate C j)).map f)

def diagramMaps : Prop :=
  ∀ {J C : SSet.{u}} (F G : J ⟶ C),
    ∃ e : ∀ T : SSet.{u}, (T ⟶ mappingSpace (Named F) (Named G)) ≃ Prism T F G,
      ∀ {T U : SSet.{u}} (a : U ⟶ T) (p : T ⟶ mappingSpace (Named F) (Named G)),
        (e U (a ≫ p)).val = (J ◁ (Δ[1] ◁ a)) ≫ (e T p).val

def completeSpaces : Prop :=
  HasLimits.{u+1,u} Spaces.{u} ∧ HasSmallColimits.{u+1,u} Spaces.{u}

def pointwise : Prop :=
  ∀ K : SSet.{u+1}, Small.{u} K.N →
  HasLimits.{u+1,u} (Mapping K Spaces.{u}) ∧ HasSmallColimits.{u+1,u} (Mapping K Spaces.{u}) ∧
  ∀ (J : SSet.{u+1}), Small.{u} J.N → ∀ f : J ⟶ Mapping K Spaces.{u},
    (∀ c, IsLimit f c ↔ ∀ k : Vertex K, ∃ d, imageCone (evaluate _ k) f c d ∧
      IsLimit (f ≫ evaluate _ k) d) ∧
    (∀ c, IsColimit f c ↔ ∀ k : Vertex K, ∃ d, imageCocone (evaluate _ k) f c d ∧
      IsColimit (f ≫ evaluate _ k) d)

end Expected
end GeoVolumeTwo.Mot.MappingPointwise

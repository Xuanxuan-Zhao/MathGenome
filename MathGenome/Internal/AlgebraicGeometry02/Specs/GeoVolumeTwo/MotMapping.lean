import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingPointwise
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCopowers

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Diagram

variable {A B C J : SSet.{u}}

/- Keep the diagram interface in this namespace while sharing the definitions
of evaluation, images of cones and the two parameterized mapping formulas. -/
abbrev evaluate (C : SSet.{u}) (j : Vertex J) := MappingCore.evaluate C j

abbrev HasLimits (C : SSet.{u}) : Prop := MappingPointwise.HasLimits.{u,v} C

abbrev imageCone (p : C ⟶ B) (f : J ⟶ C) (c : Vertex (cones f))
    (d : Vertex (cones (f ≫ p))) : Prop := MappingPointwise.imageCone p f c d

abbrev imageCocone (p : C ⟶ B) (f : J ⟶ C) (c : Vertex (cocones f))
    (d : Vertex (cocones (f ≫ p))) : Prop := MappingPointwise.imageCocone p f c d

abbrev atEnd (i : Fin 2) (T : SSet.{u}) := MappingCore.atEnd i T

abbrev Prism (T : SSet.{u}) (F G : J ⟶ C) := MappingCore.Prism T F G

abbrev pathPullback (f : A ⟶ C) (g : B ⟶ C) := MappingCore.pathPullback f g

abbrev SpanData (T : SSet.{u}) (f : A ⟶ C) (g : B ⟶ C) := MappingCore.SpanData T f g

abbrev objectSpace (x : Vertex Spaces.{u}) := MappingCopowers.objectSpace x

namespace Expected

def spaces : Prop := Spaces.{u}.Quasicategory ∧ Function.Surjective
  (fun x : Vertex Spaces.{u} => (x.ob 0 : Space.{u}))

def homSpaces : Prop :=
  ∀ x y : Vertex Spaces.{u}, (mappingSpace x y).KanComplex ∧
    ∃ e : mappingSpace x y ⟶ SSet.uliftFunctor.{u+1,u}.obj
      (Mapping (objectSpace x) (objectSpace y)), WeakEquivalence e

def exponentials : Prop :=
  (∀ (A B : SSet.{u}) [B.KanComplex], (Mapping A B).KanComplex) ∧
  (∀ (A B : SSet.{u}) [B.Quasicategory], (Mapping A B).Quasicategory)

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

def copowers : Prop :=
  ∀ (K : SSet.{u+1}), Small.{u} K.N → ∀ (A : Space.{u}) (F : Vertex (Mapping K Spaces.{u})),
    ∃ c, IsColimit (SSet.const (X := SSet.uliftFunctor.{u+1,u}.obj A.val) F) c ∧
      ∀ k : Vertex K, ∃ e : objectSpace ((evaluate _ k).app _ c.val.1) ⟶
        A.val ⊗ objectSpace ((evaluate _ k).app _ F), WeakEquivalence e

def pullbacks : Prop :=
  ∀ {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (f : A ⟶ C) (g : B ⟶ C), (pathPullback f g).KanComplex ∧
    ∃ e : ∀ T : SSet.{u}, (T ⟶ pathPullback f g) ≃ SpanData T f g,
      ∀ (T : SSet.{u}) (p : T ⟶ pathPullback f g),
        (e T p).val = (p ≫ first _ _ ≫ fst A B, p ≫ first _ _ ≫ snd A B,
          uncurry (p ≫ second _ _))

/-- The composite is chosen by a family of triangles with the two given sides. -/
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

def tensorMaps : Prop :=
  ∀ {C A : SSet.{u}} [C.Quasicategory] [A.KanComplex] (x y : Vertex C)
    (c : Vertex (cocones (SSet.const (X := A) x))), IsColimit _ c →
    ∃ e : mappingSpace c.val.1 y ⟶ Mapping A (mappingSpace x y), WeakEquivalence e

end Expected
end GeoVolumeTwo.Mot.Diagram

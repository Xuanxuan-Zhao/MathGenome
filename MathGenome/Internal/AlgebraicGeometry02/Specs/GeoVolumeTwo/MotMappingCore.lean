import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.MappingCore

variable {A B C J T : SSet.{u}}

def evaluate (C : SSet.{u}) (j : Vertex J) : Mapping J C ⟶ C :=
  (λ_ _).inv ≫ (SSet.const j ▷ _) ≫ uncurry (𝟙 (Mapping J C))

def atEnd (i : Fin 2) (T : SSet.{u}) : T ⟶ Δ[1] ⊗ T :=
  lift (SSet.const (SSet.stdSimplex.const 1 i _)) (𝟙 T)

/-- Parameterized coherent transformations with both restrictions prescribed. -/
def Prism (T : SSet.{u}) (F G : J ⟶ C) :=
  { H : J ⊗ (Δ[1] ⊗ T) ⟶ C //
    (J ◁ atEnd 0 T) ≫ H = fst J T ≫ F ∧ (J ◁ atEnd 1 T) ≫ H = fst J T ≫ G }

def pathPullback (f : A ⟶ C) (g : B ⟶ C) :=
  paths (fst A B ≫ f) (snd A B ≫ g)

def SpanData (T : SSet.{u}) (f : A ⟶ C) (g : B ⟶ C) :=
  { z : (T ⟶ A) × (T ⟶ B) × (Δ[1] ⊗ T ⟶ C) //
    atEnd 0 T ≫ z.2.2 = z.1 ≫ f ∧ atEnd 1 T ≫ z.2.2 = z.2.1 ≫ g }

namespace Expected

def spaces : Prop := Spaces.{u}.Quasicategory ∧ Function.Surjective
  (fun x : Vertex Spaces.{u} => (x.ob 0 : Space.{u}))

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

def pullbacks : Prop :=
  ∀ {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (f : A ⟶ C) (g : B ⟶ C), (pathPullback f g).KanComplex ∧
    ∃ e : ∀ T : SSet.{u}, (T ⟶ pathPullback f g) ≃ SpanData T f g,
      ∀ (T : SSet.{u}) (p : T ⟶ pathPullback f g),
        (e T p).val = (p ≫ first _ _ ≫ fst A B, p ≫ first _ _ ≫ snd A B,
          uncurry (p ≫ second _ _))


def pathsQuasi : Prop :=
  ∀ {A C : SSet.{u}} [A.Quasicategory] [C.Quasicategory] (f g : A ⟶ C),
    (paths f g).Quasicategory

def mappingKan : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory] (x y : Vertex C), (mappingSpace x y).KanComplex

end Expected
end GeoVolumeTwo.Mot.MappingCore

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Sites
import Mathlib.CategoryTheory.Sites.ConcreteSheafification

open CategoryTheory CategoryTheory.GrothendieckTopology CategoryTheory.Limits Opposite
namespace Specs.JointFoundations.FND08

universe w v u
noncomputable section

def sitePlusType := ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C), (Cᵒᵖ ⥤ Type (max u v w)) ⥤ Cᵒᵖ ⥤ Type (max u v w)

abbrev sitePlus {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) : (Cᵒᵖ ⥤ Type (max u v w)) ⥤ Cᵒᵖ ⥤ Type (max u v w) :=
  J.plusFunctor _

def sitePlusUnitType := ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C), 𝟭 (Cᵒᵖ ⥤ Type (max u v w)) ⟶ sitePlus.{w} J

abbrev sitePlusUnit {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) : 𝟭 (Cᵒᵖ ⥤ Type (max u v w)) ⟶ sitePlus.{w} J :=
  J.toPlusNatTrans _

def plusMatching : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S : J.Cover X),
    ∃ e : Matching S.val F ≃ Meq F S,
      ∀ a (i : S.Arrow), e a i = matchingValues S.val F a i.f i.hf

def plusColimit : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C},
    ((sitePlus J).obj F).obj (op X) = colimit (J.diagram F X)

def plusRefinement : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S T : J.Cover X) (h : T ⟶ S) (a : Meq F S),
    Meq.equiv F T ((J.diagram F X).map h.op ((Meq.equiv F S).symm a)) = a.refine h

def plusRepresentative : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (z : ((sitePlus J).obj F).obj (op X)),
    ∃ (S : J.Cover X) (a : Meq F S), z = Plus.mk a

def plusEquality : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S T : J.Cover X) (a : Meq F S) (b : Meq F T),
    Plus.mk a = Plus.mk b ↔
      ∃ (W : J.Cover X) (i : W ⟶ S) (j : W ⟶ T), a.refine i = b.refine j

def plusPullback : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S : J.Cover X) (a : Meq F S) {Y : C} (g : Y ⟶ X),
    ((sitePlus J).obj F).map g.op (Plus.mk a) = Plus.mk (a.pullback g)

def plusUnitSection : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (z : F.obj (op X)),
    ((sitePlusUnit J).app F).app (op X) z = Plus.mk (Meq.mk (P := F) (⊤ : J.Cover X) z)

def plusLocal : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) {X : C} (S : J.Cover X) (a : Meq F S) (i : S.Arrow),
    ((sitePlus J).obj F).map i.f.op (Plus.mk a) = ((sitePlusUnit J).app F).app (op i.Y) (a i)

def plusSeparated : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)),
    SiteSeparated J ((sitePlus J).obj F)

def plusUnitInjective : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) (h : SiteSeparated J F) (X : C),
    Function.Injective (((sitePlusUnit J).app F).app (op X))

def plusSheaf : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type (max u v w)) (h : SiteSeparated J F),
    SiteSheaf J ((sitePlus J).obj F)

end
end Specs.JointFoundations.FND08

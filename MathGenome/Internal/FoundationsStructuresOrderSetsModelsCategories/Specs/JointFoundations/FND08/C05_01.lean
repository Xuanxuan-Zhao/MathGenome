import Mathlib.CategoryTheory.Localization.Predicate

open CategoryTheory CategoryTheory.Functor
namespace Specs.JointFoundations.FND08.C05_01

universe u v w

/-- The path quotient uses only the original universe for both objects and arrows. -/
def construction : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : MorphismProperty C),
    Function.Bijective W.Q.obj ∧ W.IsInvertedBy W.Q ∧
    Small.{u} (Σ X Y : W.Localization, X ⟶ Y)

def strictExtension : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : MorphismProperty C)
    {D : Type v} [Category.{w} D] (F : C ⥤ D),
    W.IsInvertedBy F ↔ ∃! G : W.Localization ⥤ D, W.Q ⋙ G = F

def precomposition : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : MorphismProperty C)
    (D : Type v) [Category.{w} D],
    (Localization.Construction.WhiskeringLeftEquivalence.functor W D).IsEquivalence ∧
    ∀ F G : W.Localization ⥤ D,
      Function.Bijective (fun α : F ⟶ G => Functor.whiskerLeft W.Q α)

/-- Only essential surjectivity for the path quotient target and full faithfulness
for the second model target are needed from the second universal property. -/
def comparison : Prop :=
  ∀ {C : Type u} [SmallCategory C] (W : MorphismProperty C)
    {D : Type v} [Category.{w} D] (L : C ⥤ D),
    W.IsInvertedBy L →
    (∀ F : C ⥤ W.Localization, W.IsInvertedBy F →
      ∃ G : D ⥤ W.Localization, Nonempty (L ⋙ G ≅ F)) →
    ((whiskeringLeft C D D).obj L).Full →
    ((whiskeringLeft C D D).obj L).Faithful →
    ∃ e : W.Localization ≌ D, Nonempty (W.Q ⋙ e.functor ≅ L) ∧
      Nonempty (L ⋙ e.inverse ≅ W.Q)

end Specs.JointFoundations.FND08.C05_01

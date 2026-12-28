import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
namespace Specs.JointFoundations.FND08

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- The canonical cocone at b has legs η.app a ≫ L.map u.
Equality fixes both the chosen vertex and all legs, including u = 𝟙. -/
def chosenLeftKan : Prop :=
  ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (K : A ⥤ B) (F : A ⥤ C)
    (s : ∀ b, Cocone (CostructuredArrow.proj K b ⋙ F)),
    (∀ b, IsColimit (s b)) →
    ∃ (L : B ⥤ C) (η : F ⟶ K ⋙ L),
      (∀ b, (LeftExtension.mk L η).coconeAt b = s b) ∧
      (∀ G : B ⥤ C, Function.Bijective (fun β : L ⟶ G => η ≫ whiskerLeft K β)) ∧
      (∀ (G H : B ⥤ C) (β : L ⟶ G) (γ : G ⟶ H),
        η ≫ whiskerLeft K (β ≫ γ) = (η ≫ whiskerLeft K β) ≫ whiskerLeft K γ)

/-- The canonical cone at b has legs R.map u ≫ θ.app a. -/
def chosenRightKan : Prop :=
  ∀ {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {C : Type u₃} [Category.{v₃} C] (K : A ⥤ B) (F : A ⥤ C)
    (s : ∀ b, Cone (StructuredArrow.proj b K ⋙ F)),
    (∀ b, IsLimit (s b)) →
    ∃ (R : B ⥤ C) (θ : K ⋙ R ⟶ F),
      (∀ b, (RightExtension.mk R θ).coneAt b = s b) ∧
      (∀ G : B ⥤ C, Function.Bijective (fun β : G ⟶ R => whiskerLeft K β ≫ θ)) ∧
      (∀ (G H : B ⥤ C) (β : G ⟶ R) (γ : H ⟶ G),
        whiskerLeft K (γ ≫ β) ≫ θ = whiskerLeft K γ ≫ (whiskerLeft K β ≫ θ))

end Specs.JointFoundations.FND08

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Nerve

open CategoryTheory
open scoped Simplicial
namespace JointFoundations.FND08
universe v u

abbrev Nerve (A : Type u) [Category.{v} A] : SSet.{max u v} :=
  CategoryTheory.nerve A

abbrev NerveMap {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B) :
    Nerve A ⟶ Nerve B :=
  CategoryTheory.nerveMap F

abbrev NerveFunctor : Cat.{v, u} ⥤ SSet.{max u v} :=
  CategoryTheory.nerveFunctor

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

theorem nerve_degree (A : Type u) [Category.{v} A] (n : ℕ) :
    (Nerve A) _⦋n⦌ = (Fin (n + 1) ⥤ A) := rfl

theorem nerve_restrict {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (X : Fin (n + 1) ⥤ A) :
    (Nerve A).map f.op X = (SimplexCategory.toCat.map f).toFunctor ⋙ X := rfl

theorem nerve_postcompose {n : ℕ} (F : A ⥤ B) (X : Fin (n + 1) ⥤ A) :
    (NerveMap F).app (Opposite.op ⦋n⦌) X = X ⋙ F := rfl

end JointFoundations.FND08

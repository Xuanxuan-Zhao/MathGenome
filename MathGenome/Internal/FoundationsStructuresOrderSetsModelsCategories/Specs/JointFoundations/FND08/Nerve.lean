import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe v u

def NerveType := ∀ (A : Type u) [Category.{v} A], SSet.{max u v}

/-- Degree n consists of functors from Fin (n+1), restricted by precomposition. -/
abbrev Nerve (A : Type u) [Category.{v} A] : SSet.{max u v} :=
  CategoryTheory.nerve A

def NerveMapType := ∀ {A B : Type u} [Category.{v} A] [Category.{v} B],
  (A ⥤ B) → (Nerve A ⟶ Nerve B)

/-- Postcomposition on each simplex. -/
abbrev NerveMap {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B) :
    Nerve A ⟶ Nerve B :=
  CategoryTheory.nerveMap F

def NerveFunctorType := Cat.{v, u} ⥤ SSet.{max u v}

abbrev NerveFunctor : Cat.{v, u} ⥤ SSet.{max u v} :=
  CategoryTheory.nerveFunctor

end Specs.JointFoundations.FND08

import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.Subobject.Basic

universe w v u

namespace Specs.UniversalAlgebra

open CategoryTheory

/-- In a locally finitely presentable category, each subobject type is small
in the universe of the filtered presentations. -/
def smallSubobjectOfLocallyFinitelyPresentable : Prop :=
  ∀ (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C]
    (X : C), Small.{w} (Subobject X)

end Specs.UniversalAlgebra

import Mathlib.CategoryTheory.Presentable.LocallyPresentable

namespace Specs.UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- A locally finitely presentable category has limits of all small diagrams. -/
def hasLimitsOfSize_of_isLocallyFinitelyPresentable : Prop :=
  ∀ (C : Type u) [Category.{v} C] [IsLocallyFinitelyPresentable.{w} C],
    HasLimitsOfSize.{w, w} C

end Specs.UniversalAlgebra

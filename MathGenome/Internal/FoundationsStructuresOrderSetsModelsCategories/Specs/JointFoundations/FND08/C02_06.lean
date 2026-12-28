import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FilteredElements
import Mathlib.CategoryTheory.Limits.ColimitLimit
import Mathlib.CategoryTheory.Limits.Types.Limits

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe u w

def filteredRepresentativeEquality : Prop :=
  ∀ {I : Type u} [SmallCategory I] [IsFiltered I] (X : I ⥤ Type u)
    {i j : I} (x : X.obj i) (y : X.obj j),
    colimit.ι X i x = colimit.ι X j y ↔
      ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), X.map f x = X.map g y

-- The comparison takes its limit index first, so flip the curried diagram.
def cardinalFilteredComparison : Prop :=
  ∀ {I J : Type u} [SmallCategory I] [SmallCategory J]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered I κ],
    HasCardinalLT (Arrow J) κ → ∀ (Y : I × J ⥤ Type u),
    Function.Bijective (colimitLimToLimitColim (Functor.curry.obj Y).flip)

def filteredFiniteComparison : Prop :=
  ∀ {I J : Type u} [SmallCategory I] [SmallCategory J]
    [IsFiltered I] [Finite (Arrow J)] (Y : I × J ⥤ Type u),
    Function.Bijective (colimitLimToLimitColim (Functor.curry.obj Y).flip)

end Specs.JointFoundations.FND08

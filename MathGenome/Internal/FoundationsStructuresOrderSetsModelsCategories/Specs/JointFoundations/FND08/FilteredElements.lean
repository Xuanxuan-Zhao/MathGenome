import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Filtered
import Mathlib.CategoryTheory.Limits.Types.Colimits

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe u

def filteredColimit_representativeType : Prop :=
  ∀ {I : Type u} [SmallCategory I] [IsFiltered I] (X : I ⥤ Type u) (z : colimit X),
    ∃ (i : I) (x : X.obj i), colimit.ι X i x = z

def filteredColimit_eq_iffType : Prop :=
  ∀ {I : Type u} [SmallCategory I] [IsFiltered I] (X : I ⥤ Type u)
    {i j : I} (x : X.obj i) (y : X.obj j),
    colimit.ι X i x = colimit.ι X j y ↔
      ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), X.map f x = X.map g y

def filteredColimit_eq_iff_sameStageType : Prop :=
  ∀ {I : Type u} [SmallCategory I] [IsFiltered I] (X : I ⥤ Type u)
    {i : I} (x y : X.obj i),
    colimit.ι X i x = colimit.ι X i y ↔
      ∃ (k : I) (f : i ⟶ k), X.map f x = X.map f y

end Specs.JointFoundations.FND08

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Filtered
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.FilteredElements
import Mathlib.CategoryTheory.Limits.Types.Filtered

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08

universe u

theorem filteredColimit_representative {I : Type u} [SmallCategory I] [IsFiltered I]
    (X : I ⥤ Type u) (z : colimit X) :
    ∃ (i : I) (x : X.obj i), colimit.ι X i x = z :=
  Types.jointly_surjective' z

variable {I : Type u} [SmallCategory I] [IsFiltered I] (X : I ⥤ Type u)

theorem filteredColimit_eq_iff {i j : I} (x : X.obj i) (y : X.obj j) :
    colimit.ι X i x = colimit.ι X j y ↔
      ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), X.map f x = X.map g y :=
  Types.FilteredColimit.colimit_eq_iff X

theorem filteredColimit_eq_iff_sameStage {i : I} (x y : X.obj i) :
    colimit.ι X i x = colimit.ι X i y ↔
      ∃ (k : I) (f : i ⟶ k), X.map f x = X.map f y :=
  Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit X) x y

end JointFoundations.FND08

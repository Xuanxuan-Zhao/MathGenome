import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialHomology
import Mathlib.CategoryTheory.Filtered.Basic

/-! Filtered colimits of the normalized integral singular homology of realizations.
The coefficient module can be arbitrary and constant, in particular the lifted
integers for integral coefficients. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace KTheoryFoundations.FilteredRealizationHomologySpec

abbrev realizedHomology (A : ModuleCat.{u} ℤ) (n : ℕ) : SSet.{u} ⥤ ModuleCat.{u} ℤ :=
  TopologyModelSpec.realization ⋙ (SimplicialHomologySpec.singularHomology ℤ n).obj A

/-- The actual cocone legs, followed by realization and normalized singular homology,
exhibit the homology of the realization of the simplicial colimit as a colimit. -/
def preservesFilteredColimits : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ SSet.{u}} {c : Cocone F}, IsColimit c →
    ∀ (A : ModuleCat.{u} ℤ) (n : ℕ),
      Nonempty (IsColimit ((realizedHomology A n).mapCocone c))

/-- Every class comes from one stage, including in a sequence of natural ranks. -/
def exists_stage : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ SSet.{u}} {c : Cocone F}, IsColimit c →
    ∀ (A : ModuleCat.{u} ℤ) (n : ℕ) (z : (realizedHomology A n).obj c.pt),
      ∃ (i : J) (x : (realizedHomology A n).obj (F.obj i)),
        (realizedHomology A n).map (c.ι.app i) x = z

/-- Two representatives give the same class exactly when their maps to a
common stage agree. This includes the stabilization maps of a rank sequence. -/
def stage_eq_iff : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ SSet.{u}} {c : Cocone F}, IsColimit c →
    ∀ (A : ModuleCat.{u} ℤ) (n : ℕ) {i j : J}
      (x : (realizedHomology A n).obj (F.obj i)) (y : (realizedHomology A n).obj (F.obj j)),
      (realizedHomology A n).map (c.ι.app i) x = (realizedHomology A n).map (c.ι.app j) y ↔
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k),
          (realizedHomology A n).map (F.map f) x = (realizedHomology A n).map (F.map g) y

end KTheoryFoundations.FilteredRealizationHomologySpec

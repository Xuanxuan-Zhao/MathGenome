import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.InducedCategory

/-! Integral homology of filtered unions of reduced simplicial bars. -/

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace KTheoryFoundations.FilteredBarHomologySpec

open ReducedBarSpec

noncomputable section

/-- Reduced bars with the actual natural transformations of their rows as morphisms. -/
abbrev ReducedBars :=
  InducedCategory (SimplexCategoryᵒᵖ ⥤ SSet.{u}) ReducedSimplicialBar.rows

abbrev rows : ReducedBars.{u} ⥤ (SimplexCategoryᵒᵖ ⥤ SSet.{u}) :=
  inducedFunctor ReducedSimplicialBar.rows

/-- The first row with its realization topology and the maps of realized rows. -/
def firstRow : ReducedBars.{u} ⥤ TopCat.{u} :=
  rows ⋙ (evaluation _ _).obj (op ⦋1⦌) ⋙ SSet.toTop ⋙ kifyFunctor

/-- The loop space at the distinguished vertex of the bar, with the actual completion maps. -/
def completion : ReducedBars.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (groupCompletion (realizedRows X))
  map {X Y} f := TopCat.ofHom
    (completionMap (realizedRowsMap (X := X) (Y := Y) f.hom)).map
  map_id X := by
    have h : realizedRowsMap (X := X) (Y := X) (𝟙 X.rows) = 𝟙 (realizedRows X).space :=
      ((Functor.whiskeringRight _ _ _).obj (SSet.toTop ⋙ kifyFunctor)).map_id X.rows
    ext p t
    change realizeMap (realizedRowsMap (X := X) (Y := X) (𝟙 X.rows)) (p t) = p t
    rw [h, realizeMap_identity]
    rfl
  map_comp {X Y Z} f g := by
    have h : realizedRowsMap (X := X) (Y := Z) (f.hom ≫ g.hom) =
        realizedRowsMap (X := X) (Y := Y) f.hom ≫
          realizedRowsMap (X := Y) (Y := Z) g.hom :=
      ((Functor.whiskeringRight _ _ _).obj (SSet.toTop ⋙ kifyFunctor)).map_comp f.hom g.hom
    ext p t
    change realizeMap (realizedRowsMap (X := X) (Y := Z) (f.hom ≫ g.hom)) (p t) =
      realizeMap (realizedRowsMap (X := Y) (Y := Z) g.hom)
        (realizeMap (realizedRowsMap (X := X) (Y := Y) f.hom) (p t))
    rw [h, realizeMap_composition]
    rfl

/-- A rowwise colimit of reduced bars with monic legs induces colimits on the
integral homology of the realized first rows and the based loop spaces. -/
def filteredBarHomology : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ ReducedBars.{u}} (c : Cocone F),
    IsColimit (rows.mapCocone c) →
    (∀ j n, Mono ((rows.map (c.ι.app j)).app n)) →
    ∀ k : ℕ,
      Nonempty (IsColimit ((firstRow ⋙ TopologyModelSpec.integralHomology (k : ℤ)).mapCocone c)) ∧
      Nonempty (IsColimit ((completion ⋙ TopologyModelSpec.integralHomology (k : ℤ)).mapCocone c))

end

end KTheoryFoundations.FilteredBarHomologySpec

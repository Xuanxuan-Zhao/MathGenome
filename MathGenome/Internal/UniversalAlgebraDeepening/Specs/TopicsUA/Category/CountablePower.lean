import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.Data.Set.Finite.Basic

open CategoryTheory CategoryTheory.Limits
open scoped Cardinal

universe u i v w

namespace TopicsUA.Specs

/-- Countable power acts on a map by postcomposition. -/
def countablePowerValue : Type u ⥤ Type u where
  obj X := ℕ → X
  map f := ↾fun g n => f (g n)

def countablePowerType := Type u ⥤ Type u

local instance : Fact (Cardinal.aleph.{w} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

/-- Countable power preserves colimits over every small `ℵ₁`-filtered shape. -/
def countablePowerPreservesAlephOneFilteredColimits : Prop :=
  ∀ (I : Type i) [Category.{v} I] [Small.{u} I]
    [IsCardinalFiltered I (Cardinal.aleph.{w} 1)],
    PreservesColimitsOfShape I countablePowerValue.{u}

/-- The diagram of finite initial segments of the natural numbers with inclusions. -/
def finiteInitialSegmentsValue : ℕ ⥤ Type where
  obj n := Fin n
  map f := ↾Fin.castLE (leOfHom f)

def finiteInitialSegmentsType := ℕ ⥤ Type

/-- The inclusions of the finite initial segments into the natural numbers. -/
def finiteInitialSegmentsCoconeValue : Cocone finiteInitialSegmentsValue where
  pt := ℕ
  ι.app _ := ↾Fin.val

def finiteInitialSegmentsCoconeType := Cocone finiteInitialSegmentsValue

def finiteInitialSegmentsCoconeIsColimit : Prop :=
  Nonempty (IsColimit finiteInitialSegmentsCoconeValue)

noncomputable def finiteInitialSegmentsComparisonValue :
    colimit (finiteInitialSegmentsValue ⋙ countablePowerValue) ⟶ (ℕ → ℕ) :=
  colimit.desc _ (countablePowerValue.mapCocone finiteInitialSegmentsCoconeValue)

def finiteInitialSegmentsComparisonType : Type :=
  colimit (finiteInitialSegmentsValue ⋙ countablePowerValue) ⟶ (ℕ → ℕ)

/-- The image of the colimit comparison consists exactly of the finite-range sequences. -/
def range_finiteInitialSegmentsComparison : Prop :=
  Set.range (finiteInitialSegmentsComparisonValue : _ → (ℕ → ℕ)) =
    {f | (Set.range f).Finite}

def id_not_mem_range_finiteInitialSegmentsComparison : Prop :=
  (id : ℕ → ℕ) ∉ Set.range (finiteInitialSegmentsComparisonValue : _ → (ℕ → ℕ))

def countablePowerDoesNotPreserveFiniteInitialSegments : Prop :=
  ¬ PreservesColimit finiteInitialSegmentsValue countablePowerValue

def countablePowerDoesNotPreserveFilteredColimits : Prop :=
  ¬ PreservesFilteredColimits countablePowerValue.{0}

end TopicsUA.Specs

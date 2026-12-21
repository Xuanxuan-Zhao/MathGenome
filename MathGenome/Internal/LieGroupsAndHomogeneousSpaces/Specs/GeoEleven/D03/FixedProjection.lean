import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Specs.GeoEleven.D03.FixedProjection

open _root_.AN06.Groups MeasureTheory
open Specs.AN06.Groups.Haar (compactHaar_expected)

universe u v

variable {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The common fixed vectors of the action form a closed complex subspace. -/
def fixedSubmodule (U : UnitaryRepresentation J E) : ClosedSubmodule ℂ E where
  carrier := {v | ∀ j, U j v = v}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j
    rw [map_add, hv j, hw j]
  smul_mem' := by
    intro c v hv j
    rw [map_smul, hv j]
  isClosed' := by
    rw [show {v : E | ∀ j, U j v = v} = ⋂ j : J, {v : E | U j v = v} by
      ext v
      simp]
    exact isClosed_iInter fun j => isClosed_eq (U j).continuous continuous_id

def fixedSubmoduleType := type_of% (@fixedSubmodule)

def mem_fixedSubmodule : Prop :=
  ∀ {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : UnitaryRepresentation J E) (v : E), v ∈ fixedSubmodule U ↔ ∀ j, U j v = v

variable [CompleteSpace E]

/-- The orthogonal projection on the fixed subspace, as an endomorphism. -/
noncomputable def fixedProjection (U : UnitaryRepresentation J E) : E →L[ℂ] E :=
  (fixedSubmodule U).toSubmodule.starProjection

def fixedProjectionType := type_of% (@fixedProjection)

def integrable_orbit : Prop :=
  ∀ {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [IsTopologicalGroup J] [T2Space J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    (U : UnitaryRepresentation J E) (v : E),
    Integrable (fun j => U j v) (compactHaar_expected J)

def fixedProjection_apply : Prop :=
  ∀ {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [IsTopologicalGroup J] [T2Space J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    (U : UnitaryRepresentation J E) (v : E),
    fixedProjection U v = ∫ j, U j v ∂compactHaar_expected J

def norm_haarAverage_le : Prop :=
  ∀ {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [IsTopologicalGroup J] [T2Space J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    (U : UnitaryRepresentation J E) (v : E),
    ‖∫ j, U j v ∂compactHaar_expected J‖ ≤ ‖v‖

def haarAverage_mem_fixedSubmodule : Prop :=
  ∀ {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [IsTopologicalGroup J] [T2Space J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    (U : UnitaryRepresentation J E) (v : E),
    (∫ j, U j v ∂compactHaar_expected J) ∈ fixedSubmodule U

def haarAverage_eq_of_mem_fixedSubmodule : Prop :=
  ∀ {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [IsTopologicalGroup J] [T2Space J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    (U : UnitaryRepresentation J E) (v : E), v ∈ fixedSubmodule U →
    (∫ j, U j v ∂compactHaar_expected J) = v

def haarAverage_inner : Prop :=
  ∀ {J : Type u} {E : Type v} [Group J] [TopologicalSpace J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [IsTopologicalGroup J] [T2Space J] [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
    (U : UnitaryRepresentation J E) (v w : E),
    inner ℂ (∫ j, U j v ∂compactHaar_expected J) w =
      inner ℂ v (∫ j, U j w ∂compactHaar_expected J)

end Specs.GeoEleven.D03.FixedProjection

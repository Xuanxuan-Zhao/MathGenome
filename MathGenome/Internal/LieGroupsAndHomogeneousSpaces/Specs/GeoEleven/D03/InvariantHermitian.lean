import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Specs.GeoEleven.D03.InvariantHermitian

open MeasureTheory _root_.AN06.Groups
open Specs.GeoEleven.D03.ComplexActions (ContinuousRepresentation unitaryToContinuous paperInner)
open Specs.AN06.Groups.Haar (compactHaar_expected)

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

section Continuous

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]

/-- The Haar average in the paper's convention, linear in the first argument. -/
noncomputable def average (π : ContinuousRepresentation G V) (b : InnerProductSpace.Core ℂ V)
    (v w : V) : ℂ :=
  ∫ g, b.inner (π g w) (π g v) ∂compactHaar_expected G

set_option linter.checkUnivs false in
def averageType := type_of% (@average)

end Continuous

/-- Averaging produces a positive definite invariant form whose norm induces the given topology. -/
def averagedForm : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [tV : TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (π : ContinuousRepresentation G V) (b : InnerProductSpace.Core ℂ V),
    ∃ c : InnerProductSpace.Core ℂ V,
      (∀ v w, c.inner w v = average π b v w) ∧
      (∀ g v w, c.inner (π g w) (π g v) = c.inner w v) ∧
      (letI : InnerProductSpace.Core ℂ V := c
       let nV : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
       tV = nV.toMetricSpace.toUniformSpace.toTopologicalSpace)

/-- Orthonormal coordinates for the averaged form continuously intertwine the given action
with a strongly continuous unitary action in exactly the original dimension. -/
def unitarizedCoordinates : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (π : ContinuousRepresentation G V) (b : InnerProductSpace.Core ℂ V),
    ∃ (e : V ≃L[ℂ] RepresentationSpace (Module.finrank ℂ V))
      (σ : UnitaryRepresentation G (RepresentationSpace (Module.finrank ℂ V))),
      (∀ v w, paperInner (e v) (e w) = average π b v w) ∧
      ∀ g v, e (π g v) = σ g (e v)

/-- An already unitary action retains its original inner product under averaging. -/
def average_unitary : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : UnitaryRepresentation G V) (v w : V),
    average (unitaryToContinuous π) (InnerProductSpace.toCore : InnerProductSpace.Core ℂ V) v w =
      paperInner v w

end Specs.GeoEleven.D03.InvariantHermitian

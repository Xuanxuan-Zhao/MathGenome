import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InducedModel
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ComplexActions
import Mathlib.MeasureTheory.Measure.Haar.Unique

open AN06.Groups AN06.Groups.Haar MeasureTheory

namespace GeoEleven.D03

universe u v

variable {L : Type u} [Group L] [TopologicalSpace L]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The subspace of Bochner L² satisfying right covariance for each subgroup element. -/
noncomputable abbrev inducedSubspace [IsTopologicalGroup L] [T2Space L] [CompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (J : Subgroup L) (τ : UnitaryRepresentation J E) :
    Submodule ℂ (Lp E 2 (compactHaar L)) :=
  Specs.GeoEleven.D03.InducedModel.inducedSubspace J τ

/-- Continuous functions with pointwise right covariance. -/
abbrev continuousInducedSubspace (J : Subgroup L) (τ : UnitaryRepresentation J E) :
    Submodule ℂ C(L, E) :=
  Specs.GeoEleven.D03.InducedModel.continuousInducedSubspace J τ

/-- Regard a representation of H as one of its preimage in K for H ≤ K. -/
def transportToSubgroupOf {H K : Subgroup L} (hHK : H ≤ K)
    (τ : UnitaryRepresentation H E) : UnitaryRepresentation (H.subgroupOf K) E :=
  restrictUnitary τ (Subgroup.subgroupOfContinuousMulEquivOfLe hHK : H.subgroupOf K →ₜ* H)

theorem isClosedSubgroupOf {H K : Subgroup L} (hH : IsClosed (H : Set L)) :
    IsClosed (H.subgroupOf K : Set K) :=
  hH.preimage continuous_subtype_val

theorem measurePreservingSubgroupOf [IsTopologicalGroup L] [T2Space L]
    {H K : Subgroup L} [CompactSpace H] [CompactSpace (H.subgroupOf K)]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (H.subgroupOf K)]
    [BorelSpace (H.subgroupOf K)] (hHK : H ≤ K) :
    MeasurePreserving (Subgroup.subgroupOfContinuousMulEquivOfLe hHK)
      (compactHaar (H.subgroupOf K)) (compactHaar H) := by
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hHK
  exact MonoidHom.measurePreserving (f := e.toMonoidHom) e.continuous e.surjective (by simp)

end GeoEleven.D03

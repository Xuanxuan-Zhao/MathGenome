import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.TwistedRightAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FixedProjection

namespace Specs.GeoEleven.D03.InductionAverage

open _root_.AN06.Groups (UnitaryRepresentation)
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory InducedModel BochnerTranslations

universe u v

variable {L : Type u} {E : Type v} [Group L] [TopologicalSpace L]
  [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {J : Subgroup L} (τ : UnitaryRepresentation J E)

/-- Pointwise covariance is equivalent to membership of the continuous function's
class in the induced subspace. -/
def continuousToL2_mem_inducedSubspace (f : C(L, E)) : Prop :=
  continuousToL2 L E f ∈ inducedSubspace J τ ↔ f ∈ continuousInducedSubspace J τ

/-- The orthogonal projection has a continuous representative given everywhere
by the twisted Haar average. -/
def inducedProjection_continuousToL2 [CompleteSpace E] (hJ : IsClosed (J : Set L))
    (f : C(L, E)) : Prop :=
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  ∃ h : CompleteSpace (inducedSubspace J τ),
    letI := h
    ∃ b : C(L, E),
      (∀ x, b x = ∫ j : J, τ j (f (x * (j : L))) ∂compactHaar J) ∧
      continuousToL2 L E b = (inducedSubspace J τ).starProjection (continuousToL2 L E f)

/-- The natural linear map from continuous covariant functions to the induced
Hilbert space is continuous, injective, and has dense range. -/
def continuousInducedToL2_properties [CompleteSpace E] (_hJ : IsClosed (J : Set L)) : Prop :=
  ∃ ι : continuousInducedSubspace J τ →L[ℂ] inducedSubspace J τ,
    (∀ f, (ι f : HaarL2 L E) = continuousToL2 L E f) ∧
    Function.Injective ι ∧ DenseRange ι

def continuousToL2_mem_inducedSubspaceType : Prop :=
  ∀ {L : Type u} {E : Type v} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Subgroup L} (τ : UnitaryRepresentation J E) (f : C(L, E)),
    continuousToL2_mem_inducedSubspace τ f

def inducedProjection_continuousToL2Type : Prop :=
  ∀ {L : Type u} {E : Type v} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Subgroup L} (τ : UnitaryRepresentation J E) [CompleteSpace E]
    (hJ : IsClosed (J : Set L)) (f : C(L, E)), inducedProjection_continuousToL2 τ hJ f

def continuousInducedToL2_propertiesType : Prop :=
  ∀ {L : Type u} {E : Type v} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [CompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Subgroup L} (τ : UnitaryRepresentation J E) [CompleteSpace E],
    ∀ hJ : IsClosed (J : Set L), continuousInducedToL2_properties τ hJ

end Specs.GeoEleven.D03.InductionAverage

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionAverage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.RegularIsotypes

namespace Specs.GeoEleven.D03.ContinuousFiniteTypes

open _root_.AN06.Groups (UnitaryRepresentation)
open BochnerTranslations ComplexActions InducedModel RegularIsotypes

noncomputable section

variable {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

local instance (S : Submodule ℂ V) : CompleteSpace S := FiniteDimensional.complete ℂ S

/-- The intertwiner condition in the equivariant Haar L² model, using the
ambient left regular representation. -/
def IntertwinesLeft {H : Subgroup G} {σ : UnitaryRepresentation H W}
    (π : UnitaryRepresentation G V) (left : UnitaryRepresentation G (HaarL2 G W))
    (T : V →ₗ[ℂ] inducedSubspace H σ) : Prop :=
  ∀ a v, (T (π a v) : HaarL2 G W) = left a (T v)

/-- The ambient image is contained in the sum of the regular isotypes of
finitely many irreducible summands of the source. Each such isotype lies in
the image of continuous functions in Haar L². -/
def finiteIsotypicRangeType : Prop :=
  ∀ {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {H : Subgroup G} (_hH : IsClosed (H : Set G)) (σ : UnitaryRepresentation H W)
    (π : UnitaryRepresentation G V) (left : UnitaryRepresentation G (HaarL2 G W)),
    IsLeftRegular left → ∀ T : V →ₗ[ℂ] inducedSubspace H σ, IntertwinesLeft π left T →
    ∃ (D : Finset (Submodule ℂ V)) (hD : ∀ S : D, π.IsInvariant S.val)
      (hI : ∀ S : D, (subrepresentation π S.val (hD S)).IsIrreducible),
      letI : CompleteSpace W := FiniteDimensional.complete ℂ W
      (⨆ S : D, S.val) = ⊤ ∧
      ((inducedSubspace H σ).subtype.comp T).range ≤
        (⨆ S : D, isotypicSubspace left (subrepresentation π S.val (hD S)) (hI S)) ∧
      (⨆ S : D, isotypicSubspace left (subrepresentation π S.val (hD S)) (hI S)) ≤
        (continuousToL2 G W).toLinearMap.range

/-- Each intertwiner into compact induction has a unique linear lift to
continuous functions. Both transformation laws hold at every point. -/
def existsUnique_continuousLiftType : Prop :=
  ∀ {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {H : Subgroup G} (_hH : IsClosed (H : Set G)) (σ : UnitaryRepresentation H W)
    (π : UnitaryRepresentation G V) (left : UnitaryRepresentation G (HaarL2 G W)),
    IsLeftRegular left → ∀ T : V →ₗ[ℂ] inducedSubspace H σ, IntertwinesLeft π left T →
    ∃! F : V →ₗ[ℂ] C(G, W),
      (∀ v, continuousToL2 G W (F v) = (T v : HaarL2 G W)) ∧
      (∀ a v g, F (π a v) g = F v (a⁻¹ * g)) ∧
      (∀ (h : H) v g, F v (g * (h : G)) = σ h⁻¹ (F v g))

end
end Specs.GeoEleven.D03.ContinuousFiniteTypes

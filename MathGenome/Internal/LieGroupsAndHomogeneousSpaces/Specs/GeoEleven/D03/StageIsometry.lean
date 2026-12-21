import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.StageInclusions

namespace Specs.GeoEleven.D03.StageIsometry

open _root_.AN06.Groups (UnitaryRepresentation)
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory InducedModel BochnerTranslations

noncomputable section

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {H K : Subgroup G}

/-- Restrict a continuous function to the right (K)-coset parametrized by (g). -/
def stageSlice (f : C(G, V)) (g : G) : C(K, V) :=
  ⟨fun u => f (g * (u : G)), f.continuous.comp (continuous_const.mul continuous_subtype_val)⟩

/-- The left action on an induced space is left translation on the representing classes. -/
def ActsByLeftTranslation {J : Subgroup G} (τ : UnitaryRepresentation J V)
    (ρ : UnitaryRepresentation G (inducedSubspace J τ)) : Prop :=
  ∀ a (v : inducedSubspace J τ),
    ((ρ a v : HaarL2 G V) : G → V) =ᵐ[compactHaar G] fun g => (v : HaarL2 G V) (a⁻¹ * g)

/-- Induction in stages on the dense continuous model and its unique isometric extension.
The continuous representative on the target side is pointwise (K)-covariant. -/
def stageIsometry (hHK : H ≤ K) (_hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V) : Prop :=
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  letI : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let W := inducedSubspace (H.subgroupOf K) τ
  ∃ (ρ : UnitaryRepresentation K W)
      (direct : UnitaryRepresentation G (inducedSubspace H σ))
      (staged : UnitaryRepresentation G (inducedSubspace K ρ)),
    ActsByLeftTranslation τ ρ ∧ ActsByLeftTranslation σ direct ∧
    ActsByLeftTranslation ρ staged ∧
    ∃! T : inducedSubspace H σ →ₗᵢ[ℂ] inducedSubspace K ρ,
      (∀ f : continuousInducedSubspace H σ,
        ∃ (v : inducedSubspace H σ) (F : continuousInducedSubspace K ρ),
          (v : HaarL2 G V) = continuousToL2 G V (f : C(G, V)) ∧
          (∀ g, ((F : C(G, W)) g : HaarL2 K V) =
            continuousToL2 K V (stageSlice (f : C(G, V)) g)) ∧
          (T v : HaarL2 G W) = continuousToL2 G W (F : C(G, W))) ∧
      (∀ a v, T (direct a v) = staged a (T v))

set_option linter.checkUnivs false in
def stageIsometryType : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V), stageIsometry hHK hH hK σ

end

end Specs.GeoEleven.D03.StageIsometry

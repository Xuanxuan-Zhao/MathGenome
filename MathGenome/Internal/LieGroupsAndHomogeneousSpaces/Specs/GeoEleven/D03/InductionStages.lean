import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.StageIsometry

namespace Specs.GeoEleven.D03.InductionStages

open _root_.AN06.Groups (UnitaryRepresentation)
open MeasureTheory InducedModel BochnerTranslations StageIsometry

/-- Induction in stages for normalized Haar (L^2). The slice formula is
stated for continuous covariant functions, with their classes in the direct
and staged induced spaces. -/
noncomputable def inductionInStagesType : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H K : Subgroup G} (hHK : H ≤ K) (_hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V),
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    letI : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
    let τ := transportToSubgroupOf hHK σ
    let W := inducedSubspace (H.subgroupOf K) τ
    ∃ (ρ : UnitaryRepresentation K W)
        (direct : UnitaryRepresentation G (inducedSubspace H σ))
        (staged : UnitaryRepresentation G (inducedSubspace K ρ)),
      ActsByLeftTranslation τ ρ ∧ ActsByLeftTranslation σ direct ∧
      ActsByLeftTranslation ρ staged ∧
      ∃! T : inducedSubspace H σ ≃ₗᵢ[ℂ] inducedSubspace K ρ,
        (∀ f : continuousInducedSubspace H σ,
          ∃ (v : inducedSubspace H σ) (F : continuousInducedSubspace K ρ),
            (v : HaarL2 G V) = continuousToL2 G V (f : C(G, V)) ∧
            (∀ g, ((F : C(G, W)) g : HaarL2 K V) =
              continuousToL2 K V (stageSlice (f : C(G, V)) g)) ∧
            (T v : HaarL2 G W) = continuousToL2 G W (F : C(G, W))) ∧
        (∀ g v, T (direct g v) = staged g (T v))

end Specs.GeoEleven.D03.InductionStages

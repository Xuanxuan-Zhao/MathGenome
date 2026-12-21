import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.StageInclusions

namespace Specs.GeoEleven.D03.StageTestFunctions

open _root_.AN06.Groups (UnitaryRepresentation)
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory BochnerTranslations InducedModel StageInclusions

noncomputable section

variable {G K V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : Subgroup K}
  {τ : UnitaryRepresentation J V}

/-- The continuous family of square-integrable slices of a finite test sum. -/
def stageTestFamily (ι : continuousInducedSubspace J τ →L[ℂ] inducedSubspace J τ)
    (t : Σ n : ℕ, (Fin n → C(G, ℂ)) × (Fin n → continuousInducedSubspace J τ)) :
    C(G, inducedSubspace J τ) :=
  (⟨ι, ι.continuous⟩ : C(continuousInducedSubspace J τ, inducedSubspace J τ)).comp
    (stageTest τ t.2.1 t.2.2)

set_option linter.checkUnivs false in
def stageTestFamilyType := type_of% (@stageTestFamily)

/-- The finite slice classes are dense in the ambient Bochner space. Their
outer projections are dense in the induced space and have the stated
pointwise Haar average as continuous representative. The projection claim
works for any strongly continuous unitary outer coefficient action, in
particular for the inner induced left action. -/
def stageTestDensityType : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H K : Subgroup G} (hHK : H ≤ K) (_hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V),
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    letI : SecondCountableTopology K :=
      TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
    let τ := transportToSubgroupOf hHK σ
    let W := inducedSubspace (H.subgroupOf K) τ
    ∃ (ι : continuousInducedSubspace (H.subgroupOf K) τ →L[ℂ] W),
      (∀ a, (ι a : HaarL2 K V) = continuousToL2 K V a) ∧
      DenseRange (fun t => continuousToL2 G W (stageTestFamily ι t)) ∧
      ∃ hc : CompleteSpace W,
        letI := hc
        ∀ ρ : UnitaryRepresentation K W,
          ∃ hd : CompleteSpace (inducedSubspace K ρ),
            letI := hd
            let P := (inducedSubspace K ρ).orthogonalProjectionOnto
            DenseRange (fun t => P (continuousToL2 G W (stageTestFamily ι t))) ∧
            ∀ t, ∃ b : C(G, W),
              (∀ g, b g = ∫ k : K, ρ k (stageTestFamily ι t (g * (k : G))) ∂compactHaar K) ∧
              continuousToL2 G W b = (P (continuousToL2 G W (stageTestFamily ι t)) : HaarL2 G W)

end

end Specs.GeoEleven.D03.StageTestFunctions

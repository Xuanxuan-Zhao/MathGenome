import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionStages
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.StagePreimages
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.StageTestFunctions

namespace GeoEleven.D03

open AN06.Groups (UnitaryRepresentation)
open MeasureTheory BochnerTranslations

set_option maxHeartbeats 1100000 in
private theorem stageLinearIsometry_surjective
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    letI : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
    Function.Surjective (stageLinearIsometry hHK σ hH) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let W := inducedSubspace (H.subgroupOf K) τ
  let ρ := inducedLeft τ
  let M := inducedSubspace K ρ
  let T := stageLinearIsometry hHK σ hH
  have hTests := @stageTestDensity G V _ _ _ _ _ _ _ _ _ _ _ H K hHK hH hK σ
  obtain ⟨ι, hι, hDense, _⟩ := hTests
  have hιeq : ι = continuousInducedToL2 τ := by
    apply ContinuousLinearMap.ext
    intro a
    exact Subtype.ext ((hι a).trans (continuousInducedToL2_coe τ a).symm)
  rw [hιeq] at hDense
  let P := M.orthogonalProjectionOnto
  have hP : Function.Surjective P := fun w =>
    ⟨w, M.orthogonalProjectionOnto_mem_subspace_eq_self w⟩
  have hProjected := hP.denseRange.comp hDense P.continuous
  have hRange : IsClosed (Set.range T) := T.isometry.isUniformInducing.isComplete_range.isClosed
  have hSubset : Set.range
      (fun t => P (continuousToL2 G W (stageTestFamily (continuousInducedToL2 τ) t))) ⊆ Set.range T := by
    intro w hw
    obtain ⟨⟨n, b, a⟩, hw⟩ := hw
    have hPreimage := @stageTest_preimage G V _ _ _ _ _ _ _ _ _ _ _ H K hHK hH hK σ n b a
    obtain ⟨f, _, _, _, hf⟩ := hPreimage
    refine ⟨continuousInducedToL2 σ f, ?_⟩
    apply Eq.trans _ hw
    exact Subtype.ext hf
  change Function.Surjective T
  intro w
  have hw : w ∈ closure (Set.range T) := (hProjected.mono hSubset) w
  rw [hRange.closure_eq] at hw
  exact hw

set_option maxHeartbeats 420000 in
/-- The canonical unitary equivalence between direct and staged Hilbert induction. -/
theorem inductionInStages : Specs.GeoEleven.D03.InductionStages.inductionInStagesType := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ H K hHK hH hK σ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let τ := transportToSubgroupOf hHK σ
  let W := inducedSubspace (H.subgroupOf K) τ
  let ρ := inducedLeft τ
  let T := stageLinearIsometry hHK σ hH
  let U := LinearIsometryEquiv.ofSurjective T (stageLinearIsometry_surjective hHK hH hK σ)
  refine ⟨ρ, inducedLeft σ, inducedLeft ρ, inducedLeft_ae τ, inducedLeft_ae σ,
    inducedLeft_ae ρ, U, ⟨?_, stageLinearIsometry_equivariant hHK σ hH⟩, ?_⟩
  · intro f
    exact ⟨continuousInducedToL2 σ f, stageContinuous hHK σ f, rfl,
      stageContinuous_apply hHK σ f,
      congrArg Subtype.val (stageLinearIsometry_apply hHK σ hH f)⟩
  · intro S hS
    have hFormula := hS.1
    have hagree : (S : _ → _) ∘ continuousInducedToL2 σ =
        (U : _ → _) ∘ continuousInducedToL2 σ := by
      funext f
      have hRep := hFormula f
      rcases hRep with ⟨v, F, hv, hF, hSf⟩
      have hv' : v = continuousInducedToL2 σ f := Subtype.ext hv
      have hF' : F = stageContinuous hHK σ f := by
        apply Subtype.ext
        apply ContinuousMap.ext
        intro g
        exact Subtype.ext (hF g)
      rw [hv', hF'] at hSf
      change S (continuousInducedToL2 σ f) = T (continuousInducedToL2 σ f)
      apply Subtype.ext
      exact hSf.trans (congrArg Subtype.val (stageLinearIsometry_apply hHK σ hH f)).symm
    have heq := (continuousInducedToL2_denseRange σ hH).equalizer
      S.continuous U.continuous hagree
    exact LinearIsometryEquiv.ext (congrFun heq)

end GeoEleven.D03

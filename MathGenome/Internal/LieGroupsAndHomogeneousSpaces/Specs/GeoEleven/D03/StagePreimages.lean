import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.StageIsometry

namespace Specs.GeoEleven.D03.StagePreimages

open _root_.AN06.Groups (UnitaryRepresentation)
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory BochnerTranslations
open Specs.GeoEleven.D03.StageInclusions (stageTest)
open _root_.GeoEleven.D03 (inducedSubspace continuousInducedSubspace transportToSubgroupOf inducedLeft
  continuousInducedToL2 stageContinuous stageLinearIsometry)
open scoped InnerProductSpace

noncomputable section

set_option linter.checkUnivs false in
set_option maxHeartbeats 500000 in
/-- The projected continuous test family has a continuous covariant preimage
under the canonical map for induction in stages. -/
def stageTest_preimageType : Prop :=
  ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {H K : Subgroup G} (hHK : H ≤ K) (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
    (σ : UnitaryRepresentation H V) {n : ℕ}
    (b : Fin n → C(G, ℂ)) (a : Fin n → continuousInducedSubspace (H.subgroupOf K)
      (transportToSubgroupOf hHK σ)),
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    letI : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
    let τ := transportToSubgroupOf hHK σ
    let W : Type _ := inducedSubspace (H.subgroupOf K) τ
    let ρ := inducedLeft τ
    let A := StageInclusions.stageTest τ b a
    let B : C(G, W) := (toContinuousMap (continuousInducedToL2 τ)).comp A
    ∃ f : continuousInducedSubspace H σ,
      (∀ x : G, (f : C(G, V)) x =
        ∫ r : K, (A (x * (r : G)) : C(K, V)) r⁻¹ ∂compactHaar K) ∧
      (∀ (g : G) (u : K), (f : C(G, V)) (g * (u : G)) =
        ∫ k : K, (A (g * (k : G)) : C(K, V)) (k⁻¹ * u) ∂compactHaar K) ∧
      (∀ g : G, (stageContinuous hHK σ f : C(G, W)) g =
        ∫ k : K, ρ k (B (g * (k : G))) ∂compactHaar K) ∧
      (stageLinearIsometry hHK σ hH (continuousInducedToL2 σ f) : HaarL2 G W) =
        (inducedSubspace K ρ).starProjection (continuousToL2 G W B)

end

end Specs.GeoEleven.D03.StagePreimages

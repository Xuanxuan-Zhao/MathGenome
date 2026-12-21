import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ActionLeaves
import Mathlib.Topology.Covering.Basic

open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
  SmoothManifolds.DistributionData SmoothManifolds.BundleOperationsData
open GeoEleven.ActionLeaves GeoEleven.FrobeniusLeaves

namespace Specs.GeoEleven.ActionCover

universe u v w z

section

variable {E : Type u} {F : Type v} {G : Type w} {M : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M]
  [ConnectedSpace G]

local instance : ChartedSpace (E × F) (G × M) := prodChartedSpace E G F M

local notation "IM" => 𝓘(ℝ, F)
local notation "IP" => 𝓘(ℝ, E × F)

/-- The projection of any intrinsic leaf of the paired distribution is a
surjective covering when the infinitesimal action is complete. -/
def projectionCoveringBody : Prop :=
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  ∀ (ρ : FieldMap (E := E) (F := F) (G := G) (M := M)), IsInfinitesimalAction ρ →
    (∀ X, Specs.GeoEleven.Fields.CompleteFieldValue IM (ρ X)) →
    ∀ {n k : ℕ} {a : (E × F) ≃L[ℝ] Euclidean n}
      {S : SmoothManifold n .euclidean (G × M)}, _root_.GeoEleven.GenomeAtlas.Matches a S →
    ∀ {C : CotangentBundle S} (D : SmoothDistribution C k)
      (K : ∀ p : G × M, TangentSpace IP p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p),
      (∀ p, _root_.GeoEleven.GenomeTangent.Evaluates p (K p)) →
      (∀ p, (D.fiber p).comap (K p).toLinearMap = plane ρ p) →
    ∀ (A : Set (ModelChart n .euclidean (G × M))), IsCountableAdaptedAtlas D A →
    ∀ {p : G × M}, p ∈ leafSet A k p →
    ∀ (_L : Leaf (fun x => (D.fiber x).comap (K x).toLinearMap) A k p),
      letI := leafTopology A k p
      let π : leafSet A k p → G := fun x => x.val.1
      IsCoveringMap π ∧ Function.Surjective π

end

def projectionCoveringType : Prop :=
  ∀ {E : Type u} {F : Type v} {G : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M]
    [ConnectedSpace G],
    projectionCoveringBody (E := E) (F := F) (G := G) (M := M)

end Specs.GeoEleven.ActionCover

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.FrobeniusLeaves

open Set
open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData
open SmoothManifolds.FrobeniusData
open _root_.GeoEleven.FrobeniusLeaves

namespace Specs.GeoEleven.TangentFactorization

universe u v w z

/-- A smooth map tangent to the distribution takes a neighborhood of each
point into the plaque through its value in any adapted chart there. -/
def locallyInPlaqueType : Prop :=
  ∀ {E : Type u} {M : Type v} {F : Type w} {N : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {n k : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M}
    (_ : _root_.GeoEleven.GenomeAtlas.Matches a S)
    {C : CotangentBundle S} (D : SmoothDistribution C k)
    (K : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S x)
    (_ : ∀ x, _root_.GeoEleven.GenomeTangent.Evaluates x (K x))
    (f : N → M), ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f →
    (∀ x, LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap ≤
      (D.fiber (f x)).comap (K (f x)).toLinearMap) →
    ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
      IsAdaptedChart D e he →
      ∀ x : N, f x ∈ e.source →
        ∃ U : Set N, IsOpen U ∧ x ∈ U ∧
          MapsTo f U (coordinateSlice e k (transverseCoordinates k (e (f x)).val))

/-- A smooth tangent map from a connected manifold factors uniquely and
smoothly through the intrinsic leaf containing its value at a given point. -/
def tangentFactorizationType : Prop :=
  ∀ {E : Type u} {M : Type v} {F : Type w} {N : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [ConnectedSpace N]
    {n k : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M}
    (_ : _root_.GeoEleven.GenomeAtlas.Matches a S)
    {C : CotangentBundle S} (D : SmoothDistribution C k)
    (K : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S x)
    (_ : ∀ x, _root_.GeoEleven.GenomeTangent.Evaluates x (K x))
    (A : Set (ModelChart n .euclidean M)), IsCountableAdaptedAtlas D A →
    ∀ {p : M} (L : Leaf (fun x => (D.fiber x).comap (K x).toLinearMap) A k p)
      (f : N → M), ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f →
      (∀ x, LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x).toLinearMap ≤
        (D.fiber (f x)).comap (K (f x)).toLinearMap) →
      ∀ x₀ : N, f x₀ ∈ leafSet A k p →
        letI := leafTopology A k p
        letI := L.charts
        ∃! g : N → leafSet A k p, (∀ x, (g x).val = f x) ∧
          ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Euclidean k) ∞ g

end Specs.GeoEleven.TangentFactorization

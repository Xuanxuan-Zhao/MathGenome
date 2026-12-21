import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.DistributionBridge
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FrobeniusTheorem

open Set
open scoped Manifold ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData SmoothManifolds.ExteriorData

namespace GeoEleven.FrobeniusLeaves

universe u v

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {n k : ℕ}

/-- A smooth integral immersion has injective differential with image equal
to the given plane at every point. -/
def IntegralImmersion {N : Type*} [TopologicalSpace N] [ChartedSpace (Euclidean k) N]
    (P : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) (f : N → M) : Prop :=
  ContMDiff 𝓘(ℝ, Euclidean k) 𝓘(ℝ, E) ∞ f ∧
    ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Euclidean k) 𝓘(ℝ, E) f x) ∧
      LinearMap.range (mfderiv 𝓘(ℝ, Euclidean k) 𝓘(ℝ, E) f x).toLinearMap = P (f x)

/-- The leaf carrier uses the intrinsic plaque topology. The Mathlib
maximal atlas matches the Geo06 maximal atlas on that topology. -/
structure Leaf (P : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (A : Set (ModelChart n .euclidean M)) (k : ℕ) (p : M) where
  genome : @SmoothManifold k .euclidean (leafSet A k p) (leafTopology A k p)
  charts : @ChartedSpace (Euclidean k) _ _ (leafTopology A k p)
  smooth : letI := leafTopology A k p; letI := charts
    IsManifold 𝓘(ℝ, Euclidean k) ∞ (leafSet A k p)
  atlasMatches : letI := leafTopology A k p; letI := charts
    GenomeAtlas.Matches (ContinuousLinearEquiv.refl ℝ (Euclidean k)) genome
  connected : @ConnectedSpace _ (leafTopology A k p)
  basis : @TopologicalSpace.IsTopologicalBasis _ (leafTopology A k p) (plaqueBasis A k p)
  plaqueCharts : HasPlaqueCharts A p genome
  inclusion : letI := leafTopology A k p; letI := charts
    IntegralImmersion (k := k) P (Subtype.val : leafSet A k p → M)
  factor : letI := leafTopology A k p; letI := charts
    ∀ {N : Type v} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ConnectedSpace N] [ChartedSpace (Euclidean k) N] [IsManifold 𝓘(ℝ, Euclidean k) ∞ N]
      (f : N → M), IntegralImmersion (k := k) P f → ∀ x₀, f x₀ ∈ leafSet A k p →
      ∃! g : N → leafSet A k p, (∀ x, (g x).val = f x) ∧
        ContMDiff 𝓘(ℝ, Euclidean k) 𝓘(ℝ, Euclidean k) ∞ g

end GeoEleven.FrobeniusLeaves

namespace Specs.GeoEleven.FrobeniusLeaves

open _root_.GeoEleven.FrobeniusLeaves

universe u v

/-- The partition and Mathlib leaf structures for the specified involutive
distribution, with the planes identified by the tangent comparisons. -/
def existsLeavesType : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n k : ℕ} {a : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    _root_.GeoEleven.GenomeAtlas.Matches a S →
    ∀ {C : CotangentBundle S} (_B : ∀ j, FormBundle C j) (D : SmoothDistribution C k),
      IsInvolutive D →
      ∀ (L : ∀ x : M, TangentSpace 𝓘(ℝ, E) x ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S x),
        (∀ x, _root_.GeoEleven.GenomeTangent.Evaluates x (L x)) →
        ∃ A : Set (ModelChart n .euclidean M), IsCountableAdaptedAtlas D A ∧
          (∀ p, p ∈ leafSet A k p) ∧
          (∀ p q, leafSet A k p = leafSet A k q ∨ Disjoint (leafSet A k p) (leafSet A k q)) ∧
          ∀ p, Nonempty (Leaf (fun x => (D.fiber x).comap (L x).toLinearMap) A k p)

/-- Each plaque is the domain of an actual chart in the Mathlib maximal
atlas, with the longitudinal coordinates of its adapted ambient chart. -/
def plaqueChartType : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {n k : ℕ} {P : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)}
    {A : Set (ModelChart n .euclidean M)} {p : M} (L : Leaf P A k p),
    letI := leafTopology A k p
    letI := L.charts
    ∀ (e : ModelChart n .euclidean M), e ∈ A → ∀ z : Euclidean (n-k),
      SmoothManifolds.FrobeniusData.coordinateSlice e k z ⊆ leafSet A k p →
      ∃ (hk : k ≤ n) (c : OpenPartialHomeomorph (leafSet A k p) (Euclidean k)),
        c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Euclidean k) ∞ (leafSet A k p) ∧
        c.source = {q | q.val ∈ SmoothManifolds.FrobeniusData.coordinateSlice e k z} ∧
        ∀ q ∈ c.source, c q = longitudinalCoordinates hk (e q.val).val

/-- Symmetries of the distribution restrict to diffeomorphisms between
the full intrinsic leaves. -/
def leafDiffeomorphType : Prop :=
  ∀ {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n k : ℕ} (P : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x))
    (A : Set (ModelChart n .euclidean M)) (_cover : ∀ p, p ∈ leafSet A k p)
    (leaves : ∀ p, Leaf P A k p) (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
    (∀ x, (P x).map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x).toLinearMap = P (f x)) →
    ∀ p,
      letI := leafTopology A k p
      letI := (leaves p).charts
      letI := leafTopology A k (f p)
      letI := (leaves (f p)).charts
      ∃ g : leafSet A k p ≃ₘ⟮𝓘(ℝ, Euclidean k), 𝓘(ℝ, Euclidean k)⟯ leafSet A k (f p),
        ∀ x, (g x).val = f x.val

end Specs.GeoEleven.FrobeniusLeaves

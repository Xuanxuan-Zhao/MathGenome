import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HopfRinow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TotallyGeodesicCurvature

open Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.FlatGeometry

open _root_.GeoEleven (RiemannianMetricData SmoothEmbedding)
open AffineDefs CurvatureDefs GeodesicDefs LengthDistance LeviCivitaBasic TotallyGeodesicCurvature

universe e f u


/-- At any point of a connected, complete, totally geodesic submanifold,
the ambient exponential is defined on the entire tangent subspace and its
image there is the whole submanifold. The metric on the submanifold is induced. -/
def range_eq_exp_tangentType : Prop :=
  ∀ {E : Type e} {F : Type f} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [ConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (h : RiemannianMetricData (M := N) 𝓘(ℝ, F))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (D : AffineConnectionValue (M := N) 𝓘(ℝ, F)),
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    completeDef g → completeDef h →
    ∀ (i : M → N), SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) i →
      (∀ p v w, g.inner p v w = h.inner (i p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p w)) →
      TotallyGeodesicValue C D i →
      ∀ p : M,
        let T := LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p).toLinearMap
        ∃ hdom : ∀ v : T, (v : TangentSpace 𝓘(ℝ, F) (i p)) ∈ geodesicExpDomainValue D (i p),
          range i = range (fun v : T => geodesicExpValue D (i p) ⟨v, hdom v⟩)

/-- An induced flat metric on a totally geodesic submanifold forces the
ambient sectional curvature to vanish on every two-plane tangent to it. -/
def sectionalCurvature_eq_zeroType : Prop :=
  ∀ {E : Type e} {F : Type f} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (h : RiemannianMetricData (M := N) 𝓘(ℝ, F))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (D : AffineConnectionValue (M := N) 𝓘(ℝ, F)),
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
    ∀ (i : M → N), SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) i →
      (∀ p v w, g.inner p v w = h.inner (i p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p w)) →
      TotallyGeodesicValue C D i →
      ∀ (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (R' : CurvatureTensorData (M := N) 𝓘(ℝ, F)),
        RepresentsAffineCurvatureValue C R → RepresentsAffineCurvatureValue D R' →
        IsFlatValue R →
        ∀ (p : M) (x y : TangentSpace 𝓘(ℝ, F) (i p)),
          x ∈ LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p).toLinearMap →
          y ∈ LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p).toLinearMap →
          ∀ hxy : LinearIndependent ℝ ![x, y], sectionalCurvatureValue h R' (i p) x y hxy = 0

end Specs.GeoEleven.FlatGeometry

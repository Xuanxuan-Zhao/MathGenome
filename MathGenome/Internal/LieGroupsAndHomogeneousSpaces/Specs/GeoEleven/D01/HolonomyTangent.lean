import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TransportedCurvatureSpan

open scoped ContDiff Manifold

namespace Specs.GeoEleven.HolonomyTangent

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs CurvatureDefs HolonomyDefs TransportedCurvatureSpan

/-- Holonomy-invariant tangent subspaces are precisely those preserved by
the real span of the curvature operators transported to the base point. -/
def holonomyInvariant_iff_span_stableType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (hC : IsLeviCivitaConnectionValue g C)
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
    RepresentsAffineCurvatureValue C R →
    ∀ (p : M) (W : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)),
      HolonomyInvariantValue g C hC p W ↔
        ∀ A ∈ spanValue C R p, ∀ w ∈ W, A w ∈ W

end Specs.GeoEleven.HolonomyTangent

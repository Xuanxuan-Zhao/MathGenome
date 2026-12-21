import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.IrreducibleRicci

open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
  Specs.GeoEleven.HolonomyDefs Specs.GeoEleven.LeviCivitaBasic
open _root_.GeoEleven (RiemannianMetricData)

/-- The Ricci tensor is a single nonzero real multiple of the metric on a connected,
nonflat manifold with parallel curvature and irreducible tangent holonomy. -/
def scalarType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E))
    (hC : IsLeviCivitaValue g C),
    RepresentsAffineCurvatureValue C R → HasParallelCurvatureValue C R →
    ¬ IsFlatValue R →
    ∀ p : M, HolonomyIrreducibleAtValue g C hC p →
      ∃ c : ℝ, c ≠ 0 ∧ ∀ q : M, ∀ x y : TangentSpace 𝓘(ℝ, E) q,
        ricciValue R q x y = c * g.inner q x y

end Specs.GeoEleven.IrreducibleRicci

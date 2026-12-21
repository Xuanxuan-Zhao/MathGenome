import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GlobalSymmetryDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.LengthDistance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.LocalReflectionCriterion
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped ContDiff Manifold

namespace Specs.GeoEleven.GlobalReflections

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs CurvatureDefs GeodesicDefs RiemannianDefs LeviCivitaBasic NormalCoordinates

universe u v

/-- On every smooth Riemannian manifold, local isometric reflections at all
points are equivalent to parallel Levi-Civita curvature. -/

def localCriterionType : Prop := LocalReflectionCriterion.criterionType.{u, v}

/-- On a complete connected simply connected manifold of parallel curvature,
the point symmetry at each center is unique and extends the exponential
reflection on every normal ball at that center. -/
def globalExtensionType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [SimplyConnectedSpace M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)),
    IsLeviCivitaValue g C → RepresentsAffineCurvatureValue C R →
    LengthDistance.completeValue g → HasParallelCurvatureValue C R →
    ∀ p : M, ∃! s : RiemannianIsometryValue g g,
      GlobalSymmetryDefs.IsPointSymmetryValue g p s ∧
      ∀ (r : ℝ) (b : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞),
        0 < r → b.source = tangentBall g p r →
        (∀ v ∈ b.source,
          (tangentSpaceCastModel 𝓘(ℝ, E) p).symm v ∈ geodesicExpDomainValue C p ∧
          b v = expAt C p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm v)) →
        ∀ v ∈ b.source, s.val (b v) = b (-v)

end Specs.GeoEleven.GlobalReflections

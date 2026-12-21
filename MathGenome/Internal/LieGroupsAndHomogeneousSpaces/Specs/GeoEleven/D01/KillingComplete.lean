import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.KillingFlow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.LengthDistance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryFrames

open scoped Manifold ContDiff
open SmoothManifolds.MaximalFlowData

namespace Specs.GeoEleven.KillingComplete


def maximalFlow_globalType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E)),
      LengthDistance.completeDef g →
      ∀ (X : (p : M) → TangentSpace 𝓘(ℝ, E) p), KillingFlow.isKillingValue g X →
      ∀ F : CurveFamily M, SmoothFlows.MaximalFamily X F →
        ∀ p, (F.interval p).carrier = Set.univ

/-- The global flow of a Killing field on a complete connected manifold, with
joint smoothness and Riemannian isometries at every time. -/
def globalIsometricFlow_existsType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M],
    ∀ (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E)),
      LengthDistance.completeDef g →
      ∀ (X : (p : M) → TangentSpace 𝓘(ℝ, E) p), KillingFlow.isKillingValue g X →
      ∃ (F : CurveFamily M) (φ : ℝ → IsometryFrames.isometryGroupValue g),
        SmoothFlows.MaximalFamily X F ∧
        (∀ p, (F.interval p).carrier = Set.univ) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (flow F) ∧
        (∀ t p, (φ t).val p = F.curve p t) ∧
        (∀ p, (φ 0).val p = p) ∧
        (∀ s t p, (φ (s + t)).val p = (φ t).val ((φ s).val p))

end Specs.GeoEleven.KillingComplete

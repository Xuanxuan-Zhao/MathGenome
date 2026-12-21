import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds

open Set
open scoped ContDiff Manifold Topology

namespace Specs.GeoEleven.EmbeddingStability

variable {E H M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coordinate ball relative to the model range. For a boundary chart this is
the intersection of the ball with the closed half-space. -/
def coordinateBall (I : ModelWithCorners ℝ E H) (x : M) (r : ℝ) : Set E :=
  Metric.ball (extChartAt I x x) r ∩ range I

/-- The closed coordinate ball relative to the model range. -/
def closedCoordinateBall (I : ModelWithCorners ℝ E H) (x : M) (r : ℝ) : Set E :=
  Metric.closedBall (extChartAt I x x) r ∩ range I

/-- The corresponding open chart neighborhood in the manifold. -/
def chartNeighborhood (I : ModelWithCorners ℝ E H) (x : M) (r : ℝ) : Set M :=
  (extChartAt I x).source ∩ (extChartAt I x) ⁻¹' coordinateBall I x r

/-- Values of a manifold map in a source chart, with normed-space target. -/
noncomputable def inCoordinates (I : ModelWithCorners ℝ E H) (x : M) (f : M → F) : E → F :=
  f ∘ (extChartAt I x).symm

/-- The full derivative in the source chart, including at boundary points. -/
noncomputable def coordinateDerivative (I : ModelWithCorners ℝ E H)
    (x : M) (f : M → F) (u : E) : E →L[ℝ] F :=
  fderivWithin ℝ (inCoordinates I x f) (extChartAt I x).target u

/-- The compact-manifold embedding stability assertion. The model includes both
the full vector space and the ordinary closed half-space. -/
def smoothEmbedding_stableType : Prop :=
  ∀ {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace H M] [CompactSpace M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (i : M → F),
    _root_.GeoEleven.SmoothEmbedding I 𝓘(ℝ, F) i →
    ∃ (centers : Finset M) (r : M → ℝ) (P : M → F →L[ℝ] E) (ε : ℝ), 0 < ε ∧
      (∀ c ∈ centers, 0 < r c ∧ IsOpen (chartNeighborhood I c (r c)) ∧
        Convex ℝ (coordinateBall I c (r c)) ∧
        IsCompact (closedCoordinateBall I c (r c)) ∧
        closedCoordinateBall I c (r c) ⊆ (extChartAt I c).target ∧
        (P c).comp (coordinateDerivative I c i (extChartAt I c c)) =
          ContinuousLinearMap.id ℝ E ∧
        ∀ u ∈ closedCoordinateBall I c (r c),
          ‖(P c).comp (coordinateDerivative I c i u) - ContinuousLinearMap.id ℝ E‖ < 1 / 4) ∧
      (∀ x : M, ∃ c ∈ centers, x ∈ chartNeighborhood I c (r c)) ∧
      ∀ j : M → F, ContMDiff I 𝓘(ℝ, F) ∞ j →
        (∀ c ∈ centers, ∀ u ∈ closedCoordinateBall I c (r c),
          ‖inCoordinates I c j u - inCoordinates I c i u‖ < ε ∧
          ‖coordinateDerivative I c j u - coordinateDerivative I c i u‖ < ε) →
        _root_.GeoEleven.SmoothEmbedding I 𝓘(ℝ, F) j ∧
        ∀ c ∈ centers,
          (∀ u ∈ closedCoordinateBall I c (r c),
            ‖(P c).comp (coordinateDerivative I c j u) - ContinuousLinearMap.id ℝ E‖ < 1 / 2) ∧
          ∀ u ∈ coordinateBall I c (r c), ∀ v ∈ coordinateBall I c (r c),
            (1 / 2) * ‖u - v‖ ≤
              ‖P c (inCoordinates I c j u) - P c (inCoordinates I c j v)‖

end Specs.GeoEleven.EmbeddingStability

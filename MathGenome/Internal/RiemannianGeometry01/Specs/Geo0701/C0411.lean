import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CartanHadamard

set_option autoImplicit false

namespace Specs.Geo0701.C0411

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.NonpositiveJacobiData P202.CompletenessData
  P202.ExponentialData P202.ExponentialPullbackData P202.CompleteExponentialData
  P202.CoveringMetricData
open Set

universe u

/-- The connection and tensor represent the Levi-Civita connection and its curvature.
The maximal geodesic family exists, and every such family defines an everywhere
defined smooth exponential covering on the ordinary affine tangent fiber. -/
def exponentialCoveringType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    NonpositiveSectionalCurvature g R → LengthMetricComplete g →
    (∃ F : CurveFamily (Phase S), IsMaximalFamily S C F) ∧
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
      ∀ p : M, ∃ A : AffineFiberModel S p,
        letI := A.topology
        FullExponentialAt F p ∧ SmoothCovering A.manifold S (fiberExponential F p)

/-- On a simply connected base each exponential covering is a diffeomorphism.
The minimizing segment exists for every ordered pair, and geodesic segments
with the same ordered endpoints agree after affine normalization to [0,1]. -/
def simplyConnectedType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    [SimplyConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    NonpositiveSectionalCurvature g R → LengthMetricComplete g →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ p : M,
      (∀ A : AffineFiberModel S p,
        letI := A.topology
        ∃ D : Diffeomorph A.manifold.smoothStructure.val S.smoothStructure.val,
          ∀ v, D.toEquiv v = fiberExponential F p v) ∧
      MinimizingGeodesicsFrom g C F p ∧
      ∀ (q : M) (a b c d : ℝ), a < b → c < d →
      ∀ (I J : D13Unified.OpenTimeInterval) (γ η : ℝ → Phase S),
        Icc a b ⊆ I.carrier → Icc c d ⊆ J.carrier →
        IsGeodesicOn S C I.carrier γ → IsGeodesicOn S C J.carrier η →
        (γ a).1 = p → (η c).1 = p → (γ b).1 = q → (η d).1 = q →
        ∀ t ∈ Icc (0 : ℝ) 1,
          (γ ((b - a) * t + a)).1 = (η ((d - c) * t + c)).1

/-- The smooth atlas is the maximal lift of the base atlas. The metric is
the pullback under the covering projection and its length metric is complete. -/
def HasCompleteLiftedGeometry {n : ℕ} {M E : Type u}
    [TopologicalSpace M] [TopologicalSpace E]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S) (π : E → M) : Prop :=
  ∃ T : SmoothManifold n .euclidean E,
    T.smoothStructure.val = maximalExtension ⊤
      (SmoothManifolds.CoveringData.liftedAtlas S.smoothStructure.val π) ∧
    ∃ hp : SmoothCovering T S π,
      (∃ h : RiemannianMetric T, IsLocalIsometry h g π ∧
        (∀ x v w, pairing h x v w = pairing g (π x)
          (SmoothManifolds.differential T S π hp.2.1 x v)
          (SmoothManifolds.differential T S π hp.2.1 x w)) ∧
        LengthMetricComplete h) ∧
      Nonempty (Diffeomorph T.smoothStructure.val {P202.CartanHadamardData.euclideanChart n})

/-- A simply connected covering exists, and any simply connected covering
carries the complete lifted geometry and is diffeomorphic to ordinary ℝⁿ. -/
def universalCoverType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    NonpositiveSectionalCurvature g R → LengthMetricComplete g →
    (∃ (E : Type u) (τ : TopologicalSpace E) (π : E → M),
      letI := τ
      SimplyConnectedSpace E ∧ HasCompleteLiftedGeometry S g π) ∧
    (∀ (E : Type u) [TopologicalSpace E] [SimplyConnectedSpace E] (π : E → M),
      P202Specs.Topology.Covering π → HasCompleteLiftedGeometry S g π)

end Specs.Geo0701.C0411

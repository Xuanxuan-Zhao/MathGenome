import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.CompletenessData P202.CompleteExponentialData P202.CurvatureData P202.RicciData
open Set Filter
open scoped Topology
namespace Specs.IndexGeometry.GEO12

def intrinsicIndexSupport : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : SmoothManifold n .euclidean X) (m : P202.MetricData.RiemannianMetric S),
    LengthMetricComplete m → ∀ (C : Connection (tangentBundle S)), IsLeviCivita m C →
    ∀ T : CurvatureTensor S, RepresentsCurvature C T →
    ∀ F : CurveFamily (Phase S), P202.GeodesicData.IsMaximalFamily S C F →
    ∀ (q y : X) (l a : ℝ), lengthDistance m q y = l → 0 < a → a ≤ l →
    ∃ (J : D13Unified.OpenTimeInterval) (u : ℝ → Phase S),
      IsGeodesicOn S C J.carrier u ∧ Icc 0 l ⊆ J.carrier ∧
      (u 0).1 = q ∧ (u l).1 = y ∧
      (∀ s ∈ J.carrier, P202.MetricData.tangentNorm m (u s).1 (u s).2 = 1) ∧
      ∃ h : X → ℝ, SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val h y ∧
        h y = l ∧ (∀ᶠ z in 𝓝 y, lengthDistance m q z ≤ h z) ∧
        ∀ E : Module.Basis (Fin n) ℝ (TangentSpace S y), IsOrthonormalBasis m y E →
          let R := fun s => ricci T (u s).1 (u s).2 (u s).2
          (∑ i, deriv (deriv (fun r : ℝ => h (fiberExponential F y (r • E i)))) 0) ≤
            (∫ s in (0:ℝ)..a, (n:ℝ)/a^2 - (s/a)^2 * R s) + (∫ s in a..l, -R s)

end Specs.IndexGeometry.GEO12

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutLocusNull

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.CompleteExponentialData Geo0701.Specs.ClosedGeodesics

namespace IndexGeometry.GEO12.Tube
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}

/-- Squared Hilbert-Schmidt norm in every orthonormal frame. -/
def curvatureBound (g : P202.MetricData.RiemannianMetric S) (R : CurvatureTensor S) : Prop :=
  ∀ x (e : Fin n → TangentSpace S x),
    (∀ i j, P202.MetricData.pairing g x (e i) (e j) = if i = j then 1 else 0) →
    (∑ i, ∑ j, ∑ k, ∑ l, curvatureForm g R x (e i) (e j) (e k) (e l) ^ 2) ≤ 1

def neighborhood (g : P202.MetricData.RiemannianMetric S) (q : ℝ → Phase S) (r : ℝ) : Set X :=
  {x | ∃ t : ℝ, x ∈ connectedComponent (q t).1 ∧ lengthDistance g (q t).1 x < r}

end IndexGeometry.GEO12.Tube

namespace Specs.IndexGeometry.GEO12.Tube
open _root_.IndexGeometry.GEO12.Tube

def volumeBound : Prop :=
  ∀ n : ℕ, ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
      (S : SmoothManifold n .euclidean X) (g : P202.MetricData.RiemannianMetric S)
      (D : Connection (tangentBundle S)), IsLeviCivita g D →
    ∀ R : CurvatureTensor S, RepresentsCurvature D R → curvatureBound g R →
    ∀ (P : ℝ) (q : ℝ → Phase S), isClosedGeodesic D P q →
    ∀ r : ℝ, 0 < r → r ≤ r₀ →
      P202.CutNullData.volume g (neighborhood g q r) ≤
        ENNReal.ofReal (C * closedGeodesicLength g P q * r ^ (n - 1))

end Specs.IndexGeometry.GEO12.Tube

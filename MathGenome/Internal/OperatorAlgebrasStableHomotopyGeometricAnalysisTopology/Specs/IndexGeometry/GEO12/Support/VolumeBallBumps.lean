import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

open Set
namespace Specs.IndexGeometry.GEO12.VolumeLower
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.RicciFlow

def ballBumpsOfDistance : Prop :=
  ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : Manifold), M.dim = n → Closed M →
    ConnectedSpace M → ∀ (g : RiemannianMetric M),
    (∃ (S : SmoothManifolds.AtlasData.SmoothManifold M.dim .euclidean M)
       (m : P202.MetricData.RiemannianMetric S), ∀ x y : M,
       distance g x y = ENNReal.ofReal (P202.CompleteExponentialData.lengthDistance m x y)) →
    ∀ (r : ℝ), 0 < r → ∀ x : M,
    let s := {y | distance g x y < ENNReal.ofReal r}
    ∃ η : M → ℝ, ScalarOn M univ η ∧ (∀ y, 0 ≤ η y) ∧
      (∀ y ∉ s, η y = 0) ∧ (∀ y, distance g x y < ENNReal.ofReal (r/2) → η y = 1) ∧
      ∀ y, 4 * r^2 * gradSq g η y ≤ s.indicator (fun _ => 1) y * B

end Specs.IndexGeometry.GEO12.VolumeLower

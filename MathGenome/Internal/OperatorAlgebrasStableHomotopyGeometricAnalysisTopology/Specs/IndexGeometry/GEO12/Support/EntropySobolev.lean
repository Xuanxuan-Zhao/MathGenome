import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

open MeasureTheory Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
namespace Specs.IndexGeometry.GEO12
local instance entropySobolevBorel (M : Manifold) : MeasurableSpace M := borel M

def entropySobolev : Prop :=
  ∀ (N : Manifold) [Nonempty N], Closed N → ∀ (g : RiemannianMetric N)
    (V : Volume g), ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ z : N → ℝ, ScalarOn N Set.univ z → (∀ x, 0 < z x) → (∫ x, (z x)^2 ∂V.measure.μ) = 1 →
      (∫ x, z x ^ (2 * (1 + δ)) ∂V.measure.μ) ≤
        C * (1 + 4 * ∫ x, gradSq g z x ∂V.measure.μ) ^ (1 + δ)
end Specs.IndexGeometry.GEO12

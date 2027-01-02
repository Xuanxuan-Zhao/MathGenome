import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

open MeasureTheory
open scoped Manifold
namespace Specs.IndexGeometry.GEO12.VolumeLower
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.RicciFlow
local instance meas (N : Manifold) : MeasurableSpace N := borel N
def densitySobolevType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M →
    ∀ (g : RiemannianMetric M) (V : Volume g), IsFiniteMeasure V.measure.μ →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ u : M → ℝ, Normalized V u →
      (∫ x, u x * (u x)^δ ∂V.measure.μ) ≤
        C * (1 + (∫ x, Real.sqrt (gradSq g u x) ∂V.measure.μ)^2)

end Specs.IndexGeometry.GEO12.VolumeLower

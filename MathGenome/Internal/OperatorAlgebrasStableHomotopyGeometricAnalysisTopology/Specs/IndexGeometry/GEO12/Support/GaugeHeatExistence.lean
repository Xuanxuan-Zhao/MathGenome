import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_06

open Set
namespace IndexGeometry.GEO12.GaugeHeat
open Gauge Geometry C606

def fixedExists : Prop :=
  C606.parabolic → ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} (P : Frames M r)
    (m : RiemannianMetric M) (A₀ : LocalForms M r), Connection P A₀ →
    ∃ T : ℝ, 0 < T ∧ ∃ A, Flow P m A₀ true (Icc 0 T) A

end IndexGeometry.GEO12.GaugeHeat

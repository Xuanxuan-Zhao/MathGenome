import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeFlow

open scoped Manifold
namespace Specs.IndexGeometry.GEO12.YamabeGreenC2
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe

def result : Prop :=
  ∀ {M : Manifold}, Closed M → 3 ≤ M.dim → Nonempty M →
    ∀ (g : RiemannianMetric M) (P : ChartPartition M) (u v : M → ℝ),
    ContMDiff M.model 𝓘(ℝ, ℝ) 2 u → ContMDiff M.model 𝓘(ℝ, ℝ) 2 v →
    integral P g (fun x =>
      a M.dim * g.g x (gradient g u x) (gradient g v x) + scalar g x * u x * v x) =
    integral P g (fun x => L₀ g u x * v x)

end Specs.IndexGeometry.GEO12.YamabeGreenC2

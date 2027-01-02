import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact

open Set
namespace IndexGeometry.GEO12.KernelUniqueness
open Geometry RicciFlow KernelCompact

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  ∀ (V : ∀ t, Volume (g t)) (q : M) (u v : ℝ → M → ℝ),
    Kernel V a b q u → Kernel V a b q v → EqOn u v (Ico a b)

end IndexGeometry.GEO12.KernelUniqueness

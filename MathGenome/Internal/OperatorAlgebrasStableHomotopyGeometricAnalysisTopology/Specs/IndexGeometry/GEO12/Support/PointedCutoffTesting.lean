import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedDistanceBarrier

noncomputable section
open Set Filter Topology MeasureTheory
namespace IndexGeometry.GEO12.PointedKernel
open Geometry RicciFlow DirichletKernels

def cutoffTestingResult : Prop :=
  ∀ {M : Manifold} (q : M) (a b : ℝ), a < b → M.model.boundary M = ∅ →
    ∀ g : ℝ → RiemannianMetric M, IsFlow g (Icc a b) →
    (∀ t ∈ Icc a b, Pointed.completeMetric (g t)) →
    (∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ B) →
    ∀ (V : ∀ t, Volume (g t)) (D : ℕ → Set M) (u : ℕ → ℝ → M → ℝ),
    Exhaustion q D → (∀ j, Kernel V (D j) a b q (u j)) → MassBound V a b q D u

end IndexGeometry.GEO12.PointedKernel

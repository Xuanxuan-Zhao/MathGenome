import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PointedKernel

noncomputable section
open MeasureTheory Set Filter Topology
namespace IndexGeometry.GEO12.DirichletExhaustionLimit
open RicciFlow Geometry DirichletKernels PointedKernel

def result : Prop :=
  ∀ {M : Manifold} {g : ℝ → RiemannianMetric M} {q : M} {a b : ℝ},
    a < b → IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t))
    (D : ℕ → Set M) (u : ℕ → ℝ → M → ℝ),
    Exhaustion q D → (∀ j, Kernel V (D j) a b q (u j)) →
    ∃ k, Fundamental V univ a b q k ∧ ∀ t ∈ Ico a b, ∀ x : M,
      Tendsto (fun j => (D j).indicator (u j t) x) atTop (𝓝 (k t x))

end IndexGeometry.GEO12.DirichletExhaustionLimit

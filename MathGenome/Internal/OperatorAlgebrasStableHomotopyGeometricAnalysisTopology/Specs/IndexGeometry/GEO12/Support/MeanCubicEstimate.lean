import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanBounds

open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow IndexGeometry.GEO12.MeanBounds Set
namespace Specs.IndexGeometry.GEO12.MeanCubicEstimate

def cubic : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m}
    {g : ℝ → RiemannianMetric M} {y : ℕ → ℝ → M → ℝ},
    closedMCF (Ico 0 T) F → normalParametrization (Ico 0 T) F → Induced F (Ico 0 T) g →
    (∀ t ∈ Ico 0 T, ∀ x, (∃ N, LocalNormal F (Ico 0 T) t x N) ∧
      ∀ N, LocalNormal F (Ico 0 T) t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x) →
    Evolution F (Ico 0 T) g → Cubic T g y

end Specs.IndexGeometry.GEO12.MeanCubicEstimate

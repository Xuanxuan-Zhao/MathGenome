import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanBounds

open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow IndexGeometry.GEO12.MeanBounds Set
namespace Specs.IndexGeometry.GEO12.MeanFixedChartBounds

def fixedBounds : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m}
    {g : ℝ → RiemannianMetric M} {y : ℕ → ℝ → M → ℝ},
    closedMCF (Ico 0 T) F → normalParametrization (Ico 0 T) F → Induced F (Ico 0 T) g →
    (∀ t ∈ Ico 0 T, ∀ x, (∃ N, LocalNormal F (Ico 0 T) t x N) ∧
      ∀ N, LocalNormal F (Ico 0 T) t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x) →
    BoundedForm F (Ico 0 T) →
    (∀ k s, 0 < s → Parabolic.TailBound (y k) s T) →
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T, ∀ x v,
      ‖differential (F 0) x v‖ ≤ C * ‖differential (F t) x v‖ ∧
      ‖differential (F t) x v‖ ≤ C * ‖differential (F 0) x v‖) →
    FixedBounds F T

end Specs.IndexGeometry.GEO12.MeanFixedChartBounds

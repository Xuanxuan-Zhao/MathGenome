import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.GEO12.RicciFlow Set

namespace Specs.IndexGeometry.GEO12.EntropyLower

/-- Comparison up to any regular time, without using the choice of singular point. -/
def comparison : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T : ℝ), ClosedTypeI g T →
    ∀ (V : ∀ s, Volume (g s)) (t : ℝ), t ∈ Ico 0 T → ∀ r : ℝ, 0 < r →
      mu (g 0) (V 0) (t + r^2) ≤ mu (g t) (V t) (r^2)

/-- Apply at the initial metric with scale t + r². -/
def uniformLower : Prop :=
  ∀ (M : Manifold) [Nonempty M], Closed M → ∀ (g : RiemannianMetric M)
    (V : Volume g) (a b : ℝ), 0 < a → a ≤ b →
    ∃ C : ℝ, ∀ τ ∈ Icc a b, C ≤ mu g V τ

end Specs.IndexGeometry.GEO12.EntropyLower

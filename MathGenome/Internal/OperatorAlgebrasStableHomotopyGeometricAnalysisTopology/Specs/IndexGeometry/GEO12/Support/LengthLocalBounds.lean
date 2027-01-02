import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthFirst

open scoped Manifold
open Set Metric
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.LengthFirst

namespace Specs.IndexGeometry.GEO12.LengthLocalBounds

def localBounds : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
    Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
    ∀ (p a : M) (c : ℝ), c ∈ Ioo 0 T → ∀ z ∈ region p a c,
      let e := extChartAt M.model a
      ∃ d f ρ B : ℝ, 0 < d ∧ d < z.1 ∧ z.1 < f ∧ f < c ∧ 0 < ρ ∧ 0 < B ∧
        closedBall z.2 ρ ⊆ interior e.target ∧
        IsCompact (e.symm '' closedBall z.2 ρ) ∧
        e.symm '' closedBall z.2 ρ ⊆ e.source ∧
        e.symm z.2 ∈ interior (e.symm '' closedBall z.2 ρ) ∧
        (∀ w ∈ closedBall z.2 ρ, e.symm w ∈ connectedComponent p) ∧
        ∀ b ∈ Ico c T, ∀ y ∈ Icc d f ×ˢ closedBall z.2 ρ, |pull g b p a y| ≤ B

end Specs.IndexGeometry.GEO12.LengthLocalBounds

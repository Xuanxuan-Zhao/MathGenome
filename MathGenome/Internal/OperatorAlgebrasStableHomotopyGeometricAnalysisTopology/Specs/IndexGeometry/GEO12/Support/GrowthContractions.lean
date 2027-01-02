import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength

open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength

namespace Specs.IndexGeometry.GEO12.GrowthContractions

def contract : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
      Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
      ∃ D : ℝ, 0 ≤ D ∧ (∀ s ∈ Ico 0 T, ∀ y, |scalar (g s) y| ≤ D / (T-s)) ∧
        ∀ s ∈ Ico 0 T, ∀ y : M, ∀ v : Tangent M y,
          |ricci (g s) y v v| ≤ D / (T-s) * (g s).g y v v

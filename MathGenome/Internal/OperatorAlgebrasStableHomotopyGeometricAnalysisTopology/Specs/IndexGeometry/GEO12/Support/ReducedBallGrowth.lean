import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryChartCalculus

noncomputable section
open scoped Manifold Topology ENNReal
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.Pointed
open IndexGeometry.GEO12.OrdinaryChartCalculus
namespace Specs.IndexGeometry.GEO12.ReducedBallGrowth
local instance (M : Manifold) : MeasurableSpace M := borel M
def bounds : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T : ℝ), ClosedTypeI g T →
  ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l →
  ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → Tendsto r atTop atTop →
  ∀ k : ℕ → ℝ → RiemannianMetric M,
  (∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
    (k j s).g x v w = r j * (g (T + s / r j)).g x v w) →
  ∀ (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N),
  ConnectedSpace N → N.model.boundary N = ∅ → IsFlow h (Iio 0) →
  (∀ s < 0, completeMetric (h s)) →
  ∀ E : Comparison (A := fun _ => M) q (fun _ => p),
  flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h →
  ∀ W : ∀ j s, Volume (k j s), ∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 →
    ∃ D L : ℝ, 0 < D ∧ ∀ᶠ j in atTop, ∀ s ∈ I,
      Measurable (fun x => (distance (k j s) p x).toReal) ∧
      (∀ x, distance (k j s) p x ≠ ⊤) ∧
      ∀ n : ℕ, (W j s).measure.μ {x | distance (k j s) p x < ENNReal.ofReal ((n:ℝ)+1)} ≤
        ENNReal.ofReal (D * Real.exp (L * ((n:ℝ)+1)))
end Specs.IndexGeometry.GEO12.ReducedBallGrowth

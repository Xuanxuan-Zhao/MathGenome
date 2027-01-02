import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed

noncomputable section
open scoped Manifold Topology ENNReal
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.Pointed
namespace Specs.IndexGeometry.GEO12.ReducedScalarLimit
def convergence : Prop :=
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
    TendstoLocallyUniformlyOn
      (fun j (z : ℝ × N) => scalar (g (T + z.1 / r j)) (E.map j z.2) / r j)
      (fun z => scalar (h z.1) z.2) atTop (Iio 0 ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × N => scalar (h z.1) z.2) (Iio 0 ×ˢ univ)
end Specs.IndexGeometry.GEO12.ReducedScalarLimit

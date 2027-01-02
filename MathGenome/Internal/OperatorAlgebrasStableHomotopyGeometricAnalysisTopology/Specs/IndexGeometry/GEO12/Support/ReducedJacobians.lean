import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed


noncomputable section
open scoped Manifold Topology ENNReal
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.Pointed

namespace Specs.IndexGeometry.GEO12.ReducedJacobians
local instance (M : Manifold) : MeasurableSpace M := borel M

def jacobians : Prop :=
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
  ∀ (W : ∀ j s, Volume (k j s)) (U : ∀ s, Volume (h s)),
    ∀ s < 0, ∀ K : Set N, IsCompact K → (U s).measure.μ K ≠ ⊤ ∧
      ∃ J : ℕ → N → ℝ, TendstoUniformlyOn J (fun _ => 1) atTop K ∧
        (∀ᶠ j in atTop, ContinuousOn (J j) K) ∧
        ∀ᶠ j in atTop, ∀ F : M → ℝ, Continuous F →
          (∫ x in E.map j '' K, F x ∂(W j s).measure.μ) =
            ∫ y in K, F (E.map j y) * J j y ∂(U s).measure.μ
end Specs.IndexGeometry.GEO12.ReducedJacobians

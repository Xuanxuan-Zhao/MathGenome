import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SingularChoice

open Set Filter
namespace IndexGeometry.GEO12.D04A07
open Geometry RicciFlow Pointed SingularChoice

/-- Nonflatness of any complete pointed tangent flow at a Type-I singular point. -/
def Statement : Prop :=
  ∀ (M N : Manifold) (g : ℝ → RiemannianMetric M) (T : ℝ) (p : M),
    ClosedTypeI g T → SingularPoint g T p →
    ∀ (L : ℕ → ℝ) (A : ℕ → ℝ → RiemannianMetric M),
    Tendsto L atTop atTop → (∀ n, 0 < L n) →
    (∀ n s, s ∈ Ico (-(L n) * T) 0 → Scaled (g (T + s / L n)) (A n s) (L n)) →
    ∀ (o : N) (h : ℝ → RiemannianMetric N),
    N.model.boundary N = ∅ → IsFlow h (Iio 0) →
    (∀ s < 0, completeMetric (h s)) →
    (∀ a b : ℝ, a < b → b < 0 →
      pointedFlowConvergence (A := fun _ => M) (fun _ => p)
        (fun n => Ico (-(L n) * T) 0) A o (Icc a b) h) →
    (∃ B δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (T/2) T, ∀ W : Volume (g t),
      ∀ r ∈ Ioo 0 δ, B ≤ mu (g t) W (r^2)) →
    ¬ (∀ s < 0, ∀ x u v w z, rm (h s) x u v w z = 0)

end IndexGeometry.GEO12.D04A07

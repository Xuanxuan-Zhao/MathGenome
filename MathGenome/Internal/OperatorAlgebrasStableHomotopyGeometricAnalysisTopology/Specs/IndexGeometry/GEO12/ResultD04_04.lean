import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A07
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedRigidity

open Set Filter
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.D0404
open Geometry RicciFlow Pointed SingularChoice ReducedRigidity

/-- One subsequence and one family of pointed comparison maps suffice on the
whole negative time axis. In the shrinker equation, -s = |s| for s < 0. -/
def Statement : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T : ℝ) (p : M),
    ClosedTypeI g T → SingularPoint g T p →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∃ (A : ℕ → ℝ → RiemannianMetric M) (φ : ℕ → ℕ)
      (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N) (f : ℝ → N → ℝ),
      (∀ i, ∀ s ∈ Ico (-L i * T) 0, Scaled (g (T+s/L i)) (A i s) (L i)) ∧
      StrictMono φ ∧ N.dim = M.dim ∧ N.model.boundary N = ∅ ∧ ConnectedSpace N ∧
      IsFlow h (Iio 0) ∧
      completePointedFlowConvergence (A := fun _ => M) (fun _ => p)
        (fun j => Ico (-L (φ j) * T) 0) (fun j => A (φ j)) q (Iio 0) h ∧
      (¬ ∀ s < 0, ∀ x u v w z, rm (h s) x u v w z = 0) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod N.model) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × N => f z.1 z.2) (Iio 0 ×ˢ univ) ∧
      equation h f ∧ canonical h f

end IndexGeometry.GEO12.D0404

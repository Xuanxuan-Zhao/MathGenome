import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SheetFrameCompactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SheetTransversality

open Filter Metric Topology
namespace IndexGeometry.GEO12.SheetPlaneSelection
open Geometry GraphPeak SheetFrames SheetTransversality

def DiskSupply {N : Manifold} (h : RiemannianMetric N) (s : ℕ → Sheet h) (x : N) : Prop :=
  ∀ (e : OpenPartialHomeomorph Space N) (R : ℝ), Centered h x e R →
    ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (y : ℕ → Space), Tendsto y atTop (𝓝 0) →
    ∀ (p : ∀ n, (s (σ n)).S) (a : ℕ → G) (L : G), FrameLimit a L → Ortho L →
    (∀ᶠ n in atTop, y n ∈ ball 0 R ∧ Adapted e (y n) (s (σ n)) (p n) (a n)) →
    ∃ δ > 0, ∃ C, ∀ᶠ n in atTop, DiskAt e (s (σ n)) (y n) (a n) δ C

def selection : Prop :=
  ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
    (s : ℕ → Sheet h) (x : N), DiskSupply h s x →
    ∃ e R, Centered h x e R ∧ ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∃ᶠ n in atTop,
      ∀ y ∈ ball (0 : Space) r, ∀ p : (s n).S, e y = (s n).f p →
        ∃ m : Plane →L[ℝ] ℝ, ‖m‖ < ε ∧ ∀ v, (D (s n) e p v).2 = m (D (s n) e p v).1

end IndexGeometry.GEO12.SheetPlaneSelection

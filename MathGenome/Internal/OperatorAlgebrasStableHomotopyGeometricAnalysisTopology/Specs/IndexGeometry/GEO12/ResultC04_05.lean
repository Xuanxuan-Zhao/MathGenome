import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapEnergy

noncomputable section
namespace Specs.IndexGeometry.GEO12.Bochner
open _root_.IndexGeometry.GEO12 Geometry MapEnergy

def identity : Prop :=
  ∀ {M N : Manifold} (g : RiemannianMetric M) (h : RiemannianMetric N)
    (u : M → N), Smooth M N u → ∀ (x : M) (b : Frame M x), orthonormal g x b →
    let U := fun i => differential u x (b i)
    let B := fun k i => mapHessian g h u x (b k) (b i)
    laplacian g (energyDensity g h u) x =
      (∑ i, ∑ k, h.g (u x) (B k i) (B k i)) +
      (∑ i, h.g (u x) (pullbackDerivative h u (tension g h u) x (b i)) (U i)) +
      (∑ i, h.g (u x) (differential u x (sharp g x (ricci g x (b i)))) (U i)) -
      (∑ i, ∑ k, rm h (u x) (U k) (U i) (U i) (U k))

/-- Nonpositive sectional curvature in homogeneous form. A within derivative
allows one-sided endpoints of the flow interval. -/
def estimate : Prop :=
  ∀ {M N : Manifold} (g : RiemannianMetric M) (h : RiemannianMetric N)
    (K : ℝ), (∀ x v, -K * g.g x v v ≤ ricci g x v v) →
    (∀ y v w, rm h y v w w v ≤ 0) →
    ∀ (I : Set ℝ) (F : ℝ → M → N), I.OrdConnected → heatFlow g h I F →
    ∀ t ∈ I, ∀ x : M, ∃ r : ℝ,
      HasDerivWithinAt (fun s => energyDensity g h (F s) x) r I t ∧
      r - laplacian g (energyDensity g h (F t)) x ≤ 2 * K * energyDensity g h (F t) x

end Specs.IndexGeometry.GEO12.Bochner

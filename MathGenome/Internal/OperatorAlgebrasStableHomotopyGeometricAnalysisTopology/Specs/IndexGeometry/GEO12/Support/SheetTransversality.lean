import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphPeak

open Filter Metric Topology
open scoped ContDiff
namespace IndexGeometry.GEO12.SheetTransversality
open Geometry GraphPeak

def DiskAt {N : Manifold} {h : RiemannianMetric N}
    (e : OpenPartialHomeomorph Space N) (t : Sheet h) (y : Space)
    (A : Space ≃L[ℝ] Space) (δ : ℝ) (C : ℕ → ℝ) : Prop :=
  ∃ (u : Plane → ℝ) (q : Plane → t.S),
    ContDiffOn ℝ ∞ u (ball 0 δ) ∧ u 0 = 0 ∧ fderiv ℝ u 0 = 0 ∧
    (∀ z ∈ ball 0 δ, ‖fderiv ℝ u z‖ ≤ 1/10 ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k u z‖ ≤ C k) ∧
    ContinuousOn q (ball 0 δ) ∧ IsOpen (q '' ball 0 δ) ∧
    ∀ z ∈ ball 0 δ, y + A (z,u z) ∈ e.source ∧ t.f (q z) = e (y + A (z,u z))

def transversality : Prop :=
  ∀ {N : Manifold} {h : RiemannianMetric N} (e : OpenPartialHomeomorph Space N)
    (t : ℕ → Sheet h) (y y' : ℕ → Space) (A A' : ℕ → Space ≃L[ℝ] Space)
    (L L' : Space ≃L[ℝ] Space) (δ δ' : ℝ) (C C' : ℕ → ℝ),
    0 < δ → 0 < δ' → Tendsto y atTop (𝓝 0) → Tendsto y' atTop (𝓝 0) →
    Tendsto (fun n => (A n).toContinuousLinearMap) atTop (𝓝 L.toContinuousLinearMap) →
    Tendsto (fun n => (A n).symm.toContinuousLinearMap) atTop (𝓝 L.symm.toContinuousLinearMap) →
    Tendsto (fun n => (A' n).toContinuousLinearMap) atTop (𝓝 L'.toContinuousLinearMap) →
    Tendsto (fun n => (A' n).symm.toContinuousLinearMap) atTop (𝓝 L'.symm.toContinuousLinearMap) →
    (∀ᶠ n in atTop, DiskAt e (t n) (y n) (A n) δ C) →
    (∀ᶠ n in atTop, DiskAt e (t n) (y' n) (A' n) δ' C') →
    ∀ w : Plane, (L.symm (L' (w,0))).2 = 0

end IndexGeometry.GEO12.SheetTransversality

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeIdentities
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_02

noncomputable section
namespace Specs.IndexGeometry.GEO12.Yamabe
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe _root_.IndexGeometry.GEO12.Heat.C03_02
open Set

def curvatureBounds : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M] (P : ChartPartition M) (I : Set ℝ)
    (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M) (u : ℝ → M → ℝ),
    flow P I g₀ g → factor I g₀ g u →
    let m := min 0 (sInf (range (scalar g₀)))
    ∀ t ∈ I, m ≤ r P (g t) ∧ r P (g t) ≤ r P g₀ ∧
      ∀ x, m ≤ scalar (g t) x ∧ u t x ≤ Real.exp (c M.dim * (r P g₀ - m) * t)

/-- The heat integral on a dilation of [1,2] gives a positive kernel.
The inverse estimate is in operator order on smooth nonnegative data
of the form f = (-a Δ + C)v, allowing a singular Green kernel. -/
def inverseBound : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M], Closed M → 3 ≤ M.dim →
    ∀ (P : ChartPartition M) (G : RiemannianMetric M) (C : ℝ), 0 < C →
    ∃ (μ : Heat.Volume G) (K : ScalarKernel M) (T k : ℝ),
      Fundamental μ K ∧ 0 < T ∧ 0 < k ∧
      (∀ x y, k ≤ ∫ s in Icc (1:ℝ) 2,
        T * Real.exp (-C * (T*s)) * K (a M.dim * (T*s)) x y) ∧
      ∀ v : M → ℝ, ScalarOn M univ v →
        let f := fun x => -a M.dim * laplacian G v x + C * v x
        (∀ x, 0 ≤ f x) → ∀ x,
          let W := ∫ s in Icc (1:ℝ) 2, T * Real.exp (-C * (T*s)) * evolve μ K f (a M.dim * (T*s)) x
          k * integral P G f ≤ W ∧ W ≤ v x

def positiveBound : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M] (P : ChartPartition M) (I : Set ℝ)
    (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M) (u : ℝ → M → ℝ),
    flow P I g₀ g → factor I g₀ g u → ∀ S : ℝ, 0 ≤ S →
    let m := min 0 (sInf (range (scalar g₀)))
    let U := Real.exp (c M.dim * (r P g₀ - m) * S)
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      (∀ x, scalar g₀ x + |m| * U ^ (p M.dim - 1) ≤ C) ∧
      0 < k * C * U ^ (1 - q M.dim) * volume P g₀ ∧
      ∀ t ∈ I, t ≤ S → ∀ x, u t x ≤ U ∧
        k * C * U ^ (1 - q M.dim) * volume P g₀ ≤ k * C * integral P g₀ (u t) ∧
        k * C * integral P g₀ (u t) ≤ u t x
end Specs.IndexGeometry.GEO12.Yamabe

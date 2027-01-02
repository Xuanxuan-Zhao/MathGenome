import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRadial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeIdentities

noncomputable section
open Filter MeasureTheory
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MaximalFlowData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
namespace IndexGeometry.GEO12.Yamabe
open Geometry Atlas
variable {M : Manifold}

/-- Boundaryless presentation of the same reference metric as in Geodesics.boundaryless. -/
structure NormalData (g₀ : RiemannianMetric M) where
  S : SmoothManifold M.dim .euclidean M
  m : P202.MetricData.RiemannianMetric S
  C : Connection (tangentBundle S)
  F : CurveFamily (Phase S)
  e : ∀ x, SmoothManifolds.TangentData.TangentSpace S x ≃ₗ[ℝ]
    SmoothManifolds.TangentData.TangentSpace M.presentation x
  forward : IsSmoothMap M.presentation S id
  backward : IsSmoothMap S M.presentation id
  differential : ∀ x, SmoothManifolds.DifferentialData.IsDifferential S M.presentation id x
    (e x).toLinearMap
  metric : ∀ x v w, P202.MetricData.pairing m x v w =
    g₀.g x ((tangentEquiv M x).symm (e x v)) ((tangentEquiv M x).symm (e x w))
  levi : IsLeviCivita m C
  maximal : P202.GeodesicData.IsMaximalFamily S C F

def scale (n : ℕ) (U : ℝ) := U ^ (-2 / ((n : ℝ) - 2) : ℝ)

structure Slices (P : ChartPartition M) (g₀ : RiemannianMetric M) where
  I : ℕ → Set ℝ
  g : ℕ → ℝ → RiemannianMetric M
  u : ℕ → ℝ → M → ℝ
  normalized : ∀ j, flow P (I j) g₀ (g j)
  factors : ∀ j, factor (I j) g₀ (g j) (u j)
  t : ℕ → ℝ
  time : ∀ j, t j ∈ I j
  x : ℕ → M
  maximum : ∀ j z, u j (t j) z ≤ u j (t j) (x j)
  divergent : Tendsto (fun j => u j (t j) (x j)) atTop atTop
  normal : NormalData g₀
  frame : ∀ j, SmoothManifolds.TangentData.TangentSpace normal.S (x j) ≃ₗ[ℝ] Euclidean M.dim
  orthonormal : ∀ j, IsOrthonormalCoordinates normal.m (x j) (frame j)

namespace Slices
variable {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
def U (j : ℕ) := s.u j (s.t j) (s.x j)
def point (j : ℕ) (y : Flat M.dim) : M :=
  fiberExponential s.normal.F (s.x j) ((s.frame j).symm ((scale M.dim (s.U j)) • y.ofLp))
def v (j : ℕ) (y : Flat M.dim) := (s.U j)⁻¹ * s.u j (s.t j) (s.point j y)
def R (j : ℕ) (y : Flat M.dim) := scalar (s.g j (s.t j)) (s.point j y)
end Slices

variable {n : ℕ}
def curvatureLimit (R : ℕ → Flat n → ℝ) (r β : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∀ y ∈ Metric.closedBall (0 : Flat n) b, |R j y - r| ≤ ε ∧
    ∀ z ∈ Metric.closedBall (0 : Flat n) b, |R j y - R j z| ≤ ε * dist y z ^ β

def localC2 (f : ℕ → Flat n → ℝ) (w : Flat n → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b →
    (∀ᶠ j in atTop, ContDiffOn ℝ 2 (f j) (Metric.closedBall 0 b)) ∧
    ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j))
      (iteratedFDeriv ℝ k w) atTop (Metric.closedBall 0 b)

def concentration : Prop :=
  ∀ (M : Manifold) (P : ChartPartition M) (g₀ : RiemannianMetric M)
    (s : Slices P g₀) (r β : ℝ), 0 < r → 0 < β → β < 1 → curvatureLimit s.R r β →
    ∃ (φ : ℕ → ℕ) (w : Flat M.dim → ℝ), StrictMono φ ∧ localC2 (s.v ∘ φ) w ∧
      ContDiff ℝ 2 w ∧ w 0 = 1 ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
      (∀ y, -a M.dim * flatLap w y = r * w y ^ p M.dim) ∧
      Integrable (fun y => w y ^ q M.dim) ∧ (∫ y, w y ^ q M.dim) ≤ volume P g₀
end IndexGeometry.GEO12.Yamabe

namespace Specs.IndexGeometry.GEO12.Yamabe
def rescalingType : Prop :=
  _root_.IndexGeometry.GEO12.Yamabe.concentration ∧ radialClassificationType
end Specs.IndexGeometry.GEO12.Yamabe

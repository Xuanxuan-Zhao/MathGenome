import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_01

noncomputable section
open scoped Matrix Manifold
namespace IndexGeometry.GEO12.YM
open Gauge Geometry
variable {M : Manifold} {r : ℕ} (g : RiemannianMetric M)
  (A : Form M r 1) (F : Form M r 2)

def first (x : M) (u v w : Tangent M x) : Mat r :=
  let Y := extend x v
  let Z := extend x w
  let b := F x ![v,w]
  let a := part A x u
  diff (fun y => F y ![Y y,Z y]) x u + a*b - b*a -
    F x ![leviCivita g Y x u,w] - F x ![v,leviCivita g Z x u]

def second (x : M) (t u v w : Tangent M x) : Mat r :=
  let X := extend x u
  let Y := extend x v
  let Z := extend x w
  let b := first g A F x u v w
  let a := part A x t
  diff (fun y => first g A F y (X y) (Y y) (Z y)) x t + a*b - b*a -
    first g A F x (leviCivita g X x t) v w -
    first g A F x u (leviCivita g Y x t) w -
    first g A F x u v (leviCivita g Z x t)

def rough (x : M) (v w : Tangent M x) : Mat r :=
  -∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    second g A F x (basis x i) (basis x j) v w

def twoNorm (G : StructureGroup r) (x : M)
    (B : Tangent M x → Tangent M x → Mat r) :=
  Real.sqrt (traceMetric g x (fun u v =>
    traceMetric g x fun w z => G.inner (B u w) (B v z)) / 2)

def rmNorm (x : M) :=
  Real.sqrt (traceMetric g x fun a b => traceMetric g x fun c d =>
    traceMetric g x fun e f => traceMetric g x fun u v =>
      rm g x a c e u * rm g x b d f v)

def size (G : StructureGroup r) (x : M) :=
  Real.sqrt (formPair g (fun a b => G.inner a b) F F x)

def regularize (f : M → ℝ) (δ : ℝ) (x : M) := Real.sqrt (f x ^ 2 + δ ^ 2)

/-- Distributional inequality with both derivatives on the test function. -/
def weak (U : Set M) (f b : M → ℝ) :=
  ∀ (P : ChartPartition M) (φ : M → ℝ), ScalarOn M Set.univ φ →
    HasCompactSupport φ → tsupport φ ⊆ U → (∀ x, 0 ≤ φ x) →
    integral g P (fun x => f x * (-laplacian g φ x)) ≤
      integral g P (fun x => b x * φ x)
end IndexGeometry.GEO12.YM

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.YM

/-- Local in a gauge on any open interior domain, uniformly in the metric. -/
def curvatureInequality : Prop :=
  ∀ {r : ℕ} (G : StructureGroup r), ∃ C : ℝ, 0 < C ∧
    ∀ {M : Manifold}, M.dim = 4 → ∀ (g : RiemannianMetric M) (U : Set M),
    IsOpen U → Disjoint U (M.model.boundary M) →
    ∀ A : Form M r 1, SmoothOnForm U A →
    (∀ x ∈ U, ∀ v, part A x v ∈ G.lie) → YangMillsOn U g A →
    ∀ F : Form M r 2, Curvature U A F →
    let f := size g F G
    let b := fun x => C * (rmNorm g x + f x) * f x
    (∀ x ∈ U, twoNorm g G x (rough g A F x) ≤ C * (rmNorm g x * f x + f x ^ 2)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ x ∈ U, -laplacian g (regularize f δ) x ≤ b x) ∧
    weak g U f b
end Specs.IndexGeometry.GEO12

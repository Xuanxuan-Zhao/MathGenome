import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BubbleBase

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.BubbleScale
open HarmonicDisk Geometry BubbleBase
variable {N : Manifold} (h : RiemannianMetric N)

def zoom (u : Plane → N) (c : Plane) (r : ℝ) (z : Plane) := u (c + r • z)

/-- Local input in a conformal disk. Only concentric continuity disks are needed. -/
def Parent (u : ℕ → Plane → N) (x : Plane) (R : ℝ) (B : ℝ≥0∞)
    (μ : Measure Plane) : Prop :=
  0 < R ∧ B ≠ ⊤ ∧ μ univ ≤ B ∧
  (∀ᶠ j in atTop, FlatHarmonic h (u j) (ball x R) ∧ mass h (u j) (ball x R) ≤ B) ∧
  ∀ t ∈ Ioo 0 R, μ (frontier (ball x t)) = 0 →
    Tendsto (fun j => mass h (u j) (ball x t)) atTop (𝓝 (μ (ball x t)))

structure Scales (u : ℕ → Plane → N) (x : Plane) (R α δ : ℝ)
    (ρ r : ℕ → ℝ) (c : ℕ → Plane) : Prop where
  pos : ∀ j, 0 < ρ j ∧ 2 * ρ j < R ∧ 0 < r j ∧ r j < ρ j / 2
  center : ∀ j, c j ∈ closedBall x (ρ j / 2)
  exact_mass : ∀ j, mass h (u j) (ball (c j) (r j)) = ENNReal.ofReal (α - δ)
  least : ∀ j y, y ∈ closedBall x (ρ j / 2) → ∀ t < r j,
    mass h (u j) (ball y t) < ENNReal.ofReal (α - δ)
  decreasing : StrictAnti ρ
  shrink : Tendsto ρ atTop (𝓝 0)
  slow : ∀ L : ℝ, 0 < L →
    Tendsto (fun j => mass h (u j) (ball x (L * ρ j))) atTop (𝓝 (ENNReal.ofReal α))
  collar : ∀ a b : ℝ, 0 < a → a < b →
    Tendsto (fun j => mass h (u j) (ball x (b * ρ j) \ ball x (a * ρ j))) atTop (𝓝 0)
  small : Tendsto (fun j => r j / ρ j) atTop (𝓝 0)
  near : Tendsto (fun j => dist (c j) x / ρ j) atTop (𝓝 0)

structure Child (w : ℕ → Plane → N) (ε α δ : ℝ) (B : ℝ≥0∞)
    (v : Plane → N) (S : Set Plane) (ν : Measure Plane) : Prop where
  sphere : Sphere h v
  finite_energy : mass h v univ ≤ B
  smooth : SmoothLimit Sᶜ w v
  finite : S.Finite
  bound : ν univ ≤ B
  atoms : S = {z | ENNReal.ofReal ε ≤ ν {z}}
  weak : ∀ U, MeasurableSet U → IsCompact (closure U) → ν (frontier U) = 0 →
    Tendsto (fun j => mass h (w j) U) atTop (𝓝 (ν U))
  diffuse : ∀ U, MeasurableSet U → Disjoint U S → ν U = mass h v U
  drop : ∀ z, ν {z} ≤ ENNReal.ofReal (α - δ)
  exterior : ν (closedBall 0 1)ᶜ ≤ ENNReal.ofReal δ
  outside : ∀ z, 1 < ‖z‖ → ν {z} = 0

def extraction : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N)
    (ε δ : ℝ), PlaneCase h ε → 0 < δ → δ < ε / 4 →
    ∀ (u : ℕ → Plane → N) x R B μ, Parent h u x R B μ →
    ∀ α : ℝ, ε ≤ α → μ {x} = ENNReal.ofReal α →
    ∃ (φ : ℕ → ℕ) (ρ r : ℕ → ℝ) (c : ℕ → Plane) (v : Plane → N) (S : Set Plane) (ν : Measure Plane), StrictMono φ ∧
      Scales h (u ∘ φ) x R α δ ρ r c ∧
      Child h (fun j => zoom (u (φ j)) (c j) (r j)) ε α δ B v S ν

end IndexGeometry.GEO12.BubbleScale

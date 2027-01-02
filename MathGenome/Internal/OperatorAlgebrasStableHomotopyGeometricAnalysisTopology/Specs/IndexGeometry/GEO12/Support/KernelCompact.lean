import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.KernelCompact
open RicciFlow Geometry
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} {g : ℝ → RiemannianMetric M}

def test (V : ∀ t, Volume (g t)) (u : ℝ → M → ℝ) (φ : M → ℝ) (t : ℝ) :=
  ∫ x, φ x * u t x ∂(V t).measure.μ

/-- Nonnegative fundamental solutions, before strict positivity and estimates. -/
def Kernel (V : ∀ t, Volume (g t)) (a b : ℝ) (q : M) (u : ℝ → M → ℝ) : Prop :=
  ConjugateHeat g (Ico a b) u ∧
  (∀ t ∈ Ico a b, (∀ x, 0 ≤ u t x) ∧ (∫ x, u t x ∂(V t).measure.μ) = 1) ∧
  ∀ φ : M → ℝ, ScalarOn M univ φ → Tendsto (test V u φ) (𝓝[<] b) (𝓝 (φ q))

def Estimates (V : ∀ t, Volume (g t)) (a b : ℝ) (q : M) (u : ℝ → M → ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t ∈ Ico a b, b-t ≤ δ →
    (∀ x, u t x ≤ C * (b-t)^(-(M.dim : ℝ)/2)) ∧
    (∫⁻ x, distance (g b) q x ^ 2 * ENNReal.ofReal (u t x) ∂(V t).measure.μ) ≤
      ENNReal.ofReal (C * (b-t))

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  Nonempty (∀ t, Volume (g t)) ∧
  ∀ (V : ∀ t, Volume (g t)) (q : M), ∃ u : ℝ → M → ℝ,
    Kernel V a b q u ∧
    (∀ t ∈ Ico a b, Normalized (V t) (u t)) ∧
    (∀ v, Kernel V a b q v → EqOn v u (Ico a b)) ∧
    (∀ φ : M → ℝ, ScalarOn M univ φ → ∀ t ∈ Ico a b,
      HasDerivWithinAt (test V u φ) (-test V u (laplacian (g t) φ) t) (Ico a b) t) ∧
    Estimates V a b q u

end IndexGeometry.GEO12.KernelCompact

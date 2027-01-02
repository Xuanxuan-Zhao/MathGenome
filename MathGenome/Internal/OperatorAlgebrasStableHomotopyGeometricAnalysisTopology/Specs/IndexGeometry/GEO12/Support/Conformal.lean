import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.Conformal
open Geometry

def p (n : ℕ) : ℝ := 2 * n / (n - 2 : ℝ)
def a (n : ℕ) : ℝ := 4 * (n - 1 : ℝ) / (n - 2 : ℝ)
def scale (n : ℕ) (t : ℝ) := t ^ (4 / (n - 2 : ℝ))

variable {M : Manifold} (g h : RiemannianMetric M)
def Change (v : M → ℝ) : Prop :=
  ∀ x y z, h.g x y z = scale M.dim (v x) * g.g x y z

local instance (M : Manifold) : MeasurableSpace M := borel M

def Volume (μ : Measure M) : Prop :=
  ∃ D : PositiveDensity M, D.value = volumeDensity g ∧
    ∃ ν : Sobolev.DensityMeasure D, ν.μ = μ

/-- H¹ representatives with distributional gradient G. -/
def H1 (μ : Measure M) (u : M → ℝ) (G : TangentField M) : Prop :=
  MemLp u 2 μ ∧ Integrable (fun x => g.g x (G x) (G x)) μ ∧
  ∀ X : TangentField M, VectorFieldOn M Set.univ X →
    Integrable (fun x => g.g x (G x) (X x)) μ ∧
    (∫ x, g.g x (G x) (X x) ∂μ) = -(∫ x, u x * divergence g X x ∂μ)

def quotient (μ : Measure M) (u : M → ℝ) (G : TangentField M) :=
  (∫ x, a M.dim * g.g x (G x) (G x) + scalar g x * u x ^ 2 ∂μ) /
  (∫ x, |u x| ^ p M.dim ∂μ) ^ (2 / p M.dim)

abbrev E (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def omega (x : E n) := 2 / (1 + x ⬝ᵥ x)
def bubble (x : E n) := omega x ^ (((n : ℝ) - 2) / 2)
def inverseStereo (x : E n) : E n × ℝ := (omega x • x, 1 - omega x)
def ambient (x y : E n × ℝ) := x.1 ⬝ᵥ y.1 + x.2 * y.2

def CompactH1 (w : E n → ℝ) (G : E n → E n) : Prop :=
  HasCompactSupport w ∧ MemLp w 2 volume ∧
  ∀ i, MemLp (fun x => G x i) 2 volume ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, G x i * φ x) = -(∫ x, w x * fderiv ℝ φ x (Pi.single i 1))

/-- Quotient in the stereographic chart of the unit sphere. D is the
coordinate differential, identified with its Euclidean dual. -/
def roundQuotient (u : E n → ℝ) (D : E n → E n) :=
  (∫ x, (a n * (D x ⬝ᵥ D x) / omega x ^ 2 +
    (n : ℝ) * (n - 1 : ℝ) * u x ^ 2) * omega x ^ n) /
  (∫ x, |u x| ^ p n * omega x ^ n) ^ (2 / p n)

end IndexGeometry.GEO12.Conformal

namespace Specs.IndexGeometry.GEO12.Conformal
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Conformal
local instance (M : Manifold) : MeasurableSpace M := borel M

def connection : Prop :=
  ∀ (M : Manifold) (g h : RiemannianMetric M) (f : M → ℝ),
    ScalarOn M Set.univ f →
    (∀ x y z, h.g x y z = Real.exp (2 * f x) * g.g x y z) →
    ∀ U, IsOpen U → ∀ X Y, VectorFieldOn M U X → VectorFieldOn M U Y →
    ∀ x ∈ U, nabla h X Y x = nabla g X Y x + d f x (X x) • Y x +
      d f x (Y x) • X x - g.g x (X x) (Y x) • gradient g f x

def density : Prop :=
  ∀ (M : Manifold), 3 ≤ M.dim → ∀ (g h : RiemannianMetric M) (v : M → ℝ),
    ScalarOn M Set.univ v → (∀ x, 0 < v x) → Change g h v →
    ∀ x b, volumeDensity h x b = v x ^ p M.dim * volumeDensity g x b

def curvature : Prop :=
  ∀ (M : Manifold), 3 ≤ M.dim → ∀ (g h : RiemannianMetric M) (v : M → ℝ),
    ScalarOn M Set.univ v → (∀ x, 0 < v x) → Change g h v →
    ∀ x, scalar h x * v x ^ (p M.dim - 1) =
      -a M.dim * laplacian g v x + scalar g x * v x

def invariance : Prop :=
  ∀ (M : Manifold), Closed M → 3 ≤ M.dim →
    ∀ (g h : RiemannianMetric M) (v : M → ℝ),
    ScalarOn M Set.univ v → (∀ x, 0 < v x) → Change g h v →
    ∀ μ ν, Volume g μ → Volume h ν →
    ∀ u G, H1 h ν u G → ¬ (u =ᵐ[ν] 0) →
    let F : TangentField M := fun x =>
      (v x * scale M.dim (v x)) • G x + u x • gradient g v x
    H1 g μ (u * v) F ∧ ¬ (u * v =ᵐ[μ] 0) ∧
      quotient h ν u G = quotient g μ (u * v) F

def stereographic : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ x : E n, ambient (inverseStereo x) (inverseStereo x) = 1 ∧
      ∀ y z, ambient (fderiv ℝ inverseStereo x y) (fderiv ℝ inverseStereo x z) =
        omega x ^ 2 * (y ⬝ᵥ z)) ∧
    ∀ (w : E n → ℝ) G, CompactH1 w G → ¬ (w =ᵐ[volume] 0) →
    let u := w / bubble
    let D := fun x => (bubble x)⁻¹ • (G x - u x •
      (fun i => fderiv ℝ bubble x (Pi.single i 1) : E n))
    CompactH1 u D ∧ roundQuotient u D =
      (∫ x, a n * (G x ⬝ᵥ G x)) / (∫ x, |w x| ^ p n) ^ (2 / p n)
end Specs.IndexGeometry.GEO12.Conformal

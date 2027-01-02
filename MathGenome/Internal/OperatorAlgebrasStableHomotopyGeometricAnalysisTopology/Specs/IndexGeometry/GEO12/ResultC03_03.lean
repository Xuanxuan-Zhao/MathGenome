import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial
open Geometry Sobolev
variable {M : Manifold} {E : SmoothBundle M ℂ}

def radius (g : RiemannianMetric M) (y : M) (v : X M) : ℝ :=
  Real.sqrt (g.g y v v)

/-- Exponential diffeomorphisms on a common larger ball witness the
strict inequality with the injectivity radius. -/
structure Normal (g : RiemannianMetric M) (r₀ : ℝ) where
  pos : 0 < r₀
  R : ℝ
  lt : r₀ < R
  e : M → OpenPartialHomeomorph (X M) M
  source : ∀ y, (e y).source = {v | radius g y v < R}
  exp : ∀ y v, v ∈ (e y).source → expGraph g y v (e y v)
  smooth : ∀ y, ContMDiffOn 𝓘(ℝ, X M) M.model ∞ (e y) (e y).source
  inverse : ∀ y, ContMDiffOn M.model 𝓘(ℝ, X M) ∞ (e y).symm (e y).target

abbrev Coeff (E : SmoothBundle M ℂ) := ∀ x y : M, E.fiber y →ₗ[ℂ] E.fiber x

variable (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀)

def tube (x y : M) : Prop :=
  x ∈ (N.e y).target ∧ radius A.g y ((N.e y).symm x) < r₀

def smoothCoeff (u : Coeff E) : Prop :=
  ∀ a b i j, ContDiffOn ℝ ∞ (fun p : X M × X M => entry (fun _ => u) a b i j (1,p))
    {p | p.1 ∈ domain E a univ ∧ p.2 ∈ domain E b univ ∧
      tube A N ((chart a).symm p.1) ((chart b).symm p.2)}

def jac (y : M) (v : X M) (b : Frame M y) : ℝ :=
  let d := mfderiv 𝓘(ℝ, X M) M.model (N.e y) v
  Real.sqrt (Matrix.det (Matrix.of fun i j => A.g.g (N.e y v) (d (b i)) (d (b j))))

def leading (u : Coeff E) : Prop :=
  (∀ y, u y y = LinearMap.id) ∧
  ∀ y v, radius A.g y v < r₀ →
    let c := fun t : ℝ => N.e y (t • v)
    ∃ (h : c 0 = y) (k : c 1 = N.e y v)
      (τ : E.fiber y ≃ₗ[ℂ] E.fiber (N.e y v)),
      (∀ w : E.fiber y, parallelTransport A.D c 0 1 (h.symm ▸ w) (k.symm ▸ τ w)) ∧
      ∀ b, orthonormal A.g y b →
        u (N.e y v) y = ((Real.sqrt (jac A N y v b))⁻¹ : ℂ) • τ.toLinearMap

def cutoff (r₀ : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1) ∧ tsupport χ ⊆ Iio r₀

open scoped Classical in
def kernel (χ : ℝ → ℝ) (m : ℕ) (u : ℕ → Coeff E) : Kernel E :=
  fun t x y => if tube A N x y then
    let r := radius A.g y ((N.e y).symm x)
    ((χ r * (4 * Real.pi * t) ^ (-(M.dim : ℝ) / 2) *
      Real.exp (-(r^2) / (4*t)) : ℝ) : ℂ) •
      ∑ j ∈ Finset.range (m+1), (t : ℂ)^j • u j x y
  else 0

def size (x : M) (v : E.fiber x) := Real.sqrt (A.h.h x v v).re

def initial (μ : Volume A.g) (H : Kernel E) : Prop :=
  ∀ f : Field E, (∀ a, ContinuousOn (fun x => E.coord a x (f x)) (E.patch a)) →
    ∃ F : ℝ → Field E, (∀ t, 0 < t → Acts A μ H t f (F t)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
        size A x (F t x - f x) < ε

def residual (m : ℕ) (H : Kernel E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y (w : E.fiber y),
    ∃ d : E.fiber x,
      (∀ i, HasDerivAt (fun s => E.coord x x (H s x y w) i) (E.coord x x d i) t) ∧
      size A x (d + L A (fun z => H t z y w) x) ≤
        C * t ^ ((m : ℝ) - (M.dim : ℝ)/2) * size A y w

def statement : Prop :=
  ∀ {B : Manifold} {F : SmoothBundle B ℂ} (D : Data F) (μ : Volume D.g)
    {r : ℝ} (P : Normal D.g r) (m : ℕ),
    ∃ (χ : ℝ → ℝ) (u : ℕ → Coeff F), cutoff r χ ∧
      (∀ j ≤ m, smoothCoeff D P (u j)) ∧ leading D P (u 0) ∧
      SmoothKernel (kernel D P χ m u) ∧ initial D μ (kernel D P χ m u) ∧
      residual D m (kernel D P χ m u)
end IndexGeometry.GEO12.Heat.Radial

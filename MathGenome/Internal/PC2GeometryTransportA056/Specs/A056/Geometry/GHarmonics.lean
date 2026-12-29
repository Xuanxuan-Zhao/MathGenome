import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMotions
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace Topology
namespace A056.Geometry

/- The definitions are uniform in the ambient dimension. The inversion
statement uses them for n ≥ 2. -/
variable {n : ℕ}

def SphereSmooth (f : UnitSphere n → ℝ) : Prop :=
  ∀ u : UnitSphere n, ∃ F : E n → ℝ, ∃ U : Set (E n),
    IsOpen U ∧ u.val ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ v : UnitSphere n, v.val ∈ U → F v.val = f v

def SphereEven (f : UnitSphere n → ℝ) : Prop :=
  ∀ u, f (-u) = f u

def cosineTransform (f : UnitSphere n → ℝ) (u : UnitSphere n) : ℝ :=
  ∫ v : UnitSphere n, |⟪u.val, v.val⟫_ℝ| * f v ∂σ n

def polynomialLaplacian (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (MvPolynomial.pderiv i).toLinearMap.comp
    (MvPolynomial.pderiv i).toLinearMap

def restrictPolynomial (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (UnitSphere n → ℝ) :=
  LinearMap.pi fun u => (MvPolynomial.aeval (fun i : Fin n => u.val i)).toLinearMap

def sphericalHarmonics (n l : ℕ) : Submodule ℝ (UnitSphere n → ℝ) :=
  (MvPolynomial.homogeneousSubmodule (Fin n) ℝ l ⊓
    LinearMap.ker (polynomialLaplacian n)).map (restrictPolynomial n)

/-- Graph of the surface L² projection, retaining the pointwise harmonic representative. -/
def IsHarmonicProjection (l : ℕ) (f Y : UnitSphere n → ℝ) : Prop :=
  MemLp f 2 (σ n) ∧ Y ∈ sphericalHarmonics n l ∧ MemLp Y 2 (σ n) ∧
    ∀ Z ∈ sphericalHarmonics n l, (∫ u, (f u - Y u) * Z u ∂σ n) = 0

/-- The value at the origin plays no role in differentiation at unit vectors. -/
def sphereRadialExtension (f : UnitSphere n → ℝ) (x : E n) : ℝ := by
  classical
  exact if hx : x = 0 then 0 else
    f ⟨‖x‖⁻¹ • x, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

def rotationDerivative (i j : Fin n) (f : UnitSphere n → ℝ) (u : UnitSphere n) : ℝ :=
  let D := fderiv ℝ (sphereRadialExtension f) u.val
  u.val i * D (EuclideanSpace.single j 1) - u.val j * D (EuclideanSpace.single i 1)

def sphereLaplacian (f : UnitSphere n → ℝ) (u : UnitSphere n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, rotationDerivative i j (rotationDerivative i j f) u

namespace GHarmonicsSpec

def SphereSmoothType := ∀ {n : ℕ}, (UnitSphere n → ℝ) → Prop
def SphereEvenType := ∀ {n : ℕ}, (UnitSphere n → ℝ) → Prop
def cosineTransformType := ∀ {n : ℕ}, (UnitSphere n → ℝ) → (UnitSphere n → ℝ)
def polynomialLaplacianType := (n : ℕ) → MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ
def restrictPolynomialType := (n : ℕ) → MvPolynomial (Fin n) ℝ →ₗ[ℝ] (UnitSphere n → ℝ)
def sphericalHarmonicsType := (n : ℕ) → ℕ → Submodule ℝ (UnitSphere n → ℝ)
def IsHarmonicProjectionType := ∀ {n : ℕ}, ℕ → (UnitSphere n → ℝ) → (UnitSphere n → ℝ) → Prop
def sphereRadialExtensionType := ∀ {n : ℕ}, (UnitSphere n → ℝ) → E n → ℝ
def rotationDerivativeType := ∀ {n : ℕ}, Fin n → Fin n → (UnitSphere n → ℝ) → (UnitSphere n → ℝ)
def sphereLaplacianType := ∀ {n : ℕ}, (UnitSphere n → ℝ) → (UnitSphere n → ℝ)

end GHarmonicsSpec
end A056.Geometry

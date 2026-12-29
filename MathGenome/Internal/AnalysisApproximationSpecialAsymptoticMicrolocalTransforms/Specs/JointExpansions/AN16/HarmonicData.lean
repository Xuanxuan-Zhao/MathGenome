import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarVolume
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section
open MeasureTheory JointExpansions.AN19 MvPolynomial
namespace JointExpansions.AN16

def sphereAreaProb : Measure (Direction 3) :=
  ENNReal.ofReal (4 * Real.pi)⁻¹ • surfaceMeasure 3

abbrev Poly3 := MvPolynomial (Fin 3) ℂ

/-- Formal Euclidean Laplacian in the three real coordinates. -/
def polyLaplacian : Poly3 →ₗ[ℂ] Poly3 :=
  ∑ i : Fin 3, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

def harmonicPolys (l : ℕ) : Submodule ℂ Poly3 :=
  homogeneousSubmodule (Fin 3) ℂ l ⊓ LinearMap.ker polyLaplacian

def sphereRestriction : Poly3 →ₗ[ℂ] (Direction 3 → ℂ) :=
  LinearMap.pi fun x : Direction 3 =>
    (aeval (fun i : Fin 3 => (x.val i : ℂ))).toLinearMap

/-- Pointwise spherical harmonics, including constants in degree zero. -/
def sphericalHarmonics (l : ℕ) : Submodule ℂ (Direction 3 → ℂ) :=
  (harmonicPolys l).map sphereRestriction

/-- Unit-speed great circle with initial velocity v. -/
def unitGreatCircle (x : Direction 3) (v : perp x) (hv : ‖v‖ = 1) (t : ℝ) :
    Direction 3 :=
  ⟨Real.cos t • x.val + Real.sin t • v.val, by
    have h : inner ℝ x.val v.val = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
    have hv' : ‖v.val‖ = 1 := hv
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h,
      norm_smul, norm_smul, hv', mem_sphere_zero_iff_norm.mp x.property,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    simp⟩

/-- Trace of the round Hessian in an orthonormal tangent basis. -/
def sphereLaplacian (f : Direction 3 → ℂ) (x : Direction 3) : ℂ :=
  let b := stdOrthonormalBasis ℝ (perp x)
  ∑ i, iteratedDeriv 2 (fun t : ℝ => f (unitGreatCircle x (b i) (b.orthonormal.1 i) t)) 0

def rotationField (j : Fin 3) (x : Direction 3) : E 3 :=
  WithLp.toLp 2 (crossProduct (Pi.single j (1 : ℝ)) x.val)

/-- Radially constant extension off the origin. -/
def radialExtension (f : Direction 3 → ℂ) (y : E 3) : ℂ := by
  classical
  exact if h : y ≠ 0 then
    f ⟨NormedSpace.normalize y, mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize h)⟩ else 0

/-- Tangential differentiation along e_j × x via the radial extension. -/
def rotationDeriv (j : Fin 3) (f : Direction 3 → ℂ) (x : Direction 3) : ℂ :=
  fderiv ℝ (radialExtension f) x.val (rotationField j x)

namespace Expected
def sphereAreaProbType := Measure (Direction 3)
def polyLaplacianType := Poly3 →ₗ[ℂ] Poly3
def harmonicPolysType := ℕ → Submodule ℂ Poly3
def sphereRestrictionType := Poly3 →ₗ[ℂ] (Direction 3 → ℂ)
def sphericalHarmonicsType := ℕ → Submodule ℂ (Direction 3 → ℂ)
def unitGreatCircleType := (x : Direction 3) → (v : perp x) → ‖v‖ = 1 → ℝ → Direction 3
def sphereLaplacianType := (Direction 3 → ℂ) → Direction 3 → ℂ
def rotationFieldType := Fin 3 → Direction 3 → E 3
def radialExtensionType := (Direction 3 → ℂ) → E 3 → ℂ
def rotationDerivType := Fin 3 → (Direction 3 → ℂ) → Direction 3 → ℂ
end Expected
end JointExpansions.AN16

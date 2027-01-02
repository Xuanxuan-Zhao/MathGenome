import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section
open Filter Topology Matrix Complex MeasureTheory
namespace IndexGeometry.TOP08.Gauss
variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def realMat (A : Mat n) := A.map (Int.castRingHom ℝ)
def lattice (x : Fin n → ℤ) : space n := WithLp.toLp 2 fun i => (x i : ℝ)

def left (n : ℕ) (t : ℝ) : ℂ :=
  (Real.sqrt t : ℂ)^n * ∑' x : Fin n → ℤ,
    Complex.exp (-↑Real.pi * t * (‖lattice x‖ : ℂ)^2)

variable {A : Mat n} (h : (realMat A).IsHermitian)

def factor (t : ℝ) : ℂ :=
  ∏ j, ((t : ℂ) - I * h.eigenvalues j) ^ (-(1/2 : ℂ))

def spectralQ (d : Fin n → ℂ) (v : space n) : ℂ :=
  ∑ j, d j * (h.eigenvectorBasis.repr v j : ℂ)^2

def dual (t : ℝ) : ℂ :=
  (Real.sqrt t : ℂ)^n * ∑' y : Fin n → ℤ,
    Complex.exp (-↑Real.pi * spectralQ h
      (fun j => ((t : ℂ) - I * h.eigenvalues j)⁻¹) (lattice y))

/-- Eigenvalues of the scaled remainder after subtracting the inverse phase. -/
def remainder (t : ℝ) (j : Fin n) : ℂ :=
  (((t : ℂ) - I * h.eigenvalues j)⁻¹ - I / h.eigenvalues j) / t

namespace Expected
def left_limit : Prop := ∀ n, Tendsto (left n) (𝓝[>] 0) (𝓝 1)

def dual_limit : Prop :=
  ∀ {n} {A : Mat n} (h : (realMat A).IsHermitian), IsUnit A.det →
    (∀ x : Fin n → ℤ, Even (x ⬝ᵥ A *ᵥ x)) →
    Tendsto (dual h) (𝓝[>] 0) (𝓝 1)

def gaussian_bound : Prop :=
  ∀ {n} {A : Mat n} (h : (realMat A).IsHermitian), IsUnit A.det →
    (∀ j, Tendsto (fun t => remainder h t j) (𝓝[>] 0)
      (𝓝 ((h.eigenvalues j : ℂ)^2)⁻¹)) ∧
    ∃ c : ℝ, 0 < c ∧ Integrable (fun v : space n => Real.exp (-c * ‖v‖^2)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v : space n,
        ‖Complex.exp (-↑Real.pi * spectralQ h (remainder h t) v)‖ ≤ Real.exp (-c * ‖v‖^2)

def factor_limit : Prop :=
  ∀ {n} {A : Mat n} (h : (realMat A).IsHermitian), IsUnit A.det →
    Tendsto (factor h) (𝓝[>] 0)
      (𝓝 (Complex.exp (↑Real.pi * I * (signature (realMat A).toBilin' : ℂ) / 4)))
end Expected
end IndexGeometry.TOP08.Gauss

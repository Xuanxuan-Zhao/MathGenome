import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section
open scoped Real Matrix
namespace IndexGeometry.TOP08.GaussPoisson

variable {n : ℕ}

def lattice (x : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

def coeff (ε t : ℝ) : ℂ := ε - Complex.I * t

/-- In orthonormal eigenvector coordinates the inverse has diagonal entries
1 / (ε - I * λ). -/
def dual (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (A.map (Int.cast : ℤ → ℝ)).IsHermitian) (ε : ℝ) (y : Fin n → ℤ) : ℂ :=
  Complex.exp (-(π : ℂ) * ∑ i,
    (hA.eigenvectorBasis.repr (lattice y) i : ℂ) ^ 2 / coeff ε (hA.eigenvalues i))

/-- Principal square roots of the reciprocal eigenvalues. -/
def factor (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (A.map (Int.cast : ℤ → ℝ)).IsHermitian) (ε : ℝ) : ℂ :=
  ∏ i, (coeff ε (hA.eigenvalues i))⁻¹ ^ (1 / 2 : ℂ)

def primal (ε : ℝ) (x : Fin n → ℤ) : ℂ :=
  Complex.exp (-(π : ℂ) * ε * (‖lattice x‖ : ℂ) ^ 2)

def identitySpec : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : (A.map (Int.cast : ℤ → ℝ)).IsHermitian)
    (_heven : ∀ x : Fin n → ℤ, Even (x ⬝ᵥ (A *ᵥ x)))
    (ε : ℝ), 0 < ε →
    Summable (primal (n := n) ε) ∧ Summable (dual A hA ε) ∧
    (∑' x : Fin n → ℤ, primal ε x) = factor A hA ε * ∑' y, dual A hA ε y

end IndexGeometry.TOP08.GaussPoisson

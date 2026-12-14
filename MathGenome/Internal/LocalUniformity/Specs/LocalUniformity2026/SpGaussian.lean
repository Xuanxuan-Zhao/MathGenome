import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace LocalUniformity.SpGaussianSpec

open scoped RealInnerProductSpace
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Indices (d : ℕ) := Fin d → ℤ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Integer coordinates in the standard orthonormal basis. -/
def integerVector {d : ℕ} (n : Indices d) : Space d :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

/-- The lattice with the columns of the nonsingular matrix A as a basis. -/
def latticePoint {d : ℕ} (A : Mat d) (n : Indices d) : Space d :=
  A.toEuclideanLin (integerVector n)

def dualPoint {d : ℕ} (A : Mat d) (n : Indices d) : Space d :=
  latticePoint A⁻¹.transpose n

def covolume {d : ℕ} (A : Mat d) : ℝ := |A.det|

def gaussian {d : ℕ} (D : Mat d) (b : ℝ) (x : Space d) : ℝ :=
  Real.exp (-Real.pi * ‖D.toEuclideanLin x‖ ^ 2 / b ^ 2)

def theta {d : ℕ} (A D : Mat d) (b : ℝ) (x : Space d) : ℝ :=
  ∑' n : Indices d, gaussian D b (x + latticePoint A n)

def frequencySize {d : ℕ} (D : Mat d) (b : ℝ) (ξ : Space d) : ℝ :=
  b * ‖D⁻¹.toEuclideanLin ξ‖

def coefficient {d : ℕ} (A D : Mat d) (b : ℝ) (n : Indices d) : ℝ :=
  (b ^ d / (covolume A * D.det)) *
    Real.exp (-Real.pi * frequencySize D b (dualPoint A n) ^ 2)

def normalizedCoefficient {d : ℕ} (A D : Mat d) (b : ℝ) (n : Indices d) : ℝ :=
  coefficient A D b n / theta A D b 0

def dualCoordinatesStatement : Prop :=
  ∀ (d : ℕ) (A : Mat d), A.det ≠ 0 → ∀ ξ : Space d,
    (∀ n : Indices d, ∃ m : ℤ, inner ℝ ξ (latticePoint A n) = (m : ℝ)) ↔
      ∃! n : Indices d, dualPoint A n = ξ

def expansionStatement : Prop :=
  ∀ (d : ℕ) (A D : Mat d) (b : ℝ), A.det ≠ 0 → D.PosDef → 0 < b →
    ∀ x : Space d,
      Summable (fun n : Indices d => gaussian D b (x + latticePoint A n)) ∧
      Summable (fun n : Indices d =>
        ‖(coefficient A D b n : ℂ) * additivePhase (inner ℝ (dualPoint A n) x)‖) ∧
      (theta A D b x : ℂ) =
        ∑' n : Indices d, (coefficient A D b n : ℂ) * additivePhase (inner ℝ (dualPoint A n) x)

def lowerBoundStatement : Prop :=
  ∀ (d : ℕ) (A D : Mat d) (b : ℝ), A.det ≠ 0 → D.PosDef → 0 < b →
    ∀ x : Space d, gaussian D b x * theta A D b 0 ≤ theta A D b x

def normalizedStatement : Prop :=
  ∀ (d : ℕ) (A D : Mat d) (b : ℝ), A.det ≠ 0 → D.PosDef → 0 < b →
    0 < theta A D b 0 ∧
    (∀ n : Indices d, 0 ≤ normalizedCoefficient A D b n) ∧
    Summable (normalizedCoefficient A D b) ∧
    (∑' n : Indices d, normalizedCoefficient A D b n) = 1 ∧
    (∀ x : Space d, ((theta A D b x / theta A D b 0 : ℝ) : ℂ) =
      ∑' n : Indices d, (normalizedCoefficient A D b n : ℂ) *
        additivePhase (inner ℝ (dualPoint A n) x)) ∧
    ∀ R : ℝ, 0 ≤ R →
      (∑' n : Indices d,
        if R < frequencySize D b (dualPoint A n) then normalizedCoefficient A D b n else 0) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi * R ^ 2 / 2)

end
end LocalUniformity.SpGaussianSpec

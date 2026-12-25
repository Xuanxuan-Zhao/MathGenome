import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Basic.Real.Basic

namespace Specs.JointGeometry.GEO13

open MvPolynomial

abbrev CubePolynomial (n : ℕ) := MvPolynomial (Fin n) ℝ

def cubeGeneratorType := ∀ {n : ℕ}, Fin n → CubePolynomial n

noncomputable def cubeGenerator {n : ℕ} (i : Fin n) : CubePolynomial n := 1 - X i ^ 2

/-- The ambient dimension is `2 + n`. -/
def cubePolynomialType := ∀ n : ℕ, ℝ → CubePolynomial (2 + n)

noncomputable def cubePolynomial (n : ℕ) (ε : ℝ) : CubePolynomial (2 + n) :=
  cubeGenerator (Fin.castAdd n (0 : Fin 2)) *
    cubeGenerator (Fin.castAdd n (1 : Fin 2)) + C ε

/-- Keep the first two coordinates and substitute zero for every other coordinate. -/
def restrictToSquareType := ∀ n : ℕ, CubePolynomial (2 + n) →+* CubePolynomial 2

noncomputable def restrictToSquare (n : ℕ) : CubePolynomial (2 + n) →+* CubePolynomial 2 :=
  eval₂Hom C (Fin.addCases X (fun _ => 0))

def restrictCubeCertificate : Prop :=
  ∀ (n r : ℕ) (ε : ℝ) (σ₀ : CubePolynomial (2 + n)) (σ : Fin (2 + n) → CubePolynomial (2 + n)),
    σ₀ ∈ sumOfSquares _ →
    (∀ i, σ i ∈ sumOfSquares _) →
    cubePolynomial n ε = σ₀ + ∑ i, σ i * cubeGenerator i →
    σ₀.totalDegree ≤ r →
    (∀ i, (σ i * cubeGenerator i).totalDegree ≤ r) →
    let s₀ := restrictToSquare n σ₀ + ∑ j : Fin n, restrictToSquare n (σ (Fin.natAdd 2 j))
    let s₁ := restrictToSquare n (σ (Fin.castAdd n (0 : Fin 2)))
    let s₂ := restrictToSquare n (σ (Fin.castAdd n (1 : Fin 2)))
    s₀ ∈ sumOfSquares _ ∧ s₁ ∈ sumOfSquares _ ∧ s₂ ∈ sumOfSquares _ ∧
    (cubeGenerator (0 : Fin 2) * cubeGenerator (1 : Fin 2) + C ε =
      s₀ + s₁ * cubeGenerator (0 : Fin 2) + s₂ * cubeGenerator (1 : Fin 2)) ∧
    s₀.totalDegree ≤ r ∧ (s₁ * cubeGenerator (0 : Fin 2)).totalDegree ≤ r ∧
    (s₂ * cubeGenerator (1 : Fin 2)).totalDegree ≤ r ∧ 4 ≤ r

def cubePolynomial_zero_mem_preordering : Prop :=
  ∀ n : ℕ, cubePolynomial n 0 ∈ generatedPreordering cubeGenerator

def cubePolynomial_zero_not_mem_quadraticModule : Prop :=
  ∀ n : ℕ, cubePolynomial n 0 ∉ generatedQuadraticModule cubeGenerator

end Specs.JointGeometry.GEO13

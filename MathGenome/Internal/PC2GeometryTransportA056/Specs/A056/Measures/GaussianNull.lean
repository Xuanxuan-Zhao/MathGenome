import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix
namespace A056.GaussianNull

abbrev Entries (m n : ℕ) := Fin m × Fin n → ℝ

def law (m n : ℕ) : Measure (Entries m n) := Measure.pi fun _ => gaussianReal 0 1

def rotate {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (x : Entries m n) : Entries m n :=
  fun p => (U * Matrix.of (fun i j => x (i,j)) * V) p.1 p.2

namespace Spec

def lawType := (m n : ℕ) → Measure (Entries m n)
def lawValue : lawType := fun _ _ => Measure.pi fun _ => gaussianReal 0 1

def rotateType := ∀ {m n : ℕ}, Matrix (Fin m) (Fin m) ℝ → Matrix (Fin n) (Fin n) ℝ →
  Entries m n → Entries m n
def rotateValue : rotateType := fun U V x p => (U * Matrix.of (fun i j => x (i,j)) * V) p.1 p.2

def polynomial_null : Prop :=
  ∀ {ι : Type} [Fintype ι] (p : MvPolynomial ι ℝ), p ≠ 0 →
    volume {x : ι → ℝ | MvPolynomial.eval x p = 0} = 0

def density : Prop :=
  ∀ m n, law m n = volume.withDensity (fun x : Entries m n => ∏ i, gaussianPDF 0 1 (x i))

def invariant : Prop :=
  ∀ {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
    Uᵀ * U = 1 → V * Vᵀ = 1 → (law m n).map (rotate U V) = law m n

def density_invariant : Prop :=
  ∀ {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
    Uᵀ * U = 1 → V * Vᵀ = 1 → ∀ x : Entries m n,
    (∏ i, gaussianPDF 0 1 (rotate U V x i)) = ∏ i, gaussianPDF 0 1 (x i)

def block_det : Prop :=
  ∀ {m n k : ℕ} (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
    Uᵀ * U = 1 → V * Vᵀ = 1 →
    ∀ᵐ x ∂law m n, (Matrix.of (fun i j => rotate U V x (r i, c j))).det ≠ 0

end Spec
end A056.GaussianNull


import MathGenome.Internal.NumericalAnalysis.Specs.NumAnalysis206.Quadrature.OrthogonalPolynomial
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Complex.Basic

noncomputable section
open MeasureTheory Polynomial NumAnalysis206.Quadrature
namespace JointExpansions.AN13

def polyPair (ν : Measure ℝ) (f g : ℝ[X]) : ℝ :=
  ∫ x, f.eval x * g.eval x ∂ν

def monomialResidual (ν : Measure ℝ) (p : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ j ∈ Finset.range n, polyPair ν (X ^ n) (p j) • p j

structure IsOrthogonalFamily (ν : Measure ℝ) (p : ℕ → ℝ[X]) : Prop where
  degree_eq (n : ℕ) : (p n).degree = n
  positive (n : ℕ) : 0 < (p n).leadingCoeff
  orthonormal (i j : ℕ) : polyPair ν (p i) (p j) = if i = j then 1 else 0
  real_span (n : ℕ) : Submodule.span ℝ (p '' Set.Iic n) = degreeLE ℝ n
  complex_span (n : ℕ) :
    Submodule.span ℂ ((fun j => (p j).map Complex.ofRealHom) '' Set.Iic n) = degreeLE ℂ n
  gramSchmidt (n : ℕ) :
    let r := monomialResidual ν p n
    0 < polyPair ν r r ∧ p n = (Real.sqrt (polyPair ν r r))⁻¹ • r

def orthogonalFamilySpec : Prop :=
  ∀ (I : Set ℝ), IsCompact I → ∀ (μ : Measure I) [IsFiniteMeasure μ],
    μ.support.Infinite →
    let ν := μ.map (fun x : I => (x : ℝ))
    (∀ k, FiniteMoment ν k) ∧ (∀ n, HasSupportPoints ν n) ∧
      ∃ p, IsOrthogonalFamily ν p

end JointExpansions.AN13

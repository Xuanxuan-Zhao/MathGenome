import MathGenome.Internal.NumericalAnalysis.Specs.NumAnalysis206.Quadrature.Gaussian

open MeasureTheory Polynomial NumAnalysis206.Quadrature
open NumAnalysis206.Quadrature.Specs (gaussianWeightValue)

namespace JointExpansions.AN14.Specs

def orderedZeros (μ : Measure ℝ) (k : ℕ) (p : ℝ[X]) (x : Fin k → ℝ) : Prop :=
  IsMonicOrthogonal μ k p ∧ (∀ q, IsMonicOrthogonal μ k q → q = p) ∧
  StrictMono x ∧ p = ∏ i, (X - C (x i)) ∧
  (∀ y, p.IsRoot y ↔ ∃ i, x i = y) ∧
  (∀ i, p.rootMultiplicity (x i) = 1) ∧
  (∀ i, ∃ l ∈ μ.support, ∃ r ∈ μ.support, l < x i ∧ x i < r)

def orthogonalZeros : Prop :=
  ∀ (μ : Measure ℝ) (n : ℕ), 1 ≤ n →
    (∀ j ≤ 2*n+2, FiniteMoment μ j) → HasSupportPoints μ (n+1) →
    ∃ (p q : ℝ[X]) (x : Fin n → ℝ) (y : Fin (n+1) → ℝ),
      orderedZeros μ n p x ∧ orderedZeros μ (n+1) q y ∧
      (∀ i, y i.castSucc < x i ∧ x i < y i.succ) ∧
      (∀ i, 0 < gaussianWeightValue μ x i) ∧
      (∀ r : ℝ[X], r.natDegree ≤ 2*n-1 →
        (∫ t : ℝ, r.eval t ∂μ) = ∑ i, gaussianWeightValue μ x i * r.eval (x i)) ∧
      (∀ z w : Fin n → ℝ, (∀ r : ℝ[X], r.natDegree ≤ 2*n-1 →
        (∫ t : ℝ, r.eval t ∂μ) = ∑ i, w i * r.eval (z i)) →
        (∏ i, (X - C (z i))) = p ∧ (∀ t, p.IsRoot t ↔ ∃ i, z i = t))

end JointExpansions.AN14.Specs

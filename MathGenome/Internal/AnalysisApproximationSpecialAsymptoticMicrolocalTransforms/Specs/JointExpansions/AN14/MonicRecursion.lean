import MathGenome.Internal.NumericalAnalysis.Specs.NumAnalysis206.Quadrature.OrthogonalRoots

open MeasureTheory Polynomial NumAnalysis206.Quadrature

namespace JointExpansions.AN14.Specs

def monicRecursion : Prop :=
  ∀ (μ : Measure ℝ) (n : ℕ), 1 ≤ n →
    (∀ j ≤ 2 * n + 2, FiniteMoment μ j) → HasSupportPoints μ (n + 1) →
    ∃ p : ℕ → ℝ[X], p 0 = 1 ∧
      (∀ k ≤ n + 1, IsMonicOrthogonal μ k (p k) ∧
        (∀ q, IsMonicOrthogonal μ k q → q = p k) ∧
        (0 < ∫ x : ℝ, ((p k).eval x)^2 ∂μ) ∧
        ∃ z : Fin k → ℝ, Function.Injective z ∧
          p k = ∏ i, (X - C (z i)) ∧
          (∀ y, (p k).IsRoot y ↔ ∃ i, z i = y) ∧
          (∀ i, (p k).rootMultiplicity (z i) = 1) ∧
          (∀ i, ∃ l ∈ μ.support, ∃ r ∈ μ.support, l < z i ∧ z i < r)) ∧
      ∀ k, 1 ≤ k → k ≤ n → ∃ b c : ℝ, 0 < c ∧
        c = (∫ x : ℝ, ((p k).eval x)^2 ∂μ) / (∫ x : ℝ, ((p (k-1)).eval x)^2 ∂μ) ∧
        p (k+1) = (X - C b) * p k - C c * p (k-1)

end JointExpansions.AN14.Specs

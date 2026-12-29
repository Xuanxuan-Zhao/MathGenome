import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Quadrature
import MathGenome.Internal.NumericalAnalysis.Specs.NumAnalysis206.Quadrature.Gaussian

open MeasureTheory Polynomial NumAnalysis206.Quadrature

namespace JointExpansions.AN13.Quadrature.Spec

/-- AN13-D04-GAUSS. The two support witnesses also work for infinite endpoints.
An adaptive procedure that stops early can continue with dummy queries, since
its output can recover the stopping prefix and ignore every later answer. -/
def gaussianQuadrature : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ), 1 ≤ n →
    FiniteMoment μ (2 * n) → HasSupportPoints μ n →
    (gramMatrix μ n).PosDef ∧
    (∃ π : ℝ[X], IsMonicOrthogonal μ n π ∧
      (∀ p : ℝ[X], IsMonicOrthogonal μ n p → p = π) ∧
      ∃ x : Fin n → ℝ, Function.Injective x ∧
        π = ∏ i, (X - C (x i)) ∧
        (∀ y, π.IsRoot y ↔ ∃ i, x i = y) ∧
        (∀ i, π.rootMultiplicity (x i) = 1) ∧
        (∀ i, ∃ l ∈ μ.support, ∃ r ∈ μ.support, l < x i ∧ x i < r) ∧
        (let Q : Rule n := ⟨x, NumAnalysis206.Quadrature.Specs.gaussianWeightValue μ x⟩
         (∀ i, 0 < Q.weight i) ∧ exactOn μ Q (polynomials (2 * n - 1)))) ∧
    (∀ (q : AdaptiveQueries) (output : (Fin n → ℝ) → ℝ),
      ¬ ∀ f ∈ polynomials (2 * n), pointRule n q output f = integral μ f)

end JointExpansions.AN13.Quadrature.Spec

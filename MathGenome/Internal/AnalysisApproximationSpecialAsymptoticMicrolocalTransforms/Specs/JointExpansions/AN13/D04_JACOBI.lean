import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiSpectrum

open MeasureTheory Polynomial NumAnalysis206.Quadrature
open NumAnalysis206.Quadrature.Specs

namespace JointExpansions.AN13.Quadrature.Spec

/-- The spectral statement includes the compression and the first-coordinate
formula. The least element formulation includes attainment at every node. -/
def jacobiChristoffel : Prop :=
  jacobiSpectrum ∧
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ), 1 ≤ n →
    FiniteMoment μ (2 * n) → HasSupportPoints μ n →
    ∀ p : ℕ → ℝ[X], IsOrthonormalPolynomialFamily μ (n - 1) p →
    ∀ π : ℝ[X], IsMonicOrthogonal μ n π →
    ∀ x : Fin n → ℝ, Function.Injective x → (∀ i, π.IsRoot (x i)) →
    ∀ i : Fin n,
      gaussianWeightValue μ x i = (∑ j : Fin n, |(p j.val).eval (x i)| ^ 2)⁻¹ ∧
      IsLeast {r : ℝ | ∃ P : ℝ[X], P.natDegree ≤ n - 1 ∧ P.eval (x i) = 1 ∧
        (∫ t : ℝ, |P.eval t| ^ 2 ∂μ) = r} (gaussianWeightValue μ x i)

end JointExpansions.AN13.Quadrature.Spec

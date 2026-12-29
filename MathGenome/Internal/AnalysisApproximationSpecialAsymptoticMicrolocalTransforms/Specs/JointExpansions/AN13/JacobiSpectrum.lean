import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_GAUSS
import MathGenome.Internal.NumericalAnalysis.Specs.NumAnalysis206.Quadrature.Jacobi

open MeasureTheory Polynomial Matrix NumAnalysis206.Quadrature
open NumAnalysis206.Quadrature.Specs

namespace JointExpansions.AN13.Quadrature.Spec

/-- Compression and spectral formulas for any ordering of the Gaussian nodes.
Only degrees strictly below n of the input sequence are constrained. -/
def jacobiSpectrum : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (hn : 1 ≤ n),
    FiniteMoment μ (2 * n) → HasSupportPoints μ n →
    ∀ p : ℕ → ℝ[X], IsOrthonormalPolynomialFamily μ (n - 1) p →
    ∀ π : ℝ[X], IsMonicOrthogonal μ n π →
    ∀ x : Fin n → ℝ, Function.Injective x → (∀ i, π.IsRoot (x i)) →
      let J := jacobiMatrixValue μ n p
      let U := evaluationMatrixValue μ p x
      (∀ (c : Fin n → ℝ) (i : Fin n),
        (∫ t : ℝ, t * (∑ j : Fin n, c j • p j.val).eval t * (p i.val).eval t ∂μ) =
          (J *ᵥ c) i) ∧
      Jᵀ = J ∧
      (∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → J i j = 0) ∧
      (∀ i j : Fin n, j.val + 1 = i.val → 0 < J i j) ∧
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ J * U = U * diagonal x ∧
      (∀ a : ℝ, (∃ v : Fin n → ℝ, v ≠ 0 ∧ J *ᵥ v = a • v) ↔ ∃ i, x i = a) ∧
      (∀ (i : Fin n) (v : Fin n → ℝ), J *ᵥ v = x i • v → (∑ j, v j ^ 2) = 1 →
        gaussianWeightValue μ x i = mass μ * |v ⟨0, hn⟩| ^ 2)

end JointExpansions.AN13.Quadrature.Spec

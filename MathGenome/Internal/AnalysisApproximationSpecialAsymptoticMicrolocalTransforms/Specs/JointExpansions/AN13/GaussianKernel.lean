import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SobolevPrimitives

open MeasureTheory Polynomial Set NumAnalysis206.Quadrature
namespace JointExpansions.AN13.Quadrature.Spec

/-- The order 2n Peano kernel of the Gaussian error, for any enumeration of the roots. -/
def gaussianKernel : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ), 1 ≤ n →
    FiniteMoment μ (2 * n) → HasSupportPoints μ n →
    ∀ (a b : ℝ), a < b → μ.support ⊆ Icc a b →
    ∀ π : ℝ[X], IsMonicOrthogonal μ n π →
    ∀ x : Fin n → ℝ, Function.Injective x → (∀ i, π.IsRoot (x i)) →
    let Q : Rule n := ⟨x, NumAnalysis206.Quadrature.Specs.gaussianWeightValue μ x⟩
    let K := fun t => integral μ (fun y => Sobolev.kernel (2*n) y t) -
      evaluate Q (fun y => Sobolev.kernel (2*n) y t)
    (∀ t ∈ Icc a b, 0 ≤ K t) ∧
      (∫ t in Icc a b, K t) = (∫ y, (π.eval y)^2 ∂μ) / ((2*n).factorial : ℝ)

end JointExpansions.AN13.Quadrature.Spec

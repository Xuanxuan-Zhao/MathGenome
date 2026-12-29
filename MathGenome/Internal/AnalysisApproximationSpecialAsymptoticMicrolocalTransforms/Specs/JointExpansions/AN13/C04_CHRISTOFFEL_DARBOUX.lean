import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KernelFormula
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
open MeasureTheory Polynomial NumAnalysis206.Quadrature
namespace JointExpansions.AN13

def christoffelDarbouxSpec : Prop :=
  ∀ (I : Set ℝ), IsCompact I → ∀ (μ : Measure I) [IsFiniteMeasure μ],
    μ.support.Infinite →
    let ν := μ.map (fun x : I => (x : ℝ))
    (∃ p, IsOrthogonalFamily ν p) ∧
    ∀ p, IsOrthogonalFamily ν p →
      (∀ j, 0 < (p j).leadingCoeff) ∧ KernelFormula ν p ∧
      ∀ (n : ℕ) (x : ℝ),
        let D := cdKernel p n x x
        D = recurrenceBeta p (n + 1) *
          ((derivative (p (n+1))).eval x * (p n).eval x -
           (derivative (p n)).eval x * (p (n+1)).eval x) ∧
        0 < D ∧
        (∃ r : ℝ[X], r.degree ≤ n ∧ (∀ y, r.eval y = cdKernel p n x y / D) ∧
          r.eval x = 1 ∧ (∫ y, |r.eval y| ^ 2 ∂ν) = 1 / D ∧
          (r.map Complex.ofRealHom).degree ≤ n ∧
          (r.map Complex.ofRealHom).eval (x : ℂ) = 1 ∧
          (∫ y, ‖(r.map Complex.ofRealHom).eval (y : ℂ)‖ ^ 2 ∂ν) = 1 / D) ∧
        (∀ q : ℝ[X], q.degree ≤ n → q.eval x = 1 →
          1 / D ≤ ∫ y, |q.eval y| ^ 2 ∂ν) ∧
        (∀ q : ℂ[X], q.degree ≤ n → q.eval (x : ℂ) = 1 →
          1 / D ≤ ∫ y, ‖q.eval (y : ℂ)‖ ^ 2 ∂ν)

end JointExpansions.AN13

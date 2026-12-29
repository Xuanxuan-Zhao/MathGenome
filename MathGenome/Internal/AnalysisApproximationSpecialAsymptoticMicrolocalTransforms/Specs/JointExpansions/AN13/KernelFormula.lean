import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.OrthogonalFamily
import MathGenome.Internal.NumericalAnalysis.Specs.NumAnalysis206.Quadrature.OrthonormalRecurrence

noncomputable section
open MeasureTheory Polynomial NumAnalysis206.Quadrature
namespace JointExpansions.AN13

def cdKernel (p : ℕ → ℝ[X]) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (p j).eval x * (p j).eval y

structure KernelFormula (ν : Measure ℝ) (p : ℕ → ℝ[X]) : Prop where
  zero : recurrenceBeta p 0 = 0
  positive (j : ℕ) : 0 < recurrenceBeta p (j + 1)
  recurrence (j : ℕ) :
    X * p j = recurrenceBeta p (j + 1) • p (j + 1) +
      recurrenceAlpha ν p j • p j +
      recurrenceBeta p j • (if j = 0 then 0 else p (j - 1))
  reproduce (n : ℕ) (x : ℝ) (q : ℝ[X]) (hq : q.degree ≤ n) :
    (∫ y, cdKernel p n x y * q.eval y ∂ν) = q.eval x
  reproduce_complex (n : ℕ) (x : ℝ) (q : ℂ[X]) (hq : q.degree ≤ n) :
    (∫ y, (cdKernel p n x y : ℂ) * q.eval (y : ℂ) ∂ν) = q.eval (x : ℂ)
  formula (n : ℕ) (x y : ℝ) :
    (x - y) * cdKernel p n x y = recurrenceBeta p (n + 1) *
      ((p (n + 1)).eval x * (p n).eval y - (p n).eval x * (p (n + 1)).eval y)

def kernelFormulaSpec : Prop :=
  ∀ (I : Set ℝ), IsCompact I → ∀ (μ : Measure I) [IsFiniteMeasure μ],
    μ.support.Infinite →
    let ν := μ.map (fun x : I => (x : ℝ))
    ∀ p, IsOrthogonalFamily ν p → KernelFormula ν p

end JointExpansions.AN13

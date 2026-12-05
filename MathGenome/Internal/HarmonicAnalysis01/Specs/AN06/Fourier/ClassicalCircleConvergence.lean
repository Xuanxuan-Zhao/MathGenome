import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.LocalFourierConvergence
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.ContinuousDivergence

/-! AN-06, Theorem 8.1, on the period-one circle with probability Haar measure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace AN06.Fourier.ClassicalCircleConvergenceSpec

open DirichletSumsSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The finite Fourier sums, convolution and kernel formulas, localization,
both one-sided convergence tests, and continuous divergence at a prescribed point. -/
def ClassicalCircleConvergence : Prop :=
  (∀ (N : ℕ) (f : AddCircle (1 : ℝ) → ℂ) (x : AddCircle (1 : ℝ)),
    partialSum N f x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), P102.Periodic.Expected.coefficient 1 f k * fourier k x) ∧
  (∀ (N : ℕ) (x : AddCircle (1 : ℝ)),
    dirichletKernel N x = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourier k x) ∧
  DirichletConvolutionExists ∧
  PartialSumEqConvolution ∧
  DirichletKernelSineQuotient ∧
  LocalFourierConvergenceSpec.PartialSumLocalization ∧
  (∀ (f : AddCircle (1 : ℝ) → ℂ), Integrable f AddCircle.haarAddCircle →
    ∀ (x : AddCircle (1 : ℝ)) (aPlus aMinus : ℂ),
      Tendsto (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aPlus) →
      Tendsto (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aMinus) →
      ((∃ η : ℝ, 0 < η ∧
        BoundedVariationOn (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (Ioo 0 η) ∧
        BoundedVariationOn (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (Ioo 0 η)) ∨
       (∃ η : ℝ, 0 < η ∧ IntegrableOn (fun t : ℝ =>
        (‖f (x + (t : AddCircle (1 : ℝ))) - aPlus‖ +
          ‖f (x - (t : AddCircle (1 : ℝ))) - aMinus‖) / t) (Ioo 0 η))) →
      Tendsto (fun N : ℕ => partialSum N f x) atTop (𝓝 ((aPlus + aMinus) / 2))) ∧
  ContinuousDivergenceSpec.ExistsContinuousUnboundedPartialSum

end AN06.Fourier.ClassicalCircleConvergenceSpec

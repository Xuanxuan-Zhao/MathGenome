import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.LocalFourierConvergence
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.ContinuousDivergence
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.ClassicalCircleConvergence

namespace AN06.Fourier

/-- Localization, local convergence tests, and divergence for symmetric Fourier
partial sums on the period-one circle (AN-06, Theorem 8.1). -/
theorem classical_circle_convergence :
    ClassicalCircleConvergenceSpec.ClassicalCircleConvergence := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, dirichlet_convolution_exists,
    partialSum_eq_convolution, dirichletKernel_sine_quotient, partialSum_localization,
    ?_, exists_continuous_unbounded_partialSum⟩
  intro f hf x aPlus aMinus hPlus hMinus h
  rcases h with hBV | hDini
  · exact partialSum_tendsto_of_boundedVariation f hf x aPlus aMinus hPlus hMinus hBV
  · exact partialSum_tendsto_of_dini f hf x aPlus aMinus hPlus hMinus hDini

end AN06.Fourier

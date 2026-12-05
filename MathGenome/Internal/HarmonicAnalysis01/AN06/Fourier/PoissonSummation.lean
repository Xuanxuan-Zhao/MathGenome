import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.PoissonSummation
import MathGenome.Internal.FourierSobolev.P102.U3.PoissonSummation

namespace AN06.Fourier.PoissonSummation

/-- Poisson summation with the AN-06 Euclidean Fourier convention. Both series converge
absolutely at every point and locally uniformly, and the Fourier series converges uniformly
on the whole space. -/
theorem poisson_summation : Specs.AN06.Fourier.PoissonSummation.poissonSummationType := by
  intro d _hd f T hT
  exact P102.U3.PoissonSummation.poisson_summation d f T hT

end AN06.Fourier.PoissonSummation

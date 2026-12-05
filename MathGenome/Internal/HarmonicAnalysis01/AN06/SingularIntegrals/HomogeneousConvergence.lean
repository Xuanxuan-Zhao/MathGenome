import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.HomogeneousPrincipalValue
import MathGenome.Internal.FourierSobolev.P102.U2.PrincipalValues
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousConvergence

namespace AN06.SingularIntegrals

/-- The radial truncations converge almost everywhere and in the \(L^p\)
norm to every bounded \(L^p\) extension compatible with the \(L^2\) action. -/
theorem homogeneous_convergence : Specs.AN06.SingularIntegrals.homogeneousConvergenceType := by
  intro d hd k T hk hT p R hR
  obtain ⟨B, hB, _⟩ := homogeneous_kernel_bounds k hk
  -- The smooth action and the convergence statement use the same integral
  -- as P102, since the convolution kernel is (x, y) ↦ k (x - y).
  exact P102.U2.PrincipalValues.convergence d hd k B T hB hT p R hR

end AN06.SingularIntegrals

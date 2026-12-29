import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DampedScalar

namespace FourVolumes.EQ01

/-- Uniform scalar errors for the fast and slow corrections in EQ01-D03-10.
The factor z * sqrt z expresses z^(3/2) on the nonnegative spectrum. -/
def fastRemainderSpec : Prop := ∀ z r : ℝ, 0 ≤ z → 0 ≤ r →
  let E := Real.exp (-z*r)
  let L := Real.exp (-r)
  |dampedF₁ z r - E + L| ≤ 256 * Real.sqrt z ∧
  |dampedF₀ z r - E - z*(E-L) + r*z^2*E| ≤ 256 * (z * Real.sqrt z)

end FourVolumes.EQ01

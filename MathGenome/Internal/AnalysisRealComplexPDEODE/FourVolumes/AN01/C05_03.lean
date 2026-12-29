import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Darboux
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C05_03
import MathGenome.SingleVariableAnalysis.IntegrationFormulas

namespace FourVolumes.AN01

/-- Newton–Leibniz with any integrable extension of the interior derivative. -/
theorem newtonLeibniz (F g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (g x) x)
    (hg : RealIntegrable g a b) : realIntegral g hg = F b - F a :=
  SingleVariableAnalysis.Riemann.real_ftc_second F g a b hab hc hd hg

end FourVolumes.AN01

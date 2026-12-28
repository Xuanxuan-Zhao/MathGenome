import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03

namespace FourVolumeAnalysis.Nevanlinna.Expected

def twoRadiusLogDerivative : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ g : Map, NonzeroMap g → ∃ Cg : ℝ,
    ∀ r s : ℝ, 1 ≤ r → r < s →
      proximity (meromorphicDiv (derivative g) g) r ≤
        Cg + C * (Real.log (1 + characteristic g s) + Real.log s + Real.posLog (1 / (s-r)))

end FourVolumeAnalysis.Nevanlinna.Expected

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LocalIndex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeLaws

namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04

def degree_unique : Prop :=
  ∀ {n : ℕ} (D : (E n → E n) → Set (E n) → E n → ℤ), localRules D →
    ∀ {F : E n → E n} {U : Set (E n)} {y : E n},
      admissibleValue F U y → D F U y = degreeValue F U y

end Specs.FourVolumeAnalysis.AN17.Brouwer

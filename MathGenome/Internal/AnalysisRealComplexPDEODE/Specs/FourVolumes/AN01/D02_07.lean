import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedIntegral

open Set MeasureTheory

namespace Specs.FourVolumes.AN01.D02_07

def commonJump : Prop :=
  ∀ (a b c : ℝ) (hac : a < c) (hcb : c < b),
    let F := (Icc c b).indicator (fun _ => (1 : ℝ))
    BVValue F a b ∧ RightContinuousOnValue F a b ∧
    dFValue F a b = (Measure.dirac c).toSignedMeasure ∧
    Integrable F (dFValue F a b).totalVariation ∧
    (∫ᵛ x, F x ∂•(dFValue F a b)) = 1 ∧
    (¬ ∃ I, D02_10.refinementValue (hac.trans hcb) F F I) ∧
    (¬ ∃ I, D02_10.meshValue (hac.trans hcb) F F I)

end Specs.FourVolumes.AN01.D02_07

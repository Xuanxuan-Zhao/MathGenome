import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Mild

open ExpandedFA.Semigroups
open scoped NNReal

namespace FourVolumeAnalysis.AN09.WeakDuhamelSpec

def equivalence : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X) (f u : ℝ → X),
    MildSpec.IsMildSolution T b x f u ↔ MildSpec.IsWeakSolution T b x f u

end FourVolumeAnalysis.AN09.WeakDuhamelSpec

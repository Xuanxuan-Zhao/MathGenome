import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C01ExamplesComplete

open ExpandedFA.P1.C01SequenceSpaces
namespace Specs.JointAnalysis.AN08.D02_07

universe v u

def noRNP : Prop :=
  ∀ (𝕜 : Type v) [RCLike 𝕜],
    letI : CompleteSpace (SequenceC0 𝕜) :=
      (ExpandedFA.P1.C01ExamplesComplete.sequence_c0_closed 𝕜).isComplete.completeSpace_coe
    ¬ Specs.JointAnalysis.AN03.C03_12.RNPValue.{v,u} (SequenceC0 𝕜)

end Specs.JointAnalysis.AN08.D02_07

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.DyadicIntervals
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.FunctionSpaces.SequenceDuals
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.NoCzeroWuc

noncomputable section
open MeasureTheory ExpandedFA.P1.C01SequenceSpaces ExpandedFA.FunctionSpaces.SequenceDuals
namespace Specs.JointAnalysis.AN03.D01_06
open UnitVolume DyadicIntervals D01_04

/-- Source coordinate and interval number k+1 both have Lean index k. -/
def values (𝕜 : Type) [RCLike 𝕜] (k : ℕ) : SequenceC0 𝕜 :=
  (2 : 𝕜) ^ (k+1) • c0Coordinate 𝕜 k

def exampleFunction (𝕜 : Type) [RCLike 𝕜] : CompletedValue → SequenceC0 𝕜 :=
  stepValue (values 𝕜)

def scalarWithoutPettis : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜],
    StronglyMeasurable (exampleFunction 𝕜) ∧
    ScalarlyIntegrableValue 𝕜 lebesgueVolumeValue (exampleFunction 𝕜) ∧
    ¬ ∃ y, RepresentsValue 𝕜 lebesgueVolumeValue (exampleFunction 𝕜) Set.univ y

end Specs.JointAnalysis.AN03.D01_06

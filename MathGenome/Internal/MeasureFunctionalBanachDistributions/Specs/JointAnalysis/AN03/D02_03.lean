import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_01
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch20.EndpointSurjectivityFailure

open MeasureTheory D11.Ch20.PairingNormEndpoint
open Specs.D11.Ch20.EndpointSurjectivityFailure
namespace Specs.JointAnalysis.AN03.D02_03

def fullCounting : Prop :=
  letI : MeasurableSpace ℝ := ⊤
  D02_01.strictlyLocalizableValue (Measure.count : Measure ℝ) ∧
    ¬ SigmaFinite (Measure.count : Measure ℝ)

def restrictedCounting : Prop :=
  D11.Ch20.PairingNormEndpoint.semifinite μ ∧ ¬ D02_01.localizableValue μ

end Specs.JointAnalysis.AN03.D02_03

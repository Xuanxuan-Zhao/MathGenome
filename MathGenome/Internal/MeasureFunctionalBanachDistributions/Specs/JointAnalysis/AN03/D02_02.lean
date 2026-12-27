import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D02_01

open MeasureTheory D11.Ch20.PairingNormEndpoint
universe u

namespace Specs.JointAnalysis.AN03.D02_02
open D02_01

def strictlyLocalizable_of_SigmaFinite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    SigmaFinite μ → strictlyLocalizableValue μ

def localizable_of_strictlyLocalizable : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    strictlyLocalizableValue μ → localizableValue μ

def semifinite_of_localizable : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    localizableValue μ → semifinite μ

def locallyDetermined_of_strictlyLocalizable : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X),
    strictlyLocalizableValue μ → locallyDeterminedValue μ

end Specs.JointAnalysis.AN03.D02_02

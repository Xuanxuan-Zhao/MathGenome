import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Popcorn
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.ExceptionalSlices

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.Popcorn
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.DarbouxFubini.Model
open Specs.D04.C06.NullCovers.Model Specs.D04.C06.ExceptionalSets.Model
open Specs.D04.C06.ExceptionalSlices.Model

def denseExceptionalSlicesType : Prop :=
  Bounded fValue squareValue ∧ Integrable fValue squareValue ∧
  (∀ x ∈ carrier unitBox, lowerSlice fValue unitBox x = 0 ∧
    upperSlice fValue unitBox x = tValue (x 0)) ∧
  exceptionalSet unitBox unitBox fValue = rationalUnit ∧
  Null rationalUnit ∧ carrier unitBox ⊆ closure rationalUnit ∧
  (∀ x ∈ carrier unitBox, ∀ h : Integrable (fun y => fValue (productPoint x y)) unitBox,
    integral (fun y => fValue (productPoint x y)) unitBox h = 0) ∧
  (∀ g : E 1 → ℝ,
    (∀ x ∈ exceptionalSet unitBox unitBox fValue, g x = 1) →
    (∀ x ∈ carrier unitBox, ∀ h : Integrable (fun y => fValue (productPoint x y)) unitBox,
      g x = integral (fun y => fValue (productPoint x y)) unitBox h) →
    ¬ Integrable g unitBox)

end Specs.FourVolumeAnalysis.AN02.Popcorn

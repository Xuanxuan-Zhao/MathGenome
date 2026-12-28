import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.IntervalH1
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PrimitiveSpace

noncomputable section
open MeasureTheory VariationalNotes.Sobolev
open scoped unitInterval
namespace FourVolumeAnalysis.AN17.ZeroEndpoints
open IntervalH1 PrimitiveSpace

abbrev zeroSpace := zeroSubmodule unitOpen 1 Exponent.two

def Matches (u : Space) (v : X) : Prop :=
  ∃ f, Represents u f ∧ (∀ t : I, f t = primitive v t) ∧
    (fun t : I => deriv f t) =ᵐ[volume] ⇑v.val

def characterizationSpec : Prop :=
  (∀ (u : Space) f, Represents u f → (u ∈ zeroSpace ↔ f 0 = 0 ∧ f 1 = 0)) ∧
  (∀ u : Space, u ∈ zeroSpace ↔ ∃ v : X, Matches u v) ∧
  (∀ v : X, ∃ u : Space, Matches u v) ∧
  ∀ (u : Space) (v : X), Matches u v → ‖v‖ ≤ ‖u‖ ∧ ‖u‖ ≤ 2 * ‖v‖

end FourVolumeAnalysis.AN17.ZeroEndpoints

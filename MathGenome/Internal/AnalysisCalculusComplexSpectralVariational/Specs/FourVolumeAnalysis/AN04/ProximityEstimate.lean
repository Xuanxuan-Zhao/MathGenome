import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Ramification
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Reciprocity

open D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected.ProximityEstimate

def sumBound : Prop := ∀ F : Map, NonconstantMap F → ∀ A : Finset ℂ, ∃ C : ℝ,
    ∀ r : ℝ, 1 ≤ r →
      (∑ a ∈ A, proximity (meromorphicInv (meromorphicSub F (fun _ => sphereFinite a))) r) ≤
        characteristic (derivative F) r - counting (derivative F) (sphereFinite 0) r +
        (∑ a ∈ A, proximity (meromorphicDiv (derivative F)
          (meromorphicSub F (fun _ => sphereFinite a))) r) + C

def derivativeBound : Prop := ∀ F : Map, NonconstantMap F → ∀ r : ℝ, 1 ≤ r →
    characteristic (derivative F) r ≤ characteristic F r + reducedCounting F sphereInfty r +
      proximity (meromorphicDiv (derivative F) F) r

end FourVolumeAnalysis.Nevanlinna.Expected.ProximityEstimate

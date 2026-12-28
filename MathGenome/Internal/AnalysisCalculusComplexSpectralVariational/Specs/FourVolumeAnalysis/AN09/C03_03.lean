import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.RealSpectralFamily
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CalculusAgreement
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_05

open ExpandedFA.SpectralMeasure Set
open Specs.FourVolumeAnalysis.AN09 (holomorphicValue)

namespace FourVolumeAnalysis.AN09.PVMSpec
universe u

/-- The atom, support, positivity and strong family statements together with
Riesz localization for the spectral projection itself. It suffices for the
holomorphic symbol to have the cutoff values on the two blocks. -/
def atomsGapsRealAxis : Prop :=
  realSpectralFamily.{u} ∧
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (N : H →L[ℂ] H), IsStarNormal N →
    ∀ E : ProjectionValuedMeasure (spectrum ℂ N) H, NormalPVM.Spec.Resolves N E →
    ∀ K₁ K₂ : Set ℂ, IsCompact K₁ → IsCompact K₂ → Disjoint K₁ K₂ →
    spectrum ℂ N = K₁ ∪ K₂ →
    let P := E {z | (z : ℂ) ∈ K₁}
    ExpandedFA.BanachAlgebra.RieszSplitting.Spec.SplittingData N P K₁ K₂ ∧
    ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → spectrum ℂ N ⊆ U →
      DifferentiableOn ℂ f U → EqOn f (fun _ => 1) K₁ → EqOn f (fun _ => 0) K₂ →
      holomorphicValue N U f = P

end FourVolumeAnalysis.AN09.PVMSpec

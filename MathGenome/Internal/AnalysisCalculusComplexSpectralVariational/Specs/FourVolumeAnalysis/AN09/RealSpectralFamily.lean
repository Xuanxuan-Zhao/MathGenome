import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.SpectralMeasure.SpectralFamilies
import Mathlib.Analysis.InnerProductSpace.Positive

open ExpandedFA.SpectralMeasure
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u

/-- Support is relative to the spectral space. The family uses the closed
real-part cuts on that same space, with strong continuity from the right. -/
def realSpectralFamily : Prop :=
  NormalSpectralTests.Spec.Eigenprojection.{u} ∧
  SpectralFamilies.Spec.FamilyProperties.{u} ∧
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (N : H →L[ℂ] H), IsStarNormal N →
    ∀ E : ProjectionValuedMeasure (spectrum ℂ N) H, NormalPVM.Spec.Resolves N E →
      pvmSupportValue E = Set.univ ∧
      (IsSelfAdjoint N →
        (∀ z ∈ pvmSupportValue E, (z : ℂ).im = 0) ∧
        (N.IsPositive ↔ ∀ z ∈ pvmSupportValue E, 0 ≤ (z : ℂ).re))

end FourVolumeAnalysis.AN09.PVMSpec

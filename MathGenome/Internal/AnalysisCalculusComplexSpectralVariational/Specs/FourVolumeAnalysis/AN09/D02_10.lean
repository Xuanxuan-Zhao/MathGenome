import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveDefs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.PearsonSpec
open SymmetricSpec WaveSpec Specs
universe u v

def criterion : Prop :=
  ∀ {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A₀ : Operator ℂ H₀ H₀) (A : Operator ℂ H H) (h₀ : selfAdjoint A₀) (h : selfAdjoint A)
    (J C : H₀ →L[ℂ] H), DuhamelSpec.domainCondition A₀ A J C → MemSchattenValue 1 C →
    WaveExistsValue true A h A₀ h₀ J ∧ WaveExistsValue false A h A₀ h₀ J

end FourVolumeAnalysis.AN09.PearsonSpec

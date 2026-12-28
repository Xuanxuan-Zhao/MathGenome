import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Defects

open D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

def defectRelation : Prop :=
  ∀ F : Map, TranscendentalMeromorphic F →
    (∀ a : RiemannSphere, 0 ≤ defect F a ∧ defect F a ≤ reducedDefect F a ∧
      reducedDefect F a ≤ 1) ∧
    totalDefect F ≤ totalReducedDefect F ∧ totalReducedDefect F ≤ 2 ∧
    (∀ a : RiemannSphere, a ∉ Set.range F → defect F a = 1) ∧
    ((Set.range F)ᶜ).encard ≤ 2

end FourVolumeAnalysis.Nevanlinna.Expected

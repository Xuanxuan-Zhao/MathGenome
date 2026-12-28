import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_08

open D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

def exponentialDefects : Prop :=
  let F : Map := fun z => sphereFinite (Complex.exp z)
  (defect F (sphereFinite 0) = 1 ∧ reducedDefect F (sphereFinite 0) = 1) ∧
  (defect F sphereInfty = 1 ∧ reducedDefect F sphereInfty = 1) ∧
  ∀ a : RiemannSphere, a ≠ sphereFinite 0 → a ≠ sphereInfty →
    defect F a = 0 ∧ reducedDefect F a = 0

end FourVolumeAnalysis.Nevanlinna.Expected

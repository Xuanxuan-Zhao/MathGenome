import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03

open D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected.Reciprocity

def inversion : Prop :=
  ∀ (g : {F : Map // NonzeroMap F}) (r : ℝ), 1 ≤ r →
    characteristic (meromorphicInv g.val) r =
      characteristic g.val r - Real.log ‖leading g‖

def proximityDifference : Prop :=
  ∀ (g : {F : Map // NonzeroMap F}) (r : ℝ), 1 ≤ r →
    proximity g.val r - proximity (meromorphicInv g.val) r =
      counting g.val (sphereFinite 0) r - counting g.val sphereInfty r + Real.log ‖leading g‖

def shift : Prop :=
  ∀ (F : Map), NonconstantMap F → ∀ (a : ℂ) (r : ℝ), 1 ≤ r →
    |characteristic (meromorphicSub F (fun _ => sphereFinite a)) r - characteristic F r| ≤
      Real.posLog ‖a‖ + Real.log 2

end FourVolumeAnalysis.Nevanlinna.Expected.Reciprocity

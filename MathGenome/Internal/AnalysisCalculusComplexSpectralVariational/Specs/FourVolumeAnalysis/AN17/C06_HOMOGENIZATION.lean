import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PeriodicEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF

open Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.PeriodicEnergy.Spec

def homogenization : Prop :=
  ∀ (a : ℝ → ℝ) (α β : ℝ), assumptions a α β →
  ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
    _root_.Specs.FourVolumeAnalysis.AN17.Equicoercive (fun j => energy a (ε j)) ∧
    _root_.Specs.FourVolumeAnalysis.AN17.GammaConverges (fun j => energy a (ε j)) (limit a)

end FourVolumeAnalysis.AN17.PeriodicEnergy.Spec

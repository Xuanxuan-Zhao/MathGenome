import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Quartic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_01

open Filter Topology

namespace FourVolumeAnalysis.AN17.Quartic.Specs
open PrimitiveSpace

def boundedPS : Prop :=
  ∀ u : ℕ → X, (∃ B : ℝ, ∀ n, |J (u n)| ≤ B) →
    Tendsto (fun n => ‖fderiv ℝ J (u n)‖) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)

def levelPS : Prop :=
  ∀ [CompleteSpace X] (hJ : ContDiff ℝ 1 J) (c : ℝ), PalaisSmaleAt J hJ c

end FourVolumeAnalysis.AN17.Quartic.Specs

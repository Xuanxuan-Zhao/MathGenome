import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_04

open Topology Filter

namespace Specs.FourVolumeAnalysis.AN17

def kernelGrowth : Prop :=
  ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X → ℝ) (G : X → Y) (u : X) (μ : Y →L[ℝ] ℝ) (R : Y →L[ℝ] X) (c : ℝ),
    ContDiffAt ℝ 2 J u → ContDiffAt ℝ 2 G u → G u = 0 →
    Function.RightInverse R (fderiv ℝ G u) →
    fderiv ℝ J u = μ.comp (fderiv ℝ G u) →
    0 < c →
    (∀ h : X, fderiv ℝ G u h = 0 →
      c * ‖h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun x => J x - μ (G x))) u h h) →
    ∀ᶠ v in 𝓝 u, G v = 0 → v ≠ u → J u < J v

end Specs.FourVolumeAnalysis.AN17

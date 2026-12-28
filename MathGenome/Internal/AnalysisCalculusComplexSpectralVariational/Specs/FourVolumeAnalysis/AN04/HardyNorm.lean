import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01

open MeasureTheory Filter
open scoped Topology
namespace FourVolumeAnalysis.AN04.HardySpec

def finiteNormLaws : Prop :=
  ∀ (p : ℝ), 0 < p →
    (0 : Disk → ℂ) ∈ Hp p ∧
    ∀ f ∈ Hp p, 0 ≤ hpNorm p f ∧ (hpNorm p f = 0 ↔ f = 0) ∧
      (∀ c : ℂ, c • f ∈ Hp p ∧ hpNorm p (c • f) = ‖c‖ * hpNorm p f) ∧
      ∀ g ∈ Hp p, f + g ∈ Hp p ∧
        (1 ≤ p → hpNorm p (f + g) ≤ hpNorm p f + hpNorm p g) ∧
        (p < 1 → hpNorm p (f + g) ^ p ≤ hpNorm p f ^ p + hpNorm p g ^ p ∧
          hpNorm p (f + g) ≤ (2 : ℝ) ^ (1 / p - 1) * (hpNorm p f + hpNorm p g))

def infinityNormLaws : Prop :=
  (0 : Disk → ℂ) ∈ HInf ∧
  ∀ f ∈ HInf, 0 ≤ hInfNorm f ∧ (hInfNorm f = 0 ↔ f = 0) ∧
    (∀ c : ℂ, c • f ∈ HInf ∧ hInfNorm (c • f) = ‖c‖ * hInfNorm f) ∧
    ∀ g ∈ HInf, f + g ∈ HInf ∧ hInfNorm (f + g) ≤ hInfNorm f + hInfNorm g

def smallExponentConvergence : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ f ∈ Hp p, ∀ g : Circle → ℂ,
    MemLp g (ENNReal.ofReal p) dm →
    (radialLpConvergence p f g ↔
      Tendsto (fun r => ∫ t, ‖radial f r t - g t‖ ^ p ∂dm) (𝓝[<] (1 : ℝ)) (𝓝 0))

end FourVolumeAnalysis.AN04.HardySpec

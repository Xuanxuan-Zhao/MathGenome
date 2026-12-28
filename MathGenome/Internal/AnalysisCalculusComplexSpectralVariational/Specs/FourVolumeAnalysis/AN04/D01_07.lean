import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01

namespace FourVolumeAnalysis.AN04.RieszSpec
open HardySpec

def factorization : Prop :=
  ∀ {p : ℝ}, 0 < p → ∀ {f : Disk → ℂ}, f ∈ Hp p →
    ∃ u v : Disk → ℂ, u ∈ Hp (2 * p) ∧ v ∈ Hp (2 * p) ∧ f = u * v ∧
      hpNorm (2 * p) u * hpNorm (2 * p) v = hpNorm p f

def product_bound : Prop :=
  ∀ {p : ℝ}, 0 < p → ∀ {u v : Disk → ℂ}, u ∈ Hp (2 * p) → v ∈ Hp (2 * p) →
    u * v ∈ Hp p ∧ hpNorm p (u * v) ≤ hpNorm (2 * p) u * hpNorm (2 * p) v

end FourVolumeAnalysis.AN04.RieszSpec

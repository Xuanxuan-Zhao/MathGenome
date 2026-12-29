import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Modulus

open Set
namespace FourVolumes.EQ02.BarrierTypes

def bompiani : Prop :=
  ∀ {s T : ℝ} {ω : ℝ → ℝ → ℝ},
    ContinuousOn (Function.uncurry ω) (Icc s T ×ˢ Ici 0) →
    (∀ t ∈ Icc s T, ∀ r : ℝ, 0 ≤ r → 0 ≤ ω t r) →
    (∀ t ∈ Icc s T, ω t 0 = 0) →
    (∀ b ∈ Ioc s T, ∀ p, ClassicalIVP (Icc s T ×ˢ Ici 0) ω (Icc s b) p s 0 →
      ∀ t ∈ Icc s b, p t = 0) →
    HasErrorBarriers s T ω

end FourVolumes.EQ02.BarrierTypes

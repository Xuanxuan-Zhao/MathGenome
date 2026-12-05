import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.BMOData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.JohnNirenberg
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.JohnNirenberg

/-! John–Nirenberg moment estimates for complex BMO on Euclidean balls. -/

namespace AN06.Hardy

open ExpandedFA.PartIV.JohnNirenbergSpec (MomentAt)

/-- The normalized real-power moment bound, including zero BMO seminorm. -/
theorem johnNirenberg_moment_bound : Specs.AN06.Hardy.johnNirenbergMomentBound := by
  intro d _
  obtain ⟨C, hC, hmoment⟩ := ExpandedFA.PartIV.JohnNirenberg.moment_bound d
  refine ⟨C, hC, ?_⟩
  intro b c r hr q hq
  simpa only [MomentAt, ExpandedFA.PartIV.JohnNirenbergSpec.oscillation, bmoNorm_classOf]
    using hmoment ℂ b c r hr q hq

/-- Exponential integrability with constants uniform over all balls and BMO representatives. -/
theorem johnNirenberg_exponential_bound : Specs.AN06.Hardy.johnNirenbergExponentialBound := by
  intro d _
  obtain ⟨a, C, ha, hC, hexp⟩ := ExpandedFA.PartIV.JohnNirenberg.exponential_bound d
  refine ⟨a, C, ha, hC, ?_⟩
  intro b c r hr hb
  have hne : bmoENorm b.val ≠ 0 := by
    intro hzero
    have hnorm := (bmoNorm_classOf b).trans (congrArg ENNReal.toReal hzero)
    exact (ne_of_gt hb) (hnorm.trans ENNReal.toReal_zero)
  simpa only [ExpandedFA.PartIV.JohnNirenbergSpec.oscillation, bmoNorm_classOf]
    using hexp ℂ b c r hr hne

end AN06.Hardy

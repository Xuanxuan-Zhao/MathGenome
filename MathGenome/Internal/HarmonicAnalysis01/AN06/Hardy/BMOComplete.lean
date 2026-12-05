import MathGenome.Internal.HarmonicAnalysis01.AN06.Hardy.BMOData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOComplete

namespace AN06.Hardy

/-- Complex BMO modulo almost-everywhere constants is Banach for the
ball mean oscillation norm. -/
theorem bmo_banach : Specs.AN06.Hardy.bmoBanach := by
  intro d _
  refine ⟨ExpandedFA.Hardy.bmoCompleteSpace, bmoNorm_eq_sup, ?_, ?_⟩
  · intro f g
    exact ⟨(f + g).property, ExpandedFA.Hardy.bmo_class_add f g⟩
  · intro c f
    exact ⟨(c • f).property, ExpandedFA.Hardy.bmo_class_smul c f⟩

end AN06.Hardy

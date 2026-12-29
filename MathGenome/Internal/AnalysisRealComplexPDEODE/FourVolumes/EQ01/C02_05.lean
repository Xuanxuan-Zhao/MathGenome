import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_05
import MathGenome.LinearPDE.Topics.P201.Potential

namespace FourVolumes.EQ01.C02_05

/-- Weyl's lemma for the real spatial distributions of Chapter 2. -/
theorem weyl : Spec.WeylStatement := by
  intro n hn Ω T hT
  obtain ⟨u, hsmooth, hharmonic, hrep, hunique⟩ := P201.Weyl.weyl hn Ω T hT
  exact ⟨u, hsmooth, hharmonic.2, hrep, hunique⟩

end FourVolumes.EQ01.C02_05

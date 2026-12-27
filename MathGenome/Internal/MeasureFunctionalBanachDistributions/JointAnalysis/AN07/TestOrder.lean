import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Tests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.FourierSobolev.P102.U4.LocalOrder
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionSupport

namespace JointAnalysis.AN07

theorem localOrder : Expected.LocalOrder := by
  intro d 𝕜 _ Ω u
  rw [P102.U4.localOrder d 𝕜 Ω u]
  constructor
  · intro h K hK
    obtain ⟨C, hC, m, hm⟩ := h K hK
    exact ⟨m, C, hC, hm⟩
  · intro h K hK
    obtain ⟨m, C, hC, hm⟩ := h K hK
    exact ⟨C, hC, m, hm⟩

theorem largestVanishing : Expected.LargestVanishing := by
  intro d 𝕜 _ Ω u
  exact ⟨rfl, P102.U4.largestVanishing d 𝕜 Ω u⟩

theorem supportLocality : Expected.SupportLocality :=
  P102.U4.supportLocality

end JointAnalysis.AN07

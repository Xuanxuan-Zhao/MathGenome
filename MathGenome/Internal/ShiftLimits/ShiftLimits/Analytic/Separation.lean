import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Separation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Separation

open Filter

namespace ShiftLimits.Analytic.Separation

theorem separation : SeparationSpec.separationStatement :=
  OrdinaryV89.Separation.separation

theorem primeCorrelationBound : SeparationSpec.primeCorrelationBoundStatement := by
  obtain ⟨C, hC⟩ := OrdinaryV89.SeparateLow.primeCorrelationBound
  refine ⟨C, hC.mono ?_⟩
  intro X hX a b ha hb hsep hheight
  exact hX a b ⟨ha, hb, hsep, hheight⟩

end ShiftLimits.Analytic.Separation

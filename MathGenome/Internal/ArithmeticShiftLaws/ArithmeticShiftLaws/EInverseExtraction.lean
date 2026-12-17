import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EInverseExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.InverseSubsequence

namespace ArithmeticShiftLaws.EInverseExtraction

/-- Extract a transfer array with the marked site first and a fixed limiting weight. -/
theorem extract : EInverseExtractionSpec.extractStatement := by
  intro k d N h ψ f mark δ _ hN hNtop hh hδ hcorr
  exact ComplexShiftLimits.Companion.InverseSubsequence.extract
    N h ψ f mark δ hN hNtop hh hδ hcorr

end ArithmeticShiftLaws.EInverseExtraction

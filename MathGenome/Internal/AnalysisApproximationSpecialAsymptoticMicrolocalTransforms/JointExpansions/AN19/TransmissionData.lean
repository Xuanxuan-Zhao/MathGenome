import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TransmissionData

/-! Public definitions for the flat transmission condition and truncated action. -/
noncomputable section
namespace JointExpansions.AN19.TransmissionData

abbrev closedPartials : Transmission.Expected.closedPartialsType :=
  @Transmission.closedPartials

abbrev closedMixed : Transmission.Expected.closedMixedType :=
  @Transmission.closedMixed

abbrev IsClosedSymbol : Transmission.Expected.IsClosedSymbolType :=
  @Transmission.IsClosedSymbol

abbrev ClosedExpansion : Transmission.Expected.ClosedExpansionType :=
  @Transmission.ClosedExpansion

abbrev ClosedClassical : Transmission.Expected.ClosedClassicalType :=
  @Transmission.ClosedClassical

abbrev normalJet : Transmission.Expected.normalJetType :=
  @Transmission.normalJet

abbrev Parity : Transmission.Expected.ParityType :=
  @Transmission.Parity

abbrev Transmitting : Transmission.Expected.TransmittingType :=
  @Transmission.Transmitting

abbrev cutoffTruncation : Transmission.Expected.cutoffTruncationType :=
  @Transmission.cutoffTruncation

abbrev TruncatedAction : Transmission.Expected.TruncatedActionType :=
  @Transmission.TruncatedAction

end JointExpansions.AN19.TransmissionData

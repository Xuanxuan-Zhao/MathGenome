import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.QuadraticData

/-! Public definitions for the quadratic stationary phase expansion. -/
noncomputable section
namespace JointExpansions.AN15.QuadraticData

abbrev hessianSignature : Expected.hessianSignatureType :=
  @JointExpansions.AN15.hessianSignature

abbrev coordPartial : Expected.coordPartialType :=
  @JointExpansions.AN15.coordPartial

abbrev quadraticOp : Expected.quadraticOpType :=
  @JointExpansions.AN15.quadraticOp

abbrev quadraticOpIterate : Expected.quadraticOpIterateType :=
  @JointExpansions.AN15.quadraticOpIterate

end JointExpansions.AN15.QuadraticData

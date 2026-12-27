import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.P102.U4.ZeroExtension

/-! Integer Sobolev spaces on arbitrary Euclidean open sets (AN11-C04-01).
The P102 graph uses the same tests and multi-indices as AN07. -/
noncomputable section
namespace JointAnalysis.AN11

abbrev Sobolev := @P102.U4.Sobolev
abbrev SobolevZero := @P102.U4.SobolevZero

theorem sobolev_tuple_image : Expected.TupleImage :=
  @P102.U4.sobolev_tuple_image

theorem sobolev_tuple_image_closed : Expected.ClosedImage :=
  @P102.U4.sobolev_tuple_image_closed

theorem sobolev_derivative_distribution : Expected.DerivativeDistribution :=
  @P102.U4.sobolev_derivative_distribution

theorem sobolev_derivative_unique : Expected.DerivativeUnique :=
  @P102.U4.sobolev_derivative_unique

theorem sobolevUnderlying_injective : Expected.UnderlyingInjective :=
  @P102.U4.sobolevUnderlying_injective

theorem sobolev_range : Expected.UnderlyingRange :=
  @P102.U4.sobolev_range

theorem sobolev_norm : Expected.SumNorm :=
  @P102.U4.sobolev_norm

theorem sobolev_complete : Expected.Banach :=
  @P102.U4.sobolev_complete

theorem sobolev_test_inclusion : Expected.SmoothInclusion :=
  P102.U4.zeroExtension_smoothInclusion

theorem sobolevZero_closure : Expected.Closure :=
  P102.U4.zeroExtension_closure

end JointAnalysis.AN11

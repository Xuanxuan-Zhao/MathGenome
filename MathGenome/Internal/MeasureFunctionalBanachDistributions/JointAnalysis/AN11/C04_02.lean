import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_02
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin

/-! Smooth approximation and zero extension (AN11-C04-02). -/
namespace JointAnalysis.AN11

theorem sobolev_smoothDensity : Expected.SobolevSmoothDensity :=
  P102.U4.meyersSerrin_smoothDensity

theorem sobolev_wholeSpaceDensity : Expected.SobolevWholeSpaceDensity :=
  P102.U4.meyersSerrin_wholeSpaceDensity

/-- The isometry acts by the open-set indicator in each derivative coordinate. -/
theorem sobolev_zeroExtension : Expected.SobolevZeroExtension := by
  intro d 𝕜 _ Ω m p _
  let E := P102.U4.sobolevZeroExtensionLI (𝕜 := 𝕜) Ω m p
  exact ⟨E, fun _ => rfl, fun _ _ => rfl, fun u => E.norm_map u⟩

end JointAnalysis.AN11

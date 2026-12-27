import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FourierInterchange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_01

namespace JointAnalysis.AN11
open P102.U4

/-- Restrict the canonical smooth extension to Schwartz functions, then
transpose the Fourier transform through this restriction. -/
theorem compactFourierRepresentation : Expected.compactFourierRepresentation := by
  intro d u h
  let T : P102.Specs.U3.Tempered d :=
    (compactExtension u h).comp (schwartzToSmooth d ℂ)
  obtain ⟨hsmooth, _, hgrowth⟩ := compactFrequency u h
  refine ⟨T, ?_, fun _ => rfl, ?_, hsmooth, hgrowth⟩
  · intro φ
    exact (compactExtension_spec u h).1 φ
  · intro ψ
    obtain ⟨hint, heq⟩ := fourierInterchange u h ψ
    exact ⟨hint, ((C03_01.dual.1 d T ψ).1).trans heq⟩

end JointAnalysis.AN11

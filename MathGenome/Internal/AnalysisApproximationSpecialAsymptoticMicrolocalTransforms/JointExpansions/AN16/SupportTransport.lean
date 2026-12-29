import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportTransport
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.DistributionPaleyWiener
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.SmoothComparison

noncomputable section
namespace JointExpansions.AN16.SupportTransport
open JointAnalysis.AN07
open JointAnalysis.AN11.Expected (Ambient)
open ExpandedFA.Fourier.DistributionPaleyWiener

abbrev wholeDistributionEquiv : Expected.wholeDistributionEquivType :=
  JointExpansions.AN16.wholeDistributionEquiv

theorem supportTransport : Expected.supportTransport := by
  intro n u
  change (coordinates n).symm '' ExpandedFA.Distributions.distributionSupport
    (distributionEquiv ℂ (Ambient n) u) = _
  rw [supportComparison, Set.image_preimage_eq _ (coordinates n).symm.surjective]
  rfl

theorem fourierLaplaceTransport : Expected.fourierLaplaceTransport := by
  intro n u h ζ
  let v : Distribution n := wholeDistributionEquiv n u
  have hv : IsCompact (euclideanSupport v) := (supportTransport u).symm ▸ h
  let L := (smoothExtension v).comp (smoothEquiv ℂ (Ambient n)).toContinuousLinearMap
  have hL : L = JointAnalysis.AN11.Expected.compactExtensionValue u h :=
    (JointAnalysis.AN11.compactExtension_spec u h).2.1 L
      (fun φ => extension n v hv (testEquiv ℂ (Ambient n) φ))
  change JointAnalysis.AN11.Expected.compactExtensionValue u h
    (JointAnalysis.AN11.planeWave ((2 * Real.pi)⁻¹ • ζ)) = _
  rw [← hL]
  rfl

end JointExpansions.AN16.SupportTransport

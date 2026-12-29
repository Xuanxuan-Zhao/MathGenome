import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Fourier.DistributionPaleyWiener
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison

noncomputable section
namespace JointExpansions.AN16
open ExpandedFA.Fourier.DistributionPaleyWiener (Distribution euclideanSupport)

def Expected.wholeDistributionEquivType :=
  (n : ℕ) → AN19.DistributionSpace (n := n) ⊤ ≃L[ℂ] Distribution n

abbrev wholeDistributionEquiv : Expected.wholeDistributionEquivType :=
  fun n => JointAnalysis.AN07.distributionEquiv ℂ (JointAnalysis.AN11.Expected.Ambient n)

def Expected.supportTransport : Prop :=
  ∀ {n : ℕ} (u : AN19.DistributionSpace (n := n) ⊤),
    euclideanSupport (wholeDistributionEquiv n u) = AN19.relativeSupport u

def Expected.fourierLaplaceTransport : Prop :=
  ∀ {n : ℕ} (u : AN19.DistributionSpace (n := n) ⊤)
    (h : IsCompact (AN19.relativeSupport u)) (ζ : ComplexEuclidean n),
    AN19.fourierLaplace u h ζ =
      ExpandedFA.Fourier.DistributionPaleyWiener.fourierLaplace
        (wholeDistributionEquiv n u) ((2 * Real.pi)⁻¹ • ζ)

end JointExpansions.AN16

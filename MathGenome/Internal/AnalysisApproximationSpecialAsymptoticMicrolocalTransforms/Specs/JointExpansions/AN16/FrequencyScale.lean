import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Fourier.DistributionPaleyWiener

open JointExpansions.AN19 MeasureTheory
open scoped FourierTransform
namespace JointExpansions.AN16.FrequencyScale.Expected

def polynomial : Prop := ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K →
  ∀ F : ComplexEuclidean n → ℂ, PolynomialExponentialType K F ↔
    ExpandedFA.Fourier.DistributionPaleyWiener.PolynomialExponentialType K
      (fun z => F ((2 * Real.pi) • z))

def rapid : Prop := ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K →
  ∀ F : ComplexEuclidean n → ℂ, RapidExponentialType K F ↔
    ExpandedFA.Fourier.PaleyWiener.RapidExponentialType K
      (fun z => F ((2 * Real.pi) • z))

def integral : Prop := ∀ {n : ℕ} (f : E n → ℂ) (z : ComplexEuclidean n),
  fourierLaplaceIntegral f ((2 * Real.pi) • z) =
    ExpandedFA.Fourier.PaleyWiener.fourierLaplace f z

def restriction : Prop := ∀ {n : ℕ} (f : E n → ℂ) (ξ : E n),
  fourierLaplaceIntegral f (ExpandedFA.Fourier.PaleyWiener.realFrequency ξ) = fourier f ξ

def schwartz : Prop := ∀ {n : ℕ} (f : SchwartzTests n) (ξ : E n),
  fourier f ((2 * Real.pi) • ξ) = (𝓕 f) ξ

def distribution : Prop := ∀ {n : ℕ} (u : DistributionSpace (n := n) ⊤)
  (h : IsCompact (relativeSupport u)) (z : ComplexEuclidean n),
  fourierLaplace u h ((2 * Real.pi) • z) = JointAnalysis.AN11.fourierLaplace u h z

def regular : Prop := ∀ {n : ℕ} (f : E n → ℂ), LocallyIntegrable f volume →
  HasCompactSupport f → ∃ h : IsCompact (relativeSupport (P102.U4.regularDistribution ⊤ f)),
    fourierLaplace (P102.U4.regularDistribution ⊤ f) h = fourierLaplaceIntegral f

end JointExpansions.AN16.FrequencyScale.Expected

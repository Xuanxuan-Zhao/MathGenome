import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FrequencyScale

open JointExpansions.AN19
open ExpandedFA.Fourier.PaleyWiener (realFrequency SmoothSupportedIn)

namespace JointExpansions.AN16.Direct.Expected

def distribution : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K →
    ∀ u : DistributionSpace (n := n) ⊤, relativeSupport u ⊆ K →
      ∃ h : IsCompact (relativeSupport u),
        Differentiable ℂ (fourierLaplace u h) ∧
        PolynomialExponentialType K (fourierLaplace u h) ∧
        ∀ ξ, fourierLaplace u h (realFrequency ξ) = compactFourier u h ξ

def smooth : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K →
    ∀ f : E n → ℂ, SmoothSupportedIn K f →
      Differentiable ℂ (fourierLaplaceIntegral f) ∧
      RapidExponentialType K (fourierLaplaceIntegral f) ∧
      ∃ h : IsCompact (relativeSupport (P102.U4.regularDistribution ⊤ f)),
        fourierLaplace (P102.U4.regularDistribution ⊤ f) h = fourierLaplaceIntegral f

def scalar : Prop :=
  (∀ (f : E 0 → ℂ) (z : ComplexEuclidean 0), fourierLaplaceIntegral f z = f 0) ∧
  (∀ u : DistributionSpace (n := 0) ⊤, ∃ h : IsCompact (relativeSupport u),
    ∃ φ : TestSpace (n := 0) ⊤, (∀ x, φ x = 1) ∧ ∀ z, fourierLaplace u h z = u φ)

end JointExpansions.AN16.Direct.Expected

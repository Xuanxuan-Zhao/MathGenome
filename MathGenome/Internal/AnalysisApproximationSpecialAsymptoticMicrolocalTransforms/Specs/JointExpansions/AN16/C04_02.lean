import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SupportData

open JointExpansions.AN19

namespace JointExpansions.AN16.Expected

def paleyWienerSchwartz : Prop :=
  ∀ {n : ℕ} {K : Set (E n)}, IsSupportSet K →
    ∀ F : ComplexEuclidean n → ℂ, Differentiable ℂ F →
      let represents := fun u : DistributionSpace (n := n) ⊤ =>
        relativeSupport u ⊆ K ∧ ∃ h : IsCompact (relativeSupport u), fourierLaplace u h = F
      ((∃ u, represents u) ↔ PolynomialExponentialType K F) ∧
      (PolynomialExponentialType K F → ∃! u, represents u)

end JointExpansions.AN16.Expected

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CompactTransform
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Fourier.SmoothPaleyWiener

namespace JointAnalysis.AN11.Expected
open P102.U4
open ExpandedFA.Fourier.PaleyWiener (supportFunction imaginaryPart)

/-- AN11-C03-06. Compactness of the distribution support follows from containment. -/
def fourierLaplaceBound : Prop :=
  ∀ {d : ℕ} (K : Set (Space d)), K.Nonempty → IsCompact K →
    ∀ u : DistributionSpace ℂ (Ambient d), relativeSupport u ⊆ K →
      ∃ h : IsCompact (relativeSupport u),
        Differentiable ℂ (fourierLaplaceValue u h) ∧
        ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z : Frequency d,
          ‖fourierLaplaceValue u h z‖ ≤ C * (1 + ‖z‖) ^ m *
            Real.exp (2 * Real.pi * supportFunction K (imaginaryPart z))

end JointAnalysis.AN11.Expected

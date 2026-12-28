import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyFourier

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace FourVolumeAnalysis.AN04.D01_10Spec
open HardySpec CircleMeasureSpec

def poisson (h : HardySpec.Circle → ℂ) (z : Disk) : ℂ :=
  ∫ t, P z (circleEquiv t) • h t ∂dm

/-- Lᵖ is expressed by representatives with equality almost everywhere.
The forward clause includes linearity, norm equality, the range constraint
and the left inverse identity at every point of the open disk. -/
def description (S : Set (Disk → ℂ)) (N : (Disk → ℂ) → ℝ) (q : ℝ≥0∞) : Prop :=
  (0 : Disk → ℂ) ∈ S ∧
  HardyFourierSpec.forward S N q ∧
  (∀ f ∈ S, ∀ g ∈ S, HardySpec.star f =ᵐ[dm] HardySpec.star g → f = g) ∧
  (∀ h g, h =ᵐ[dm] g → poisson h = poisson g) ∧
  ∀ h, MemLp h q dm → (∀ k : ℤ, k < 0 → fourierCoeff h k = 0) →
    poisson h ∈ S ∧ HardySpec.star (poisson h) =ᵐ[dm] h

def boundaryIsometry : Prop :=
  (∀ p : ℝ, 1 ≤ p → description (Hp p) (hpNorm p) (ENNReal.ofReal p)) ∧
  description HInf hInfNorm ∞

end FourVolumeAnalysis.AN04.D01_10Spec

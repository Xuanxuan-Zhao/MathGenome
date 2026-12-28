import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Diffeomorphism

open D04
namespace Specs.FourVolumeAnalysis.AN02

/-- The open image and global inverse in the completed Lebesgue Jacobian theorem. -/
def injective_chart : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {φ : E n → E n},
    IsOpen U → Set.InjOn φ U → ContDiffOn ℝ 1 φ U →
    (∀ x ∈ U, (fderiv ℝ φ x).det ≠ 0) →
    IsOpen (φ '' U) ∧ ∃ p : OpenPartialHomeomorph (E n) (E n),
      IsC1DiffeomorphismValue U (φ '' U) p ∧ ⇑p = φ

end Specs.FourVolumeAnalysis.AN02

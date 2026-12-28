import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CircleMeasure

open MeasureTheory
open scoped ENNReal
namespace FourVolumeAnalysis.AN04.HardyFourierSpec
open HardySpec CircleMeasureSpec

/-- Linearity is expressed on representatives modulo equality almost everywhere. -/
def forward (S : Set (Disk → ℂ)) (N : (Disk → ℂ) → ℝ) (q : ℝ≥0∞) : Prop :=
  (∀ f ∈ S, ∀ g ∈ S, ∀ c : ℂ,
    c • f + g ∈ S ∧
    HardySpec.star (c • f + g) =ᵐ[dm] c • HardySpec.star f + HardySpec.star g) ∧
  ∀ f ∈ S, MemLp (HardySpec.star f) q dm ∧
    boundaryNorm q (HardySpec.star f) = ENNReal.ofReal (N f) ∧
    (∀ k : ℤ, k < 0 → fourierCoeff (HardySpec.star f) k = 0) ∧
    ∀ z : Disk, f z = ∫ t, P z (circleEquiv t) • HardySpec.star f t ∂dm

def boundaryEmbedding : Prop :=
  (∀ p : ℝ, 1 ≤ p → forward (Hp p) (hpNorm p) (ENNReal.ofReal p)) ∧
  forward HInf hInfNorm ∞

end FourVolumeAnalysis.AN04.HardyFourierSpec

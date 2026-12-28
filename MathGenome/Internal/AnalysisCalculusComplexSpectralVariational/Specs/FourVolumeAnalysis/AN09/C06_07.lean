import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ClassicalDuhamel
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.BoundedPerturbation

open ExpandedFA ExpandedFA.Semigroups C0SemigroupSpec BoundedPerturbationSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.BoundedPerturbationSpec

/-- The given estimate is used directly, including on the zero space. -/
def statement : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (A : Unbounded.Operator 𝕜 X X) (T : C0Semigroup 𝕜 X)
    (B : X →L[𝕜] X) (M ω : ℝ),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    generatesValue A T →
    (∀ t : ℝ≥0, ‖T.operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) →
    ∃ S : C0Semigroup 𝕜 X, generatesValue (boundedSum A B) S ∧
      (∀ (t : ℝ≥0) (x : X), S.operators t x = T.operators t x +
        ∫ s in (0 : ℝ)..(t : ℝ), T.operators ((t : ℝ) - s).toNNReal
          (B (S.operators s.toNNReal x))) ∧
      ∀ t : ℝ≥0, ‖S.operators t‖ ≤ M * Real.exp ((ω + M * ‖B‖) * (t : ℝ))

end FourVolumeAnalysis.AN09.BoundedPerturbationSpec

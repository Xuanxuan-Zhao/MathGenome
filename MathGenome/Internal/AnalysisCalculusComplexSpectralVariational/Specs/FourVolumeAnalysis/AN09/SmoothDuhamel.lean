import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.MildBounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_01

open Set ExpandedFA.Semigroups C0SemigroupSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.SmoothDuhamelSpec

def convolutionDerivative : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < b →
    ∀ f : ℝ → X,
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let I := Icc (0 : ℝ) (b : ℝ)
    ContDiffOn ℝ 1 f I →
    ∀ t ∈ I, HasDerivWithinAt
      (fun r => ∫ s in (0 : ℝ)..r, T.operators (r - s).toNNReal (f s))
      (MildSpec.duhamel T (f 0) (derivWithin f I) t) I t

def classical : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < b →
    ∀ (x : (generatorValue T).domain) (f : ℝ → X),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let I := Icc (0 : ℝ) (b : ℝ)
    let u := MildSpec.duhamel T x f
    ContDiffOn ℝ 1 f I →
    MildSpec.IsClassicalSolution T b x f u ∧
    ∃ h : ∀ t : I, u t ∈ (generatorValue T).domain,
      (∀ t : I, generatorValue T ⟨u t, h t⟩ = derivWithin u I t - f t) ∧
      Continuous (fun t : I => GraphSpec.graphPoint (generatorValue T) ⟨u t, h t⟩)

end FourVolumeAnalysis.AN09.SmoothDuhamelSpec

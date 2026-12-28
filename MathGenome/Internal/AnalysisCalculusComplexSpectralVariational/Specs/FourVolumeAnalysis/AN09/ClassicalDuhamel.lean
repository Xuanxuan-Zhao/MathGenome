import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GeneratorLaws

open ExpandedFA.Semigroups C0SemigroupSpec Set

namespace FourVolumeAnalysis.AN09.ClassicalDuhamelSpec

/-- The equation with derivatives relative to the closed interval suffices.
No separate continuity of the derivative is needed. -/
def formula : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ) (z g : ℝ → X),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ContinuousOn g (Icc 0 b) →
    (∀ s ∈ Icc 0 b, ∃ h : z s ∈ (generatorValue T).domain,
      HasDerivWithinAt z (generatorValue T ⟨z s, h⟩ + g s) (Icc 0 b) s) →
    ∀ t ∈ Icc 0 b, z t = T.operators t.toNNReal (z 0) +
      ∫ s in (0 : ℝ)..t, T.operators (t - s).toNNReal (g s)

def homogeneous : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ) (z : ℝ → X),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    (∀ s ∈ Icc 0 b, ∃ h : z s ∈ (generatorValue T).domain,
      HasDerivWithinAt z (generatorValue T ⟨z s, h⟩) (Icc 0 b) s) →
    (∀ t ∈ Icc 0 b, z t = T.operators t.toNNReal (z 0)) ∧
    (z 0 = 0 → ∀ t ∈ Icc 0 b, z t = 0)

end FourVolumeAnalysis.AN09.ClassicalDuhamelSpec

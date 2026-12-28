import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SmoothDuhamel

open Set MeasureTheory ExpandedFA.Semigroups C0SemigroupSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.DuhamelSpec
open MildSpec
open InhomogeneousEvolutionSpec (supNorm intervalBound)

/-- AN09 4.6. The formula and weak identities are on the closed interval.
Regularity hypotheses on representatives enter only the classical implications. -/
def solutionConcepts : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ≥0), 0 < b →
    ∀ (x : X) (f : ℝ → X),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let I := Icc (0 : ℝ) (b : ℝ)
    let A := generatorValue T
    let u := duhamel T x f
    IntegrableOn f I →
    (IsMildSolution T b x f u ∧ u 0 = x) ∧
    (∀ (y : X) (g v w : ℝ → X), IsMildSolution T b x f v →
      IsMildSolution T b y g w →
      supNorm b (fun t => v t - w t) ≤
        intervalBound T b * (‖x - y‖ + ∫ s in (0 : ℝ)..(b : ℝ), ‖f s - g s‖)) ∧
    (∀ v : ℝ → X, IsWeakSolution T b x f v ↔ EqOn v u I) ∧
    (x ∈ A.domain → ContDiffOn ℝ 1 f I → IsClassicalSolution T b x f u) ∧
    (ContinuousOn f I → ∀ v : ℝ → X, IsClassicalSolution T b x f v →
      IsMildSolution T b x f v ∧
      ∃ h : ∀ t : I, v t ∈ A.domain,
        (∀ t : I, A ⟨v t, h t⟩ = derivWithin v I t - f t) ∧
        Continuous (fun t : I => GraphSpec.graphPoint A ⟨v t, h t⟩)) ∧
    (IsClassicalSolution T b x 0 (duhamel T x 0) ↔ x ∈ A.domain)

end FourVolumeAnalysis.AN09.DuhamelSpec

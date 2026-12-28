import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.GeneratorLaws
import Mathlib.Analysis.SpecialFunctions.Exponential

open Filter Topology ExpandedFA.Semigroups C0SemigroupSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.UniformSpec

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

def represents (T : C0Semigroup 𝕜 X) (A : X →L[𝕜] X) : Prop :=
  ∀ x : X, ∃ hx : x ∈ (generatorValue T).domain, generatorValue T ⟨x, hx⟩ = A x

def normContinuous (T : C0Semigroup 𝕜 X) : Prop :=
  Tendsto (fun t : ℝ => T.operators t.toNNReal) (𝓝[>] 0) (𝓝 1)

def characterization : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X),
    (normContinuous T ↔ ∃ A, represents T A) ∧
    ∀ A, represents T A → ∀ t : ℝ≥0,
      T.operators t = NormedSpace.exp (algebraMap ℝ 𝕜 (t : ℝ) • A)

end FourVolumeAnalysis.AN09.UniformSpec

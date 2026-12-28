import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_01
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter ExpandedFA.Unbounded OperatorDomainsSpec ExpandedFA.Semigroups
open scoped NNReal

namespace FourVolumeAnalysis.AN09.GenerationSpec

def characterization : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (A : Operator 𝕜 X X) (M ω : ℝ),
    1 ≤ M → Dense (A.domain : Set X) → A.IsClosed →
    ((∃ T : C0Semigroup 𝕜 X, C0SemigroupSpec.generatorValue T = A ∧
      ∀ t : ℝ≥0, ‖T.operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) ↔
      (∀ r : ℝ, ω < r → algebraMap ℝ 𝕜 r ∈ GraphSpec.resolventSet A) ∧
      ∀ r : ℝ, ω < r → ∀ n : ℕ,
        ‖resolventValue (algebraMap ℝ 𝕜 r) A ^ (n + 1)‖ ≤ M / (r - ω) ^ (n + 1))

def approximation : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (A : Operator 𝕜 X X) (M : ℝ) (T : C0Semigroup 𝕜 X),
    1 ≤ M → Dense (A.domain : Set X) → A.IsClosed →
    C0SemigroupSpec.generatorValue T = A → (∀ t, ‖T.operators t‖ ≤ M) →
    ∀ (x : X) (b : ℝ), 0 ≤ b →
      TendstoUniformlyOn
        (fun r t : ℝ => NormedSpace.exp (algebraMap ℝ 𝕜 t •
          ((algebraMap ℝ 𝕜 r) ^ 2 • resolventValue (algebraMap ℝ 𝕜 r) A -
            algebraMap ℝ 𝕜 r • ContinuousLinearMap.id 𝕜 X)) x)
        (fun t : ℝ => T.operators t.toNNReal x) atTop (Set.Icc 0 b)

/-- Submultiplicativity alone gives a power of the numerator. -/
def firstBound : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (R : X →L[𝕜] X) (M ω r : ℝ), ‖R‖ ≤ M / (r - ω) →
    ∀ n : ℕ, ‖R ^ (n + 1)‖ ≤ M ^ (n + 1) / (r - ω) ^ (n + 1)

def contractionBound : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (A : Operator 𝕜 X X) (ω r : ℝ), ω < r →
    ‖resolventValue (algebraMap ℝ 𝕜 r) A‖ ≤ 1 / (r - ω) →
    ∀ n : ℕ, ‖resolventValue (algebraMap ℝ 𝕜 r) A ^ (n + 1)‖ ≤ 1 / (r - ω) ^ (n + 1)

end FourVolumeAnalysis.AN09.GenerationSpec

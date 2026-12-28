import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.C0SemigroupAndGenerator

open Filter Topology ExpandedFA.Semigroups C0SemigroupSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.SemigroupSpec

def familyType :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], (ℝ≥0 → X →L[𝕜] X) → Prop

def IsC0Family {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (F : ℝ≥0 → X →L[𝕜] X) : Prop :=
  F 0 = ContinuousLinearMap.id 𝕜 X ∧
  (∀ t s, F (t + s) = (F t).comp (F s)) ∧
  ∀ x, Continuous (fun t => F t x)

/-- The families in Definition 4.1 are exactly the underlying operator
families of the canonical bundles, which require continuity only at zero. -/
def familyIff : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (F : ℝ≥0 → X →L[𝕜] X),
    IsC0Family F ↔ ∃ T : C0Semigroup 𝕜 X, T.operators = F

/-- The canonical partial linear operator has the entire right derivative
domain and acts there by the right norm limit. -/
def generatorLaws : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X),
    (∀ x : X, x ∈ (generatorValue T).domain ↔ ∃ y : X,
      Tendsto (fun h : ℝ => (algebraMap ℝ 𝕜 h)⁻¹ • (T.operators h.toNNReal x - x))
        (𝓝[>] 0) (𝓝 y)) ∧
    ∀ x : (generatorValue T).domain,
      Tendsto (fun h : ℝ => (algebraMap ℝ 𝕜 h)⁻¹ • (T.operators h.toNNReal x - (x : X)))
        (𝓝[>] 0) (𝓝 (generatorValue T x))

end FourVolumeAnalysis.AN09.SemigroupSpec

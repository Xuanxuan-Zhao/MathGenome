import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.SemigroupGrowthAndGenerator

open ExpandedFA.Semigroups C0SemigroupSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.GeneratorLawsSpec

def growthAndGraph : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X),
    (∃ M ω : ℝ, exponentialBoundValue T M ω) ∧
    IsClosed ((generatorValue T).graph : Set (X × X)) ∧
    Dense ((generatorValue T).domain : Set X)

def integratedOrbit : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (t : ℝ≥0) (x : X),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let u := ∫ s in (0 : ℝ)..(t : ℝ), T.operators s.toNNReal x
    ∃ hu : u ∈ (generatorValue T).domain,
      generatorValue T ⟨u, hu⟩ = T.operators t x - x

/-- Differentiation on the half-line gives the right derivative at zero. -/
def orbitDerivative : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (x : (generatorValue T).domain),
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∀ t : ℝ, 0 ≤ t →
      ∃ h : T.operators t.toNNReal x ∈ (generatorValue T).domain,
        generatorValue T ⟨_, h⟩ = T.operators t.toNNReal (generatorValue T x) ∧
        HasDerivWithinAt (fun s : ℝ => T.operators s.toNNReal x)
          (T.operators t.toNNReal (generatorValue T x)) (Set.Ici 0) t

def uniqueness : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (S T : C0Semigroup 𝕜 X),
    (generatorValue S).graph = (generatorValue T).graph → S = T

end FourVolumeAnalysis.AN09.GeneratorLawsSpec

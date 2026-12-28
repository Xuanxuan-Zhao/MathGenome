import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.DualGraph
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.InhomogeneousEvolution

/-! AN09, Theorem 4.6. Curves are ambient representatives restricted to
[0,b]. Lebesgue integrability on this interval ignores both endpoints.
Only the classical equation tests point values of the forcing. -/
noncomputable section
open Set MeasureTheory ExpandedFA.Semigroups C0SemigroupSpec
open ExpandedFA.Unbounded.BanachAdjointSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09.MildSpec

def formulaType :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], C0Semigroup 𝕜 X → X → (ℝ → X) → ℝ → X

def solutionType :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], C0Semigroup 𝕜 X → ℝ≥0 → X → (ℝ → X) → (ℝ → X) → Prop

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]
local instance : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X

/-- The orbit plus the Bochner convolution, used for nonnegative times. -/
def duhamel (T : C0Semigroup 𝕜 X) (x : X) (f : ℝ → X) (t : ℝ) : X :=
  T.operators t.toNNReal x + ∫ s in (0 : ℝ)..t, T.operators (t - s).toNNReal (f s)

def IsMildSolution (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X) (f u : ℝ → X) : Prop :=
  0 < b ∧ IntegrableOn f (Icc 0 (b : ℝ)) ∧
  ContinuousOn u (Icc 0 (b : ℝ)) ∧ EqOn u (duhamel T x f) (Icc 0 (b : ℝ))

def IsWeakSolution (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X) (f u : ℝ → X) : Prop :=
  0 < b ∧ IntegrableOn f (Icc 0 (b : ℝ)) ∧ ContinuousOn u (Icc 0 (b : ℝ)) ∧
  ∀ ℓ : (adjointValue (generatorValue T)).domain, ∀ t ∈ Icc 0 (b : ℝ),
    (ℓ : X →L[𝕜] 𝕜) (u t - x) =
      ∫ s in (0 : ℝ)..t, adjointValue (generatorValue T) ℓ (u s) + (ℓ : X →L[𝕜] 𝕜) (f s)

/-- Time differentiation is real and in the norm of X, including at 0 and b. -/
def IsClassicalSolution (T : C0Semigroup 𝕜 X) (b : ℝ≥0) (x : X) (f u : ℝ → X) : Prop :=
  0 < b ∧ u 0 = x ∧ ContDiffOn ℝ 1 u (Icc 0 (b : ℝ)) ∧
  ∀ t ∈ Icc 0 (b : ℝ), ∃ h : u t ∈ (generatorValue T).domain,
    HasDerivWithinAt u (generatorValue T ⟨u t, h⟩ + f t) (Icc 0 (b : ℝ)) t

end FourVolumeAnalysis.AN09.MildSpec

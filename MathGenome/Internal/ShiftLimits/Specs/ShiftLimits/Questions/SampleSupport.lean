import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.GrowingTests

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Asymptotics

namespace ShiftLimits.SampleSupportSpec

noncomputable section

/-- The Liouville signs are encoded by bits, with zero representing (+1). -/
def liouvilleBlockEntropy (N : ℕ+) (m : ℕ) : ℝ :=
  GrowingTestsSpec.blockEntropy (GrowingTestsSpec.liouvilleBitWord 1 · 0) N m

def liouvilleSampleLaw (N : ℕ+) (m : ℕ) : ProbabilityMeasure (Fin m → ZMod 2) :=
  (ProcessSpec.uniformPrefix N).map (GrowingTestsSpec.liouvilleBitWord m)

def fairWordLaw (m : ℕ) : ProbabilityMeasure (Fin m → ZMod 2) :=
  ⟨uniformOn Set.univ, isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty⟩

/-- Total variation distance in the convention taking values between zero and one. -/
def wordTotalVariation {m : ℕ} (μ ν : ProbabilityMeasure (Fin m → ZMod 2)) : ℝ :=
  ⨆ s : Set (Fin m → ZMod 2), |(μ : Measure _).real s - (ν : Measure _).real s|

def longWordLength (N : ℕ+) : ℕ := 2 * ⌈GrowingTestsSpec.logSampleSize N⌉₊

def liouvilleEntropyDeficit (N : ℕ+) (m : ℕ) : ℝ :=
  min (m : ℝ) (GrowingTestsSpec.logSampleSize N) - liouvilleBlockEntropy N m

def liouvilleBitDecodesStatement : Prop :=
  ∀ (m n : ℕ) (i : Fin m), 0 < n →
    ArithmeticFunction.liouville (n + i.val) =
      if GrowingTestsSpec.liouvilleBitWord m n i = 0 then 1 else -1

def liouvilleSampleTotalVariationLowerStatement : Prop :=
  ∀ N : ℕ+, 1 - 1 / ((N : ℕ) : ℝ) ≤
    wordTotalVariation (liouvilleSampleLaw N (longWordLength N)) (fairWordLaw (longWordLength N))

def liouvilleSampleTotalVariationLimitStatement : Prop :=
  Tendsto (fun N : ℕ+ => wordTotalVariation (liouvilleSampleLaw N (longWordLength N))
    (fairWordLaw (longWordLength N))) atTop (𝓝 1)

def liouvilleBlockEntropyUpperStatement : Prop :=
  ∀ (N : ℕ+) (m : ℕ), liouvilleBlockEntropy N m ≤ min (m : ℝ) (GrowingTestsSpec.logSampleSize N)

def liouvilleBlockEntropyIncrementStatement : Prop :=
  ∀ (N : ℕ+) (m : ℕ),
    0 ≤ liouvilleBlockEntropy N (m + 1) - liouvilleBlockEntropy N m ∧
      liouvilleBlockEntropy N (m + 1) - liouvilleBlockEntropy N m ≤ 1

def liouvilleBlockEntropyUniformStatement : Prop :=
  (fun N : ℕ+ => liouvilleEntropyDeficit N ⌊GrowingTestsSpec.logSampleSize N⌋₊)
      =o[atTop] GrowingTestsSpec.logSampleSize →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ+ in atTop,
      ∀ m : ℕ, |liouvilleEntropyDeficit N m| ≤ ε * GrowingTestsSpec.logSampleSize N

end

end ShiftLimits.SampleSupportSpec

import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BadConvolution

open Filter MeasureTheory
open ShiftLimits.ProcessSpec
open scoped Topology

namespace ArithmeticShiftLaws.WeakNonclosureSpec

noncomputable section

/-- The common background alphabet, with the product topology and field. -/
abbrev Alphabet := ℕ → Bool

/-- One independent row of fair bits for each period, plus one for the limit. -/
abbrev Samples := Option ℕ → Path Bool

def sampleLaw : ProbabilityMeasure Samples :=
  ⟨Measure.infinitePi (fun _ : Option ℕ => (BadConvolutionSpec.bitLaw : Measure (Path Bool))),
    inferInstance⟩

/-- Centered representative modulo the positive period `2 * n + 1`. -/
def representative (n : ℕ) (j : ℤ) : ℤ :=
  (j + (n : ℤ)) % (2 * (n : ℤ) + 1) - (n : ℤ)

def background (x : Samples) : Path Alphabet :=
  fun j n => x (some n) (representative n j)

def approximatingPath (n : ℕ) (x : Samples) : Path (Alphabet × Fin 4) :=
  pairPaths (background x) (BadConvolutionSpec.pairCode (fun j => background x j n))

def limitingPath (x : Samples) : Path (Alphabet × Fin 4) :=
  pairPaths (background x) (BadConvolutionSpec.pairCode (x none))

/-- Realize the limit and every approximant with the very same background path. -/
def simultaneousPath (x : Samples) : Path (Alphabet × (Option ℕ → Fin 4)) :=
  fun j => (background x j, fun i =>
    i.elim (limitingPath x j).2 (fun n => (approximatingPath n x j).2))

def approximatingLaw (n : ℕ) : ProcessLaw (Alphabet × Fin 4) :=
  sampleLaw.map (approximatingPath n)

def limitingLaw : ProcessLaw (Alphabet × Fin 4) :=
  sampleLaw.map limitingPath

/-- Joint weak nonclosure over a common zero-entropy background, and weak
nonclosure of the observed laws on the four-letter alphabet. -/
def Statement.{v} : Prop :=
  Stationary (sampleLaw.map simultaneousPath) ∧
  (∀ n, firstProcessMarginal (approximatingLaw n) = sampleLaw.map background ∧
    ∃ K, ConditionalLawSpec.isConditionalProductJoiningValue (approximatingLaw n) K) ∧
  Stationary limitingLaw ∧
  firstProcessMarginal limitingLaw = sampleLaw.map background ∧
  Tendsto approximatingLaw atTop (𝓝 limitingLaw) ∧
  Tendsto (fun n => secondProcessMarginal (approximatingLaw n)) atTop
    (𝓝 (secondProcessMarginal limitingLaw)) ∧
  secondProcessMarginal limitingLaw = BadConvolutionSpec.pairLaw ∧
  (¬ ConditionalLawSpec.hasConditionalProductValue.{0,v} (secondProcessMarginal limitingLaw))

end

end ArithmeticShiftLaws.WeakNonclosureSpec

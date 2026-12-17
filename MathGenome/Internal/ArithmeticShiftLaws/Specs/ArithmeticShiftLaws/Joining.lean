import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EntropyRates
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

open MeasureTheory
open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec ShiftLimits.PastRateSpec

namespace ArithmeticShiftLaws.JoiningSpecs

/-- The information in the entire second (background) path. -/
abbrev backgroundField {B A : Type*} [MeasurableSpace A] :
    MeasurableSpace (Path (B × A)) :=
  MeasurableSpace.comap (fun x : Path (B × A) => fun i => (x i).2)
    (inferInstance : MeasurableSpace (Path A))

/-- The information in the first path strictly before the indicated site. -/
abbrev observedPast {B A : Type*} [MeasurableSpace B] (k : ℤ) :
    MeasurableSpace (Path (B × A)) :=
  ⨆ i : {i : ℤ // i < k}, MeasurableSpace.comap
    (fun x : Path (B × A) => (x i).1) inferInstance

/-- Conditioning on the strict observed past and the whole zero-entropy
background leaves the one-site conditional entropy equal to the observed rate. -/
def RateGivenBackground : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (μ : ProcessLaw (B × A)), Stationary μ →
    processEntropy (secondProcessMarginal μ) = 0 →
    conditionalEntropyBits (μ : Measure (Path (B × A)))
      (observedPast 0 ⊔ backgroundField) (fun x => (x 0).1) =
      entropyRate (firstProcessMarginal μ)

/-- Conditional entropy of the observed block at sites 1 through l given the
whole background is at least l times the observed entropy rate. -/
def BlockGivenBackground : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (μ : ProcessLaw (B × A)), Stationary μ →
    processEntropy (secondProcessMarginal μ) = 0 →
    ∀ l : ℕ, (l : ℝ) * entropyRate (firstProcessMarginal μ) ≤
      conditionalEntropyBits (μ : Measure (Path (B × A))) backgroundField
        (fun x : Path (B × A) => window 1 l (fun i => (x i).1))

/-- The same two conclusions on the completed joint probability space. -/
def CompletedJoining : Prop :=
  ∀ {B A : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
    (μ : ProcessLaw (B × A)), Stationary μ →
    processEntropy (secondProcessMarginal μ) = 0 →
    let P : Measure (Path (B × A)) := μ
    let M : Measure (NullMeasurableSpace (Path (B × A)) P) := P.completion
    let h := entropyRate (firstProcessMarginal μ)
    conditionalEntropyBits M
      (@ComplexShiftLimits.EntropySpec.completedField (Path (B × A)) MeasurableSpace.pi P (observedPast 0 ⊔ backgroundField))
      (fun x => (x 0).1) = h ∧
    ∀ l : ℕ, (l : ℝ) * h ≤
      conditionalEntropyBits M (@ComplexShiftLimits.EntropySpec.completedField (Path (B × A)) MeasurableSpace.pi P backgroundField)
        (fun x => window 1 l (fun i => (x i).1))

end ArithmeticShiftLaws.JoiningSpecs

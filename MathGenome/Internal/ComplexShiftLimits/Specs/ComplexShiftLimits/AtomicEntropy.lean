import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.AtomicEntropySpec

/-- Atomic entropy is measurable for the evaluation σ-algebra on laws. -/
def MeasurableInLaw : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E],
    Measurable (EntropySpec.atomicEntropy : ProbabilityMeasure E → ℝ≥0∞)

/-- The positive singleton masses form a countable family. On full atomic mass
the entropy is their Shannon sum in bits. Any remaining mass gives infinite entropy. -/
def ShannonAtoms : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] (ν : ProbabilityMeasure E),
    let atoms : Set E := {x | (ν : Measure E) {x} ≠ 0}
    atoms.Countable ∧
    ((ν : Measure E) atoms = 1 →
      EntropySpec.atomicEntropy ν =
        ∑' x : atoms, ENNReal.ofReal
          (-((ν : Measure E) {(x : E)}).toReal *
            Real.logb 2 ((ν : Measure E) {(x : E)}).toReal)) ∧
    ((ν : Measure E) atoms < 1 → EntropySpec.atomicEntropy ν = ⊤)

/-- Every measurable finite quantization has entropy at most the atomic entropy. -/
def FiniteTestBound : Prop :=
  ∀ {E A : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (ν : ProbabilityMeasure E) (q : E → A), Measurable q →
      ENNReal.ofReal (ShiftLimits.EntropySpec.letterEntropyBits (ν : Measure E) q) ≤
        EntropySpec.atomicEntropy ν

/-- For every refining sequence of finite quantizations separating points, the
finite entropies increase to atomic entropy, allowing an infinite limit. -/
def RefiningLimit : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (ν : ProbabilityMeasure E) {A : ℕ → Type*}
    [∀ n, MeasurableSpace (A n)] [∀ n, MeasurableSingletonClass (A n)] [∀ n, Finite (A n)]
    (q : ∀ n, E → A n), (∀ n, Measurable (q n)) →
    (∀ ⦃n m : ℕ⦄, n ≤ m → ∀ ⦃x y : E⦄, q m x = q m y → q n x = q n y) →
    (∀ ⦃x y : E⦄, (∀ n, q n x = q n y) → x = y) →
    let H := fun n ↦ ENNReal.ofReal
      (ShiftLimits.EntropySpec.letterEntropyBits (ν : Measure E) (q n))
    Monotone H ∧ Tendsto H atTop (𝓝 (EntropySpec.atomicEntropy ν))

/-- A measurable embedding preserves the entropy of a law under pushforward. -/
def EmbeddingInvariant : Prop :=
  ∀ {E F : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace F] [StandardBorelSpace F]
    (ν : ProbabilityMeasure E) {f : E → F}, MeasurableEmbedding f →
      EntropySpec.atomicEntropy (ν.map f) = EntropySpec.atomicEntropy ν

/-- Atomic entropy vanishes exactly for point masses. -/
def ZeroIffDirac : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] (ν : ProbabilityMeasure E),
    EntropySpec.atomicEntropy ν = 0 ↔ ∃ x : E, (ν : Measure E) = Measure.dirac x

end ComplexShiftLimits.AtomicEntropySpec

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionOnKernel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EntropyFacts

open MeasureTheory
open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary pairPaths)
open ShiftLimits.EntropySpec (letterEntropyBits conditionalEntropyGivenBits)
open ComplexShiftLimits.EntropySpec

namespace ComplexShiftLimits.KernelEntropy.Specs

/-- Block on the sites `1, …, n`, including the empty block. -/
def block {D : Type*} (n : ℕ) (x : Path D) (i : Fin n) : D :=
  x ((i : ℕ) + 1)

/-- The block of a finite symbol quantization has additive conditional entropy
given the kernel path. -/
def BlockAdditivity : Prop :=
  ∀ {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ (b : E → B), Measurable b → ∀ n : ℕ,
    let P : Measure (Path (A × E)) := μ
    let M := completedLaw μ
    let k₀ := @completedField (Path (A × E)) MeasurableSpace.pi P
      (MeasurableSpace.comap (fun x => K x 0) inferInstance)
    let k := @kernelField (Path (A × E)) E MeasurableSpace.pi _ P K
    let Y : @NullMeasurableSpace (Path (A × E)) MeasurableSpace.pi P → Path B := fun x i => b (x i).2
    conditionalEntropyBits (m := NullMeasurableSpace.instMeasurableSpace (m0 := MeasurableSpace.pi) (μ := P)) M k (block n ∘ Y) =
      (n : ℝ) * conditionalEntropyBits (m := NullMeasurableSpace.instMeasurableSpace (m0 := MeasurableSpace.pi) (μ := P)) M
        k₀
        (fun x => Y x 0)

/-- The block comparison for any finite jointly stationary auxiliary process. -/
def BlockComparison : Prop :=
  ∀ {Ω B C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    (P : ProbabilityMeasure Ω) (Y : Ω → Path B) (Z : Ω → Path C),
    Measurable Y → Measurable Z →
    Stationary (P.map (fun x => pairPaths (Y x) (Z x))) → ∀ n : ℕ,
    letterEntropyBits (P : Measure Ω) (block n ∘ Y) ≤
      letterEntropyBits (P : Measure Ω) (block n ∘ Z) +
        (n : ℝ) * conditionalEntropyGivenBits (P : Measure Ω) (fun x => Y x 0) (fun x => Z x 0)

/-- In a stationary joining, a countably generated zero-entropy observer
bounds the finite observation's rate by its one-site conditional entropy.
The observer's alphabet can itself be a path space. -/
def RateLeObserver : Prop :=
  ∀ {Ω B D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace D] [MeasurableSpace.CountablyGenerated D]
    (P : ProbabilityMeasure Ω) (Y : Ω → Path B) (Z : Ω → Path D),
    Measurable Y → Measurable Z →
    Stationary (P.map (fun x => pairPaths (Y x) (Z x))) →
    processEntropy (P.map Z) = 0 →
    entropyRate (P.map Y) ≤ conditionalEntropyBits (P : Measure Ω)
      (MeasurableSpace.comap (fun x => Z x 0) inferInstance) (fun x => Y x 0)

/-- The finite entropy rate agrees with each of the three specified
conditional entropies, with all fields taken modulo null sets. -/
def FiniteEntropyIdentity : Prop :=
  ∀ {A E B : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E)),
    RecoveryHypotheses μ K → ∀ (b : E → B), Measurable b →
    let P : Measure (Path (A × E)) := μ
    let M := completedLaw μ
    let k₀ := @completedField (Path (A × E)) MeasurableSpace.pi P
      (MeasurableSpace.comap (fun x => K x 0) inferInstance)
    let k := @kernelField (Path (A × E)) E MeasurableSpace.pi _ P K
    let Y : @NullMeasurableSpace (Path (A × E)) MeasurableSpace.pi P → Path B := fun x i => b (x i).2
    let past := @observedField (Path (A × E)) B MeasurableSpace.pi _ P Y {i | i < 0}
    let h := entropyRate (@ProbabilityMeasure.map _ _ (NullMeasurableSpace.instMeasurableSpace (m0 := MeasurableSpace.pi) (μ := P)) _ M Y)
    h = conditionalEntropyBits (m := NullMeasurableSpace.instMeasurableSpace (m0 := MeasurableSpace.pi) (μ := P)) M past (fun x => Y x 0) ∧
    h = conditionalEntropyBits (m := NullMeasurableSpace.instMeasurableSpace (m0 := MeasurableSpace.pi) (μ := P)) M
      k₀
      (fun x => Y x 0) ∧
    h = conditionalEntropyBits (m := NullMeasurableSpace.instMeasurableSpace (m0 := MeasurableSpace.pi) (μ := P)) M (k ⊔ past) (fun x => Y x 0)

end ComplexShiftLimits.KernelEntropy.Specs

import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Entropy
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ShiftLimits.EntropyEqualitySpec

open EntropySpec

section Pair

def conditionalMutualInformationBoundsStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
  {A : Ω → α} {B : Ω → β},
  G ≤ m → Measurable[m] A → Measurable[m] B →
    0 ≤ conditionalMutualInformationBits (m := m) μ G A B ∧
      conditionalMutualInformationBits (m := m) μ G A B ≤ conditionalEntropyBits (m := m) μ G B

def conditionalMutualInformationSymmStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
  {A : Ω → α} {B : Ω → β},
  G ≤ m → Measurable[m] A → Measurable[m] B →
    conditionalMutualInformationBits (m := m) μ G A B = conditionalMutualInformationBits (m := m) μ G B A

def conditionalMutualInformationChainRuleStatement : Prop :=
  ∀ {Ω α β γ : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  [mc : MeasurableSpace γ] [MeasurableSingletonClass γ] [Finite γ]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
  {A : Ω → α} {B : Ω → β} {C : Ω → γ},
  G ≤ m → Measurable[m] A → Measurable[m] B → Measurable[m] C →
    conditionalMutualInformationBits (m := m) μ G A (fun x => (B x, C x)) =
      conditionalMutualInformationBits (m := m) μ G A B +
        conditionalMutualInformationBits (m := m) μ (G ⊔ mb.comap B) A C

def conditionalMutualInformationDataProcessingStatement : Prop :=
  ∀ {Ω α β δ ε : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  [MeasurableSpace δ] [MeasurableSingletonClass δ] [Finite δ]
  [MeasurableSpace ε] [MeasurableSingletonClass ε] [Finite ε]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
  {A : Ω → α} {B : Ω → β} {f : α → δ} {g : β → ε},
  G ≤ m → Measurable[m] A → Measurable[m] B → Measurable f → Measurable g →
    conditionalMutualInformationBits (m := m) μ G (f ∘ A) (g ∘ B) ≤
      conditionalMutualInformationBits (m := m) μ G A B

def mutualInformationNonnegStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {A : Ω → α} {B : Ω → β},
  Measurable[m] A → Measurable[m] B → 0 ≤ mutualInformationBits μ A B

def mutualInformationZeroIffStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {A : Ω → α} {B : Ω → β},
  Measurable[m] A → Measurable[m] B →
    (mutualInformationBits μ A B = 0 ↔
      μ.map (fun x => (A x, B x)) = (μ.map A).prod (μ.map B))

def mutualInformationDataProcessingStatement : Prop :=
  ∀ {Ω α β δ ε : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  [MeasurableSpace δ] [MeasurableSingletonClass δ] [Finite δ]
  [MeasurableSpace ε] [MeasurableSingletonClass ε] [Finite ε]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {A : Ω → α} {B : Ω → β} {f : α → δ} {g : β → ε},
  Measurable[m] A → Measurable[m] B → Measurable f → Measurable g →
    mutualInformationBits μ (f ∘ A) (g ∘ B) ≤ mutualInformationBits μ A B

def letterEntropyProdStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω]
  [ma : MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
  [mb : MeasurableSpace β] [MeasurableSingletonClass β] [Finite β]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  {A : Ω → α} {B : Ω → β},
  Measurable[m] A → Measurable[m] B → IndepFun A B μ →
    letterEntropyBits μ (fun x => (A x, B x)) =
      letterEntropyBits μ A + letterEntropyBits μ B

end Pair

section Word

/-- Conditional independence tested on the atoms of the finite product alphabet. -/
def conditionallyIndependentWord {Ω : Type*} [m : MeasurableSpace Ω]
    {n : ℕ} {α : Fin n → Type*} (μ : Measure Ω) (G : MeasurableSpace Ω)
    (A : (i : Fin n) → Ω → α i) : Prop :=
  ∀ᵐ x ∂μ, ∀ a : (i : Fin n) → α i,
    OrdinaryV89.ApEntropyDefsSpec.conditionalLaw (m := m) μ G (fun y i => A i y) x a =
      ∏ i, OrdinaryV89.ApEntropyDefsSpec.conditionalLaw (m := m) μ G (A i) x (a i)

def conditionallyIndependentWordType :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*},
    Measure Ω → MeasurableSpace Ω → ((i : Fin n) → Ω → α i) → Prop


def letterEntropyWordEqIffStatement : Prop :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {A : (i : Fin n) → Ω → α i},
  (∀ i, Measurable[m] (A i)) →
    ((letterEntropyBits μ (fun x i => A i x) = ∑ i, letterEntropyBits μ (A i)) ↔
      iIndepFun A μ)

def conditionalEntropyWordAdditiveStatement : Prop :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {A : (i : Fin n) → Ω → α i}
  {G : MeasurableSpace Ω},
  G ≤ m → (∀ i, Measurable[m] (A i)) → conditionallyIndependentWord (m := m) μ G A →
    conditionalEntropyBits (m := m) μ G (fun x i => A i x) = ∑ i, conditionalEntropyBits (m := m) μ G (A i)


def conditionalMutualInformationWordBoundsStatement : Prop :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {A : (i : Fin n) → Ω → α i}
  {G : MeasurableSpace Ω}
  {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β] {B : Ω → β},
  G ≤ m → (∀ i, Measurable[m] (A i)) → Measurable[m] B → conditionallyIndependentWord (m := m) μ G A →
    (∑ i, conditionalMutualInformationBits (m := m) μ G (A i) B) ≤
      conditionalMutualInformationBits (m := m) μ G (fun x i => A i x) B ∧
      conditionalMutualInformationBits (m := m) μ G (fun x i => A i x) B ≤ conditionalEntropyBits (m := m) μ G B

def mutualInformationWordBoundsStatement : Prop :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {A : (i : Fin n) → Ω → α i}
  {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β] {B : Ω → β},
  (∀ i, Measurable[m] (A i)) → Measurable[m] B → iIndepFun A μ →
    (∑ i, mutualInformationBits μ (A i) B) ≤
      mutualInformationBits μ (fun x i => A i x) B ∧
      mutualInformationBits μ (fun x i => A i x) B ≤ letterEntropyBits μ B

end Word

end ShiftLimits.EntropyEqualitySpec

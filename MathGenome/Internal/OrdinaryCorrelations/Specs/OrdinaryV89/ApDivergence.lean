import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs

open scoped ENNReal
set_option linter.checkUnivs false

namespace OrdinaryV89.ApDivergenceSpec

open ApEntropyDefsSpec

/-- The law obtained by grouping the letters with the same image under `f`. -/
noncomputable def mergeLetters {α β : Type*} (f : α → β) (p : α → ℝ) (b : β) : ℝ :=
  ∑' a : {a // f a = b}, p a

/-- The output law of a discrete kernel with input law `p`. -/
noncomputable def applyKernel {α β : Type*} (K : α → β → ℝ) (p : α → ℝ) (b : β) : ℝ :=
  ∑' a, p a * K a b

def MergeLettersType := ∀ {α β : Type*}, (α → β) → (α → ℝ) → β → ℝ
def ApplyKernelType := ∀ {α β : Type*}, (α → β → ℝ) → (α → ℝ) → β → ℝ

def NegativePartBound : Prop :=
  ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
    max 0 (-relativeEntropyTerm x y) ≤ y / Real.exp 1

def NegativePartSumBound : Prop :=
  ∀ {α : Type*} [Countable α] (p q : α → ℝ), (∀ a, 0 ≤ p a) → IsProbabilityVector q →
    (∑' a, ENNReal.ofReal (-relativeEntropyTerm (p a) (q a))) ≤
      ENNReal.ofReal (1 / Real.exp 1)

/-- On covered support the signed sum is nonnegative, including the case of an
infinite sum of positive parts. On uncovered support the divergence is infinite. -/
def RelativeEntropyPartsLe : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    (∑' a, ENNReal.ofReal (-relativeEntropyTerm (p a) (q a))) ≤
      (∑' a, ENNReal.ofReal (relativeEntropyTerm (p a) (q a)))

def MergeLettersIsProbabilityVector : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] (f : α → β) {p : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector (mergeLetters f p)

def ApplyKernelIsProbabilityVector : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] (K : α → β → ℝ) {p : α → ℝ},
    (∀ a, IsProbabilityVector (K a)) → IsProbabilityVector p →
    IsProbabilityVector (applyKernel K p)

def RelativeEntropyMergeLettersLe : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] (f : α → β) {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    relativeEntropy (mergeLetters f p) (mergeLetters f q) ≤ relativeEntropy p q

def RelativeEntropyApplyKernelLe : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] (K : α → β → ℝ) {p q : α → ℝ},
    (∀ a, IsProbabilityVector (K a)) → IsProbabilityVector p → IsProbabilityVector q →
    relativeEntropy (applyKernel K p) (applyKernel K q) ≤ relativeEntropy p q

end OrdinaryV89.ApDivergenceSpec

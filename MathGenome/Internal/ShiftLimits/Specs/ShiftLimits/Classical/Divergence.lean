import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivergenceChain
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPinsker

open scoped ENNReal

namespace ShiftLimits.Classical.DivergenceSpec

open OrdinaryV89.ApEntropyDefsSpec OrdinaryV89.ApDivergenceSpec
  OrdinaryV89.ApDivergenceChainSpec OrdinaryV89.ApPinskerSpec

/-- The signed sum over positive numerator masses, with finite negative part. -/
def RelativeEntropyOnSupport : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → Covers p q →
      relativeEntropy p q =
        (∑' a : {a // 0 < p a}, ENNReal.ofReal (p a * Real.log (p a / q a))) -
        (∑' a : {a // 0 < p a}, ENNReal.ofReal (-(p a * Real.log (p a / q a))))

def RelativeEntropyOfUncovered : Prop :=
  ∀ {α : Type*} {p q : α → ℝ}, (∃ a, 0 < p a ∧ q a = 0) →
    relativeEntropy p q = ⊤

def NegativePartBound : Prop :=
  ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
    max 0 (-(x * Real.log (x / y))) ≤ y / Real.exp 1

def NegativePartSumBound : Prop :=
  ∀ {α : Type*} [Countable α] (p q : α → ℝ), (∀ a, 0 ≤ p a) → IsProbabilityVector q →
    (∑' a, ENNReal.ofReal (-(p a * Real.log (p a / q a)))) ≤ ENNReal.ofReal (1 / Real.exp 1)

/-- The signed sum on covered support is nonnegative. -/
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

/-- The conditional rows in the chain rule are probability laws on positive marginal rows. -/
def ConditionalRowIsProbabilityVector : Prop :=
  ∀ {α β : Type*} {p : α × β → ℝ}, IsProbabilityVector p →
    ∀ a, 0 < mergeLetters Prod.fst p a → IsProbabilityVector (conditionalRow p a)

/-- The conditional term is summed only over positive first marginal masses. -/
def RelativeEntropyChainRule : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] {p q : α × β → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    relativeEntropy p q =
      relativeEntropy (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) +
        ∑' a : {a // 0 < mergeLetters Prod.fst p a},
          ENNReal.ofReal (mergeLetters Prod.fst p a) *
            relativeEntropy (conditionalRow p a) (conditionalRow q a)

def RelativeEntropyChainRuleOfUncoveredMarginal : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] {p q : α × β → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    ¬ Covers (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) →
    relativeEntropy p q = ⊤ ∧
      (relativeEntropy (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) +
        ∑' a : {a // 0 < mergeLetters Prod.fst p a},
          ENNReal.ofReal (mergeLetters Prod.fst p a) *
            relativeEntropy (conditionalRow p a) (conditionalRow q a)) = ⊤

def TotalVariationFormula : Prop :=
  ∀ {α : Type*} (p q : α → ℝ), totalVariation p q = (∑' a, |p a - q a|) / 2

def TotalVariationAttained : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    totalVariation p q =
      (∑' a : {a // q a ≤ p a}, p a) - (∑' a : {a // q a ≤ p a}, q a)

def EventDiscrepancyLe : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → ∀ s : Set α,
    |(∑' a : s, p a) - (∑' a : s, q a)| ≤ totalVariation p q

def TotalVariationMaximalEventDiscrepancy : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    IsGreatest (Set.range fun s : Set α => |(∑' a : s, p a) - (∑' a : s, q a)|)
      (totalVariation p q)

def ExpectationDifferenceLe : Prop :=
  ∀ {α 𝕜 : Type*} [Countable α] [RCLike 𝕜] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    ∀ f : α → 𝕜, (∀ a, ‖f a‖ ≤ 1) →
    ‖(∑' a, p a • f a) - (∑' a, q a • f a)‖ ≤ 2 * totalVariation p q

def Pinsker : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    ENNReal.ofReal (2 * totalVariation p q ^ 2) ≤ relativeEntropy p q

def ChiSquareOnSupport : Prop :=
  ∀ {α : Type*} {p q : α → ℝ}, (∀ a, 0 ≤ q a) →
    chiSquareDivergence p q = ∑' a : {a // 0 < q a}, ENNReal.ofReal ((p a - q a)^2 / q a)

def RelativeEntropyLeChiSquare : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    relativeEntropy p q ≤ ∑' a : {a // 0 < q a}, ENNReal.ofReal ((p a - q a)^2 / q a)

/-- On the sign alphabet true is +1 and false is -1.
The denominator is the expectation under q of the squared centered sign.
Lean's real division gives zero in the equal point-mass case. -/
def ChiSquareSigns : Prop :=
  ∀ {p q : Bool → ℝ}, IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    let mp := p true - p false
    let mq := q true - q false
    chiSquareDivergence p q =
      ENNReal.ofReal ((mp - mq)^2 / (q true * (1 - mq)^2 + q false * (-1 - mq)^2))

def ChiSquareSignsDegenerate : Prop :=
  ∀ {p q : Bool → ℝ}, IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    q true = 0 ∨ q false = 0 → chiSquareDivergence p q = 0

end ShiftLimits.Classical.DivergenceSpec

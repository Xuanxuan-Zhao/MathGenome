import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivergence
import Mathlib.Analysis.RCLike.Basic

open scoped ENNReal

namespace OrdinaryV89.ApPinskerSpec

open ApEntropyDefsSpec

/-- The nonnegative extended sum of the chi-square terms on the reference support.
Terms at zero reference mass contribute zero by real division. -/
noncomputable def chiSquareDivergence {α : Type*} (p q : α → ℝ) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal ((p a - q a)^2 / q a)

def ChiSquareDivergenceType := ∀ {α : Type*}, (α → ℝ) → (α → ℝ) → ℝ≥0∞

def TotalVariationAttained : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    totalVariation p q =
      (∑' a : {a // q a ≤ p a}, p a) - (∑' a : {a // q a ≤ p a}, q a)

def EventDiscrepancyLe : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → ∀ s : Set α,
    |(∑' a : s, p a) - (∑' a : s, q a)| ≤ totalVariation p q

def ExpectationDifferenceLe : Prop :=
  ∀ {α 𝕜 : Type*} [Countable α] [RCLike 𝕜] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    ∀ f : α → 𝕜, (∀ a, ‖f a‖ ≤ 1) →
    ‖(∑' a, p a • f a) - (∑' a, q a • f a)‖ ≤ 2 * totalVariation p q

def Pinsker : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    ENNReal.ofReal (2 * totalVariation p q ^ 2) ≤ relativeEntropy p q

def RelativeEntropyLeChiSquare : Prop :=
  ∀ {α : Type*} [Countable α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    relativeEntropy p q ≤ chiSquareDivergence p q

/-- On the sign alphabet true denotes +1 and false denotes -1.
The variance of the reference sign is one minus its squared mean.
Real division agrees with the zero convention for equal point masses. -/
def ChiSquareSigns : Prop :=
  ∀ {p q : Bool → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    chiSquareDivergence p q =
      ENNReal.ofReal (((p true - p false) - (q true - q false))^2 /
        (1 - (q true - q false)^2))

def ExpectationDifferenceSqLe : Prop :=
  ∀ {α 𝕜 : Type*} [Countable α] [RCLike 𝕜] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    ∀ f : α → 𝕜, (∀ a, ‖f a‖ ≤ 1) →
    ENNReal.ofReal (‖(∑' a, p a • f a) - (∑' a, q a • f a)‖ ^ 2) ≤
      2 * relativeEntropy p q

end OrdinaryV89.ApPinskerSpec

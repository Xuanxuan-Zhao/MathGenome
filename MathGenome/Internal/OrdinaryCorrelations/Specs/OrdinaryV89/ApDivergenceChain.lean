import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivergence

open scoped ENNReal

namespace OrdinaryV89.ApDivergenceChainSpec

open ApEntropyDefsSpec ApDivergenceSpec

/-- The conditional law of the second letter on a positive-mass first-letter row.
The formula takes value zero on rows of zero mass. -/
noncomputable def conditionalRow {α β : Type*} (p : α × β → ℝ) (a : α) (b : β) : ℝ :=
  p (a, b) / mergeLetters Prod.fst p a

def ConditionalRowType := ∀ {α β : Type*}, (α × β → ℝ) → α → β → ℝ

/-- Relative entropy of finite or countable joint laws decomposes in first-letter order.
A zero marginal mass contributes zero, using the extended nonnegative real product. -/
def RelativeEntropyChainRule : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] {p q : α × β → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    relativeEntropy p q =
      relativeEntropy (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) +
        ∑' a, ENNReal.ofReal (mergeLetters Prod.fst p a) *
          relativeEntropy (conditionalRow p a) (conditionalRow q a)

/-- Failure of absolute continuity for the first marginal makes both sides infinite. -/
def RelativeEntropyChainRuleOfUncoveredMarginal : Prop :=
  ∀ {α β : Type*} [Countable α] [Countable β] {p q : α × β → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    ¬ Covers (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) →
    relativeEntropy p q = ⊤ ∧
      (relativeEntropy (mergeLetters Prod.fst p) (mergeLetters Prod.fst q) +
        ∑' a, ENNReal.ofReal (mergeLetters Prod.fst p a) *
          relativeEntropy (conditionalRow p a) (conditionalRow q a)) = ⊤

end OrdinaryV89.ApDivergenceChainSpec

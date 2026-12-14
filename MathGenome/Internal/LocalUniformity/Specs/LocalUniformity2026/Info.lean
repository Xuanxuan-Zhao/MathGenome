import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators ENNReal

namespace LocalUniformity.InfoSpec

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def IsLaw (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

noncomputable def entropy (p : A → ℝ) : ℝ :=
  -∑ a, p a * Real.log (p a)

noncomputable def leftMarginal (p : A × B → ℝ) (a : A) : ℝ :=
  ∑ b, p (a, b)

noncomputable def rightMarginal (p : A × B → ℝ) (b : B) : ℝ :=
  ∑ a, p (a, b)

noncomputable def productLaw (p : A → ℝ) (q : B → ℝ) (ab : A × B) : ℝ :=
  p ab.1 * q ab.2

/-- On a zero-mass fibre this is the zero function, whose contribution is zero. -/
noncomputable def given (p : A × B → ℝ) (b : B) (a : A) : ℝ :=
  p (a, b) / rightMarginal p b

noncomputable def conditionalEntropy (p : A × B → ℝ) : ℝ :=
  ∑ b, rightMarginal p b * entropy (given p b)

def Covers (p q : A → ℝ) : Prop :=
  ∀ a, 0 < p a → 0 < q a

/-- Real formula for relative entropy on covered support. -/
noncomputable def divergence (p q : A → ℝ) : ℝ :=
  ∑ a, p a * Real.log (p a / q a)

noncomputable def relativeEntropy (p q : A → ℝ) : ℝ≥0∞ := by
  classical
  exact if Covers p q then ENNReal.ofReal (divergence p q) else ⊤

def reassociate (p : (A × B) × C → ℝ) (abc : A × (B × C)) : ℝ :=
  p ((abc.1, abc.2.1), abc.2.2)

def swap (p : A × B → ℝ) (ba : B × A) : ℝ :=
  p (ba.2, ba.1)

def swapGiven (p : (A × B) × C → ℝ) (bac : (B × A) × C) : ℝ :=
  p ((bac.1.2, bac.1.1), bac.2)

noncomputable def leftConditioning (p : (A × B) × C → ℝ) (ac : A × C) : ℝ :=
  ∑ b, p ((ac.1, b), ac.2)

noncomputable def rightConditioning (p : (A × B) × C → ℝ) (bc : B × C) : ℝ :=
  ∑ a, p ((a, bc.1), bc.2)

noncomputable def conditionalMutualInformation (p : (A × B) × C → ℝ) : ℝ :=
  conditionalEntropy (leftConditioning p) - conditionalEntropy (reassociate p)

noncomputable def mutualInformation (p : A × B → ℝ) : ℝ :=
  entropy (leftMarginal p) - conditionalEntropy p

def withUnit (p : A × B → ℝ) (abu : (A × B) × Unit) : ℝ :=
  p abu.1

noncomputable def expectation (p : A → ℝ) (g : A → ℂ) : ℂ :=
  ∑ a, (p a : ℂ) * g a

noncomputable def testNorm (g : A → ℂ) : ℝ :=
  ↑(Finset.univ.sup fun a => ‖g a‖₊)

def entropyNonnegStatement : Prop :=
  ∀ {A : Type} [Fintype A],
    ∀ p : A → ℝ, IsLaw p → 0 ≤ entropy p

def chainRuleStatement : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B],
    ∀ p : A × B → ℝ, IsLaw p →
    entropy p = entropy (rightMarginal p) + conditionalEntropy p

def conditionalChainRuleStatement : Prop :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C],
    ∀ p : (A × B) × C → ℝ, IsLaw p →
    conditionalEntropy p =
      conditionalEntropy (rightConditioning p) + conditionalEntropy (reassociate p)

def entropyRangeStatement : Prop :=
  ∀ {A : Type} [Fintype A],
    ∀ p : A → ℝ, IsLaw p →
    entropy p ≤ Real.log (((Finset.univ.filter fun a => 0 < p a).card : ℕ) : ℝ)

def hellingerBoundStatement : Prop :=
  ∀ {A : Type} [Fintype A],
    ∀ p q : A → ℝ, IsLaw p → IsLaw q →
    ENNReal.ofReal (∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2) ≤ relativeEntropy p q

def l1BoundStatement : Prop :=
  ∀ {A : Type} [Fintype A],
    ∀ p q : A → ℝ, IsLaw p → IsLaw q →
    ENNReal.ofReal (∑ a, |p a - q a|) ≤ 2 * (relativeEntropy p q) ^ (1 / 2 : ℝ)

def conditionalDivergenceStatement : Prop :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C],
    ∀ p : (A × B) × C → ℝ, IsLaw p →
    conditionalMutualInformation p =
      ∑ c, rightMarginal p c *
        divergence (given p c)
          (productLaw (leftMarginal (given p c)) (rightMarginal (given p c)))

def conditionalSymmetryStatement : Prop :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C],
    ∀ p : (A × B) × C → ℝ, IsLaw p →
    conditionalMutualInformation p = conditionalMutualInformation (swapGiven p)

def conditionalNonnegStatement : Prop :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C],
    ∀ p : (A × B) × C → ℝ, IsLaw p → 0 ≤ conditionalMutualInformation p

def conditioningMonotoneStatement : Prop :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C],
    ∀ p : (A × B) × C → ℝ, IsLaw p →
    conditionalEntropy (reassociate p) ≤ conditionalEntropy (leftConditioning p)

def conditionalSubadditiveStatement : Prop :=
  ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C],
    ∀ p : (A × B) × C → ℝ, IsLaw p →
    conditionalEntropy p ≤
      conditionalEntropy (leftConditioning p) + conditionalEntropy (rightConditioning p)

def emptyConditioningStatement : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B],
    ∀ p : A × B → ℝ, IsLaw p →
    conditionalMutualInformation (withUnit p) = mutualInformation p

def expectationComparisonStatement : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B],
    ∀ (p : A × B → ℝ) (g : A × B → ℂ), IsLaw p →
    ‖expectation p g - expectation (productLaw (leftMarginal p) (rightMarginal p)) g‖ ≤
      2 * testNorm g * Real.sqrt (mutualInformation p)

def IsLawType := ∀ {A : Type} [Fintype A], (A → ℝ) → Prop
def entropyType := ∀ {A : Type} [Fintype A], (A → ℝ) → ℝ
def conditionalEntropyType := ∀ {A B : Type} [Fintype A] [Fintype B], (A × B → ℝ) → ℝ
def divergenceType := ∀ {A : Type} [Fintype A], (A → ℝ) → (A → ℝ) → ℝ
def relativeEntropyType := ∀ {A : Type} [Fintype A], (A → ℝ) → (A → ℝ) → ℝ≥0∞
def conditionalMutualInformationType := ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C], ((A × B) × C → ℝ) → ℝ
def mutualInformationType := ∀ {A B : Type} [Fintype A] [Fintype B], (A × B → ℝ) → ℝ

end LocalUniformity.InfoSpec

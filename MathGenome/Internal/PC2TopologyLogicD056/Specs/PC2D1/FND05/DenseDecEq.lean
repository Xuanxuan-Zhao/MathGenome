import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames

namespace PC2D1.FND05.DenseDecEq
open MetricNames RationalCodes Oracle Encodable
universe u

/-- Inputs to the oracle program are the standard encodings of triples. -/
def RelativePresentation {X : Type u} [MetricSpace X] (a : ℕ → X) (A : Set ℕ) : Prop :=
  DenseRange a ∧ ∃ d : ℕ → ℕ, functionReducible d A ∧ ∀ i j n : ℕ,
    |(rat (d (encode (i,j,n))) : ℝ) - dist (a i) (a j)| ≤ error n

def Properties {X : Type u} [MetricSpace X] (a b : ℕ → X) (A : Set ℕ) : Prop :=
  (Infinite X → Function.Injective b) ∧
  (∃ t : ℕ × ℕ → Bool, Computable t ∧ ∀ i j, t (i,j) = true ↔ b i = b j) ∧
  ComputableMap a b A id ∧ ComputableMap b a A id

def denseSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X), Presentation a →
    ∃ p : ℕ → ℕ, Computable p ∧ Presentation (a ∘ p) ∧ Properties a (a ∘ p) ∅

def relativeSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X) (A : Set ℕ), RelativePresentation a A →
    ∃ p : ℕ → ℕ, functionReducible p A ∧ RelativePresentation (a ∘ p) A ∧
      Properties a (a ∘ p) A

end PC2D1.FND05.DenseDecEq

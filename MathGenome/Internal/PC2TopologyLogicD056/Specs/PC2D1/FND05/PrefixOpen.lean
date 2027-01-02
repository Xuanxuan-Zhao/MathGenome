import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames

namespace PC2D1.FND05.PrefixOpen
open MetricNames Oracle FND04.PairData
universe u

def permits {X : Type u} [MetricSpace X] (a : ℕ → X) (w : List ℕ) : Set X :=
  {x | ∃ p, Valid a p x ∧ ∀ j (h : j < w.length), p j = w[j]}

def ballSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X), Presentation a →
    ∃ e, ∀ (A : Set ℕ) k x p, Valid a p x →
      ((phi e (join A (graph p)) k).Dom ↔ x ∈ basic a k)

def prefixSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X), Presentation a →
    (∀ w x, x ∈ permits a w ↔ ∀ j (h : j < w.length), dist (a w[j]) x < error j) ∧
    permits a [] = Set.univ ∧
    ∃ f : List ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ w, OpenName a (f w) (permits a w)

def convertSpec : Prop :=
  ∀ {X : Type u} [MetricSpace X] (a : ℕ → X), Presentation a →
    ∃ d, ∀ (A : Set ℕ) e k (U : Set X),
      (∀ x p, Valid a p x → ((phi e (join A (graph p)) k).Dom ↔ x ∈ U)) →
      ∃ q, computes d A q ∧ OpenName a (fun t => q (pairT e (pairT k t))) U
end PC2D1.FND05.PrefixOpen

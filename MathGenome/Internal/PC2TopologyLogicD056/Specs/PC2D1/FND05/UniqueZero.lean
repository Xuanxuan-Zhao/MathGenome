import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactData

namespace PC2D1.FND05.UniqueZero
open MetricNames Oracle RationalCodes
universe u

/-- Compactness data are a coverage semidecider index (D02-04).
The same compiler works for every presentation and every such index. -/
def uniformSpec : Prop :=
  ∃ solve : ℕ → ℕ, Primrec solve ∧
    ∀ {X : Type u} [MetricSpace X] (a : ℕ → X), Presentation a →
    ∀ c : ℕ, (∀ (s : Name) (U : Set X), OpenName a s U →
      ((phi c (join ∅ (graph s)) 0).Dom ↔ U = Set.univ)) →
    ∀ (f : X → ℝ) (p : Name), FunctionName a center p f →
    ∀ x : X, f x = 0 → (∀ y, f y = 0 → y = x) →
      ∃ q, computes (solve c) (graph p) q ∧ Valid a q x

end PC2D1.FND05.UniqueZero

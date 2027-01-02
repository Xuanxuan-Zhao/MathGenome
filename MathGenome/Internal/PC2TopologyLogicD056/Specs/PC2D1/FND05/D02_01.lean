import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PrefixOpen

namespace PC2D1.FND05.D02_01
open MetricNames Oracle
universe u v

def NamesPreimages {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (a : ℕ → X) (b : ℕ → Y) (A : Set ℕ) (d : ℕ) (f : X → Y) : Prop :=
  ∃ q, computes d A q ∧ FunctionName a b q f

def metricSpec : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (a : ℕ → X) (b : ℕ → Y), Presentation a → Presentation b →
    (∃ toOpen toEval : ℕ → ℕ, Computable toOpen ∧ Computable toEval ∧
      ∀ (A : Set ℕ) (f : X → Y) e,
        (Realizes a b A e f → NamesPreimages a b A (toOpen e) f) ∧
        (NamesPreimages a b A e f → Realizes a b A (toEval e) f)) ∧
    (∀ (A : Set ℕ) (f : X → Y),
      (ComputableMap a b A f ↔ ∃ d, NamesPreimages a b A d f) ∧
      (ComputableMap a b A f → Continuous f)) ∧
    ∀ f : X → Y, Continuous f ↔ ∃ q, FunctionName a b q f

end PC2D1.FND05.D02_01

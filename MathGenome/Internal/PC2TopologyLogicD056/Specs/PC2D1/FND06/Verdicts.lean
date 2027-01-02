import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelLevels

namespace PC2D1.FND06.Verdicts
open Ordinal TopologicalSpace BorelLevels
universe u
variable {X : Type u}

/-- Finite Boolean expressions evaluated as subsets of X. -/
inductive BooleanClosure (P : Set X → Prop) : Set X → Prop
  | atom {s} : P s → BooleanClosure P s
  | empty : BooleanClosure P ∅
  | compl {s} : BooleanClosure P s → BooleanClosure P sᶜ
  | union {s t} : BooleanClosure P s → BooleanClosure P t → BooleanClosure P (s ∪ t)

def Lower [TopologicalSpace X] (ξ : Ordinal.{0}) (s : Set X) : Prop :=
  ∃ η, 1 ≤ η ∧ η < ξ ∧ Additive η s

namespace Expected
def approximate : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {ξ : Ordinal.{0}},
    1 < ξ → ξ < ω₁ → ∀ s : Set X, Ambiguous (ξ + 1) s →
    ∃ v : ℕ → Set X, (∀ n, BooleanClosure (Lower ξ) (v n)) ∧
      ∀ x, ∃ N : ℕ, ∀ n ≥ N, (x ∈ v n ↔ x ∈ s)

def simultaneous : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {ξ : Ordinal.{0}},
    1 < ξ → ξ < ω₁ → ∀ F : Finset (Set X), (∀ s ∈ F, BooleanClosure (Lower ξ) s) →
    ∃ η, 1 ≤ η ∧ η < ξ ∧ ∀ t : Set X, BooleanClosure (· ∈ F) t → Ambiguous (η + 1) t
end Expected
end PC2D1.FND06.Verdicts

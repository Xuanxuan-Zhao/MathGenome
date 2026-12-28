import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OmegaCounterexample

namespace Specs.JointFoundations.FND07

universe u

def kleene_iteration : Prop :=
  ∀ {P : Type u} [PartialOrder P] [OrderBot P],
    (∀ a : ℕ → P, Monotone a → ∃ s, IsJoin (Set.range a) s) →
    ∀ f : P → P, Monotone f →
    (∀ a : ℕ → P, Monotone a → ∀ s, IsJoin (Set.range a) s →
      IsJoin (f '' Set.range a) (f s)) →
    ∃ x, IsJoin (Set.range fun n : ℕ => f^[n] ⊥) x ∧
      f x = x ∧ IsLeast {p | f p ≤ p} x

def kleene_scott : Prop :=
  ∀ {P : Type u} [PartialOrder P] [OrderBot P], IsDcpo P →
    ∀ f : P → P, @Continuous P P (Topology.scott P Set.univ) (Topology.scott P Set.univ) f →
    (∀ a : ℕ → P, Monotone a → ∃ s, IsJoin (Set.range a) s) ∧
    Monotone f ∧
    (∀ a : ℕ → P, Monotone a → ∀ s, IsJoin (Set.range a) s →
      IsJoin (f '' Set.range a) (f s)) ∧
    ∃ x, IsJoin (Set.range fun n : ℕ => f^[n] ⊥) x ∧
      f x = x ∧ IsLeast {p | f p ≤ p} x

def kleene_counterexample : Prop :=
  JointFoundations.FND07.OmegaCounterexample.expected

end Specs.JointFoundations.FND07

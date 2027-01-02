import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.C02_06.Spec
open Enumeration

def diagonal : Prop := CE A₀ ∧ CE A₁ ∧ Disjoint A₀ A₁

def escape : Prop :=
  ∃ p : ℕ → ℕ → ℕ, Computable₂ p ∧ ∀ u v,
    A₀ ⊆ W u → A₁ ⊆ W v → Disjoint (W u) (W v) → p u v ∉ W u ∪ W v

def inseparable : Prop := ∀ C, Separator A₀ A₁ C → ¬ DecidableSet C

end PC2D1.FND05.C02_06.Spec

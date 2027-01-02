import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelUniversal

namespace PC2D1.FND06.C01_04.Expected
open Ordinal BorelLevels
universe u

def exhaustion : Prop := BorelLevels.Expected.exhaustion.{u}

def universal : Prop := BorelUniversal.Expected.universal.{u}

def strict : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X]
    (ξ : Ordinal.{0}), 1 ≤ ξ → ξ < ω₁ →
    (∃ s : Set X, Multiplicative ξ s ∧ ¬ Additive ξ s) ∧
    (∃ t : Set X, Additive ξ t ∧ ¬ Multiplicative ξ t)

end PC2D1.FND06.C01_04.Expected

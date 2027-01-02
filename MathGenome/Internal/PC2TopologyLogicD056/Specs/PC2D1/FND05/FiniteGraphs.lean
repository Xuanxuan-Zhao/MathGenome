import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_01

namespace PC2D1.FND05.FiniteGraphs.Spec
open Enumeration Register C02_01

def waiting : Prop :=
  ∀ b c, graph (phi b) ⊆ graph (phi c) →
    ∃ t : ℕ → ℕ, Computable t ∧ ∀ e,
      (e ∉ K → phi (t e) = phi b) ∧ (e ∈ K → phi (t e) = phi c)

def cutoff : Prop :=
  ∀ b, ∃ t : ℕ → ℕ, Computable t ∧ ∀ e,
    (e ∉ K → phi (t e) = phi b) ∧
    (e ∈ K → (W (t e)).Finite ∧ graph (phi (t e)) ⊆ graph (phi b))

def upward : Prop :=
  ∀ I, CE I → Extensional I → ∀ b c, b ∈ I → graph (phi b) ⊆ graph (phi c) → c ∈ I

def finiteRestriction : Prop :=
  ∀ I, CE I → Extensional I → ∀ b, b ∈ I →
    ∃ d ∈ I, (W d).Finite ∧ graph (phi d) ⊆ graph (phi b)

end PC2D1.FND05.FiniteGraphs.Spec

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Restriction
import Mathlib.Topology.GDelta.Basic

namespace PC2D1.FND06.C06_04.Expected
open GameRules Restriction
open PC2D1.FND05.SequenceTrees (body)
open PC2D1.FND05.SequenceTrees renaming Stream → Run
universe u

def unionGDelta : Prop :=
  ∀ {M : Type u} (G : Game M) (B : ℕ → Set (Run M)),
    G.payoff = ⋃ n, B n → (∀ n, RelativeGDelta G.tree (B n)) → Determined G

def unionIsGδ : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [DiscreteTopology M]
    (G : Game M) (B : ℕ → Set (Run M)), G.payoff = ⋃ n, B n →
    (∀ n, IsGδ ((Subtype.val : body G.tree → Run M) ⁻¹' B n)) → Determined G

def unionClosed : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [DiscreteTopology M]
    (G : Game M) (B : ℕ → Set (Run M)), G.payoff = ⋃ n, B n →
    (∀ n, IsClosed ((Subtype.val : body G.tree → Run M) ⁻¹' B n)) → Determined G

end PC2D1.FND06.C06_04.Expected

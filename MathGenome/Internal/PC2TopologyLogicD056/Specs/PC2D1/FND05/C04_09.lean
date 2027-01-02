import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ScottSearch

open FirstOrder
namespace PC2D1.FND05.C04_09.Expected
open EffectiveSyntax Presentation ScottFamily ScottSearch
universe u v

def equivalences : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ), fullComputable S A →
    (relativelyCategorical S A ↔ ∃ k, ∃ p : Fin k → ℕ, expandedUniform S A p) ∧
    (relativelyCategorical S A ↔ ∃ k, ∃ p : Fin k → ℕ, hasCEScott S A p)

def uniform : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ), fullComputable S A →
    (uniformlyCategorical S A ↔ hasCEScott S A (Fin.elim0 : Fin 0 → ℕ))

end PC2D1.FND05.C04_09.Expected

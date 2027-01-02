import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_01

open FirstOrder
namespace PC2D1.FND05.KnightCoding
open EffectiveSyntax Presentation Oracle
universe u v

def Mobile {L : Language.{u,v}} (A : L.Structure ℕ) : Prop :=
  ∀ p : List ℕ, ∃ e : Equiv.Perm ℕ, (∀ x ∈ p, e x = x) ∧
    ¬ ∃ f : Iso A A, C04_01.isoFn f = ⇑e

def Expected.coding : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (A : L.Structure ℕ) (X : Set ℕ),
    Mobile A → turingLE (fullAtomic S A) X →
    ∃ g : ℕ ≃ ℕ, functionReducible g X ∧ turingLE X (fullAtomic S (pullback A g))

end PC2D1.FND05.KnightCoding

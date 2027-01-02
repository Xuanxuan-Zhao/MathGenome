import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_02

namespace PC2D1.FND05.C05_03.Expected
open Lightface SequenceTrees KBOrder C05_02

def boundedness : Prop :=
  ∀ (z : Base) (A : Set Baire), Sigma11 z (reals A) → A ⊆ wellOrders →
    ∃ γ ∈ recursiveTypes z, ∀ x ∈ A, ∀ h : ofName {i | x i = 1} ∈ WO,
      orderType (ofName {i | x i = 1}) h < γ

end PC2D1.FND05.C05_03.Expected

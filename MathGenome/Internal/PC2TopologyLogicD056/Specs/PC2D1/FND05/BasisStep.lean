import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_03

namespace PC2D1.FND05.BasisStep.Expected
open Lightface SequenceTrees Oracle KBOrder C05_02

def step : Prop :=
  ∀ (P : Set Baire), P.Nonempty → Sigma11 none (reals P) → ∀ e : ℕ,
    ∃ Q : Set Baire, Q.Nonempty ∧ Q ⊆ P ∧ Sigma11 none (reals Q) ∧
      ((∀ x ∈ Q, ¬ ∃ y ∈ wellOrders, computes e (graph x) y) ∨
       (∃ γ ∈ recursiveTypes none, ∀ x ∈ Q,
         (∃ y ∈ wellOrders, computes e (graph x) y) ∧
         ∀ y, computes e (graph x) y → ∀ h : ofName {i | y i = 1} ∈ WO,
           orderType (ofName {i | y i = 1}) h < γ))

end PC2D1.FND05.BasisStep.Expected

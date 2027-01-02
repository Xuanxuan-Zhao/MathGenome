import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal

namespace PC2D1.FND04.Modal.Expected

universe u v

def bisimulationAgree : Prop :=
  ∀ {S : Set Atom} {M : Model.{u}} {N : Model.{v}} {Z : M.W → N.W → Prop},
    Model.Bisimulation S M N Z → ∀ {x : M.W} {y : N.W}, Z x y → Model.Agree S M N x y

def generatedSat : Prop :=
  ∀ (M : Model.{u}) (w : M.W) (x : ↥(M.reachable w)) (A : Formula),
    (M.generated w).Sat x A ↔ M.Sat x.val A

end PC2D1.FND04.Modal.Expected

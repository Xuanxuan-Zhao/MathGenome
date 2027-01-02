import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalInvariant
import Mathlib.Data.Set.Finite.Basic

namespace PC2D1.FND04.Modal.Expected

universe u v

def generatedAgreeBisimulation : Prop :=
  ∀ (S : Set Atom) (M : Model.{u}) (N : Model.{v}) (w : M.W) (z : N.W),
    (∀ x : (M.generated w).W, {x' | (M.generated w).R x x'}.Finite) →
    (∀ y : (N.generated z).W, {y' | (N.generated z).R y y'}.Finite) →
    Model.Bisimulation S (M.generated w) (N.generated z)
      (Model.Agree S (M.generated w) (N.generated z))

end PC2D1.FND04.Modal.Expected

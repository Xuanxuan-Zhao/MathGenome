import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalProof

namespace PC2D1.FND04.Modal

universe u

/-- The corresponding first-order condition in the table of FND04-D04-03. -/
def Scheme.condition (s : Scheme) (F : Frame) : Prop :=
  match s with
  | .D => ∀ x, ∃ y, F.R x y
  | .T => ∀ x, F.R x x
  | .B => ∀ x y, F.R x y → F.R y x
  | .four => ∀ x y z, F.R x y → F.R y z → F.R x z
  | .five => ∀ x y z, F.R x y → F.R x z → F.R y z

namespace Expected

def frameCorrespondenceType : Prop :=
  ∀ (s : Scheme) (F : Frame.{u}), (∀ A, F.Valid (s.apply A)) ↔ s.condition F

def frameCountervaluationType : Prop :=
  ∀ (s : Scheme) (F : Frame.{u}), ¬ s.condition F →
    ∀ p : Atom, ∃ (V : Atom → Set F.W) (x : F.W),
      ¬ (Model.mk F V).Sat x (s.apply (.atom p))

end Expected
end PC2D1.FND04.Modal

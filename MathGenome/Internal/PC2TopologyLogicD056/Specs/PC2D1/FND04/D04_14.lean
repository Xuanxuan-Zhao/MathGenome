import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GLFour

namespace PC2D1.FND04.Modal.Expected

universe u

def glFiniteCompleteness : Prop :=
  ∀ A : Formula, TheoremProof GL A ↔
    ∀ F : Frame.{u}, Finite F.W →
      (∀ x y z, F.R x y → F.R y z → F.R x z) →
      (∀ x, ¬ F.R x x) → F.Valid A

end PC2D1.FND04.Modal.Expected

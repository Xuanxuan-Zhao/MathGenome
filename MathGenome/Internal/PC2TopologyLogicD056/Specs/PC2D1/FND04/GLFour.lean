import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_01
import Mathlib.Basic.Finite.Defs

namespace PC2D1.FND04.Modal.Expected

universe u

def glSound : Prop :=
  ∀ {A : Formula}, TheoremProof GL A → ∀ F : Frame.{u}, Finite F.W →
    (∀ x y z, F.R x y → F.R y z → F.R x z) →
    (∀ x, ¬ F.R x x) → F.Valid A

def glFour : Prop :=
  ∀ A : Formula, TheoremProof GL (.imp (.box A) (.box (.box A)))

end PC2D1.FND04.Modal.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Modal

namespace PC2D1.FND04.D04_09.Expected
open Modal
universe u

def interpolation : Prop :=
  ∀ A B : Formula, (∀ F : Frame.{u}, F.Valid (.imp A B)) →
    ∃ I : Formula, I.over ((↑A.atoms : Set Atom) ∩ ↑B.atoms) ∧
      (∀ F : Frame.{u}, F.Valid (.imp A I)) ∧
      (∀ F : Frame.{u}, F.Valid (.imp I B))

end PC2D1.FND04.D04_09.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SaturatedPoints

namespace PC2D1.FND04.D04_07.Expected
open Cardinal JointFoundations.FND03 ModalFO Modal
universe u v

def extension : Prop := SaturatedPoints.Expected.extension.{u}

/-- S is any shared vocabulary. Saturation is in the respective full languages. -/
def matching : Prop :=
  ∀ (S T U : Set Atom), S ⊆ T → S ⊆ U →
    ∀ (X : Type u) (Y : Type v)
      [Nonempty X] [Nonempty Y] [_I : (lang T).Structure X] [_J : (lang U).Structure Y],
      IsSaturated (lang T) X (ℵ_ 1 : Cardinal.{0}) →
      IsSaturated (lang U) Y (ℵ_ 1 : Cardinal.{0}) →
      Model.Bisimulation S (readModel T X) (readModel U Y)
        (Model.Agree S (readModel T X) (readModel U Y))

end PC2D1.FND04.D04_07.Expected

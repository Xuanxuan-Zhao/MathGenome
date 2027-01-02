import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalFO

namespace PC2D1.FND04.D04_08
open Modal ModalFO
universe u

def Invariant (S : Set Atom) (α : (lang S).Formula Unit) : Prop :=
  ∀ (X Y : Type u) [Nonempty X] [Nonempty Y]
    [_I : (lang S).Structure X] [_J : (lang S).Structure Y]
    (Z : X → Y → Prop), Model.Bisimulation S (readModel S X) (readModel S Y) Z →
    ∀ (x : X) (y : Y), Z x y →
      (α.Realize (fun _ => x) ↔ α.Realize (fun _ => y))

def Expected.characterization : Prop :=
  ∀ (S : Set Atom) (α : (lang S).Formula Unit),
    Invariant.{u} S α ↔
      ∃ A : Formula, A.over S ∧
        ∀ (X : Type u) [Nonempty X] [_I : (lang S).Structure X] (x : X),
          α.Realize (fun _ => x) ↔ (st S () A).Realize (fun _ => x)

end PC2D1.FND04.D04_08

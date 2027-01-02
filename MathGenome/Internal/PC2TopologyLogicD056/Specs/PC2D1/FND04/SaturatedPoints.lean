import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SatExt

namespace PC2D1.FND04.SaturatedPoints.Expected
open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03 ModalFO
universe u v

/-- S is the entire vocabulary of the given structure. -/
def extension : Prop :=
  ∀ (S : Set Modal.Atom) (X : Type u) [_I : (lang S).Structure X] [Nonempty X],
    ∃ (Y : Type u) (_ : (lang S).Structure Y) (_ : Nonempty Y),
      Nonempty (X ↪ₑ[lang S] Y) ∧ IsSaturated (lang S) Y (ℵ_ 1 : Cardinal.{0})

/-- The false variable names the parameter and true is the requested witness.
No countability restriction on the indexing family is needed. -/
def realizeAtPoint : Prop :=
  ∀ (S : Set Modal.Atom) (X : Type u) [_I : (lang S).Structure X] [Nonempty X],
    IsSaturated (lang S) X (ℵ_ 1 : Cardinal.{0}) →
    ∀ (x : X) (ι : Type v) (φ : ι → (lang S).Formula Bool),
      (∀ d : Finset ι, ∃ y : X, ∀ i ∈ d, (φ i).Realize (fun b => if b then y else x)) →
      ∃ y : X, ∀ i, (φ i).Realize (fun b => if b then y else x)

end PC2D1.FND04.SaturatedPoints.Expected

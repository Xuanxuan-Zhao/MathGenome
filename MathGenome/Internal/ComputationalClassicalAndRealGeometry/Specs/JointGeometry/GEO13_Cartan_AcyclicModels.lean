import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan_FourTensor

noncomputable section

open JointGeometry.HigherDiagonals.Specs (F₂)
open JointGeometry.Cartan.FourTensor.Specs
open P202Specs.SingularChains (Simplex)
open P202Specs.AlexanderWhitney (productSpace)

universe w

namespace JointGeometry.Cartan.AcyclicModels.Specs.Expected

/-- Two product-natural equivariant families that agree on vertices admit
a product-natural equivariant chain homotopy. -/
def comparison : Prop :=
  ∀ (F G : ∀ i, Family.{w} i), EquivariantFamily F → EquivariantFamily G →
    (∀ (X Y : TopCat.{w}) (s : Simplex (productSpace X Y) 0),
      F 0 X Y 0 (Finsupp.single s (1 : F₂)) =
        G 0 X Y 0 (Finsupp.single s (1 : F₂))) →
    ∃ H : ∀ i, Family.{w} (i+1), HomotopyEquations F G H

end JointGeometry.Cartan.AcyclicModels.Specs.Expected

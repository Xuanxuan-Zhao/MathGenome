import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan_FourTensor

open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Cartan.FourTensor.Specs
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.SingularChains (Simplex)

universe w

namespace JointGeometry.Cartan.ProductDiagonal.Specs.Expected

def diagonalViaProduct_equivariant : Prop :=
  ∀ (D : ∀ i, Operation.{w} i), Coherent D →
    EquivariantFamily (fun i X Y n => diagonalViaProduct D X Y n i)

def diagonalViaProduct_vertex : Prop :=
  ∀ (D : ∀ i, Operation.{w} i), IsAlexanderWhitney (D 0) →
    ∀ (X Y : TopCat.{w}) (s : Simplex (productSpace X Y) 0),
      diagonalViaProduct D X Y 0 0 (Finsupp.single s 1) =
        diagonalViaResolution D X Y 0 0 (Finsupp.single s 1)

end JointGeometry.Cartan.ProductDiagonal.Specs.Expected

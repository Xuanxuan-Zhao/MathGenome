import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Cube
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Simplex

namespace Specs.PC2D1.TOP01

def simplexFixedPoint : Prop :=
  ∀ (n : ℕ) (f : deltaValue n → deltaValue n), Continuous f → ∃ x, f x = x

def cubeFixedPoint : Prop :=
  ∀ (n : ℕ) (f : _root_.PC2D1.TOP01.CubeSpec.Cube n → _root_.PC2D1.TOP01.CubeSpec.Cube n),
    Continuous f → ∃ x, f x = x

end Specs.PC2D1.TOP01

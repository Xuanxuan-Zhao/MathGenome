import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Cube

namespace PC2D1.TOP01.G2_7.Expected

def euclidean_upper_bound : Prop :=
  ∀ {n : ℕ} {K : Set (CubeSpec.Ambient n)}, IsCompact K → DimValue.DimLE K n

end PC2D1.TOP01.G2_7.Expected

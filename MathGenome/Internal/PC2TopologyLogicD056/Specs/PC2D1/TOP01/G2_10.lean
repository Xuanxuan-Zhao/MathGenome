import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Cube

open PC2D1.TOP01.CubeSpec

namespace Specs.PC2D1.TOP01

def inwardZero : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ F : Cube n → Ambient n, Continuous F →
    (∀ j : Fin n, ∀ x ∈ lowerFace j, F x j < 0) →
    (∀ j : Fin n, ∀ x ∈ upperFace j, 0 < F x j) →
    ∃ x, F x = 0

end Specs.PC2D1.TOP01

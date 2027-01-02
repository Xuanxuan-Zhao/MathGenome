import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Covers
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Cube

open PC2D1.TOP01 PC2D1.TOP01.CubeSpec

namespace Specs.PC2D1.TOP01

def cubeCover : Prop :=
  ∀ {n : ℕ} {ι : Type*} [Finite ι] (U : ι → Set (Cube n)), Covers.OpenCover U →
    (∀ i j, (U i ∩ lowerFace j).Nonempty → ¬ (U i ∩ upperFace j).Nonempty) →
    ∃ (x : Cube n) (s : Finset ι), n + 1 ≤ s.card ∧ ∀ i ∈ s, x ∈ U i

end Specs.PC2D1.TOP01

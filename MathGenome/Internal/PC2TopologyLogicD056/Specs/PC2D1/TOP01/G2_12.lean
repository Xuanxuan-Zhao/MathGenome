import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Cube
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue

namespace PC2D1.TOP01.CubeSpec

theorem isCompact_cube (n : ℕ) :
    IsCompact {x : Ambient n | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := by
  have h : IsCompact {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (s := fun _ : Fin n => Set.Icc (0 : ℝ) 1) fun _ => isCompact_Icc
  exact (ambientHomeomorph n).isCompact_preimage.mpr h

instance compactSpaceCube (n : ℕ) : CompactSpace (Cube n) :=
  isCompact_iff_compactSpace.mp (isCompact_cube n)

end PC2D1.TOP01.CubeSpec

namespace PC2D1.TOP01.Expected

def dim_cube : Prop :=
  ∀ n : ℕ, DimValue.Dim (CubeSpec.Cube n) = ((n : ℤ) : WithTop ℤ)

end PC2D1.TOP01.Expected

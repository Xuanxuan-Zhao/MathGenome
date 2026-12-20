import Mathlib.Data.ENat.Lattice
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Specs.Geo0702.Index.FormIndex

universe u

def RadicalType :=
  {V : Type u} → [AddCommGroup V] → [Module ℝ V] →
    LinearMap.BilinForm ℝ V → Submodule ℝ V

def NullityType :=
  {V : Type u} → [AddCommGroup V] → [Module ℝ V] →
    LinearMap.BilinForm ℝ V → Cardinal.{u}

def IndexType :=
  {V : Type u} → [AddCommGroup V] → [Module ℝ V] →
    LinearMap.BilinForm ℝ V → ℕ∞

/-- Vectors that pair to zero with every vector in the second slot.
For a symmetric form either slot gives the same radical. -/
def radical : RadicalType :=
  fun B => LinearMap.ker B

/-- The algebraic dimension of the radical. -/
noncomputable def nullity : NullityType :=
  fun B => Module.rank ℝ (radical B)

/-- The supremum of the dimensions of finite-dimensional subspaces on
which the form is strictly negative on every nonzero vector. -/
noncomputable def index : IndexType :=
  fun {V} _ _ B =>
    ⨆ W : {W : Submodule ℝ V // FiniteDimensional ℝ W ∧
        ∀ x ∈ W, x ≠ 0 → B x x < 0},
      (Module.finrank ℝ W.val : ℕ∞)

end Specs.Geo0702.Index.FormIndex

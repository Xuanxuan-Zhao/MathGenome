import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MatrixForms
import Mathlib.LinearAlgebra.Span.Defs

namespace Specs.JointGeometry.MatrixForms

abbrev RowLatticeType := {m n : ℕ} → Matrix (Fin m) (Fin n) ℤ → Submodule ℤ (Fin n → ℤ)

/-- The integer span of the rows in their given column coordinates. -/
def rowLattice {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range fun i => fun j => A i j)

/-- A row lattice has at most one row Hermite form of a given shape. -/
def rowHermiteUnique : Prop :=
  ∀ {m n : ℕ} {H K : Matrix (Fin m) (Fin n) ℤ},
    rowHermiteForm H → rowHermiteForm K → rowLattice H = rowLattice K → H = K

end Specs.JointGeometry.MatrixForms

import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The Cohn matrix and its finite stabilization in B10. -/

universe u

namespace KTheoryFoundations.Specs.CohnMatrix

open MvPolynomial
open scoped Matrix
open StableLinear ElementaryGroups

abbrev CohnMatrixType :=
  ∀ (k : Type u) [Field k], Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) k)

/-- The displayed matrix over the polynomial ring on two variables. -/
noncomputable def cohnMatrix : CohnMatrixType.{u} := fun k _ =>
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  !![1 + x * y, x ^ 2; -(y ^ 2), 1 - x * y]

/-- The displayed matrix is special linear and outside the size-two elementary
subgroup, while adding a last identity coordinate puts it in the size-three
elementary subgroup. -/
def CohnMatrixExample : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ g : FiniteGL (MvPolynomial (Fin 2) k) 2,
      g.val = cohnMatrix k ∧ g.val.det = 1 ∧
      g ∉ FiniteElementarySubgroup (MvPolynomial (Fin 2) k) 2 ∧
      blockGL (show 2 ≤ 3 from by decide) g ∈
        FiniteElementarySubgroup (MvPolynomial (Fin 2) k) 3

end KTheoryFoundations.Specs.CohnMatrix

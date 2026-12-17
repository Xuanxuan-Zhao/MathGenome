import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LatticeBases
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ArithmeticShiftLaws.CharacterLatticeSpec

open ComplexShiftLimits.LatticeSpec
open Module

/-- The coefficient matrix of the frequency equations, with one row per
ordered lattice basis vector. -/
noncomputable def realBasisMatrix {s m : ℕ} {Γ : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ Γ) : Matrix (Fin m) (Fin s) ℝ :=
  fun i j => ((b i : ExponentVector s) j : ℝ)

/-- Every subgroup of the integer exponent lattice has a finite ordered basis. -/
def basisExistsStatement : Prop :=
  ComplexShiftLimits.LatticeBasesSpec.finiteLatticeBasisStatement

/-- In every ordered basis the inclusion admits unimodular source and target
coordinate changes to a rectangular diagonal matrix with positive pivots. -/
def diagonalReductionStatement : Prop :=
  ComplexShiftLimits.LatticeBasesSpec.latticeDiagonalReductionStatement

/-- The real coefficient matrix has full row rank. One fixed linear map solves
the frequency equations for every right-hand side, giving zero for the empty
ordered basis. -/
def realBasisRightInverseStatement : Prop :=
  ∀ {s m : ℕ} {Γ : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ Γ),
    (realBasisMatrix b).rank = m ∧
      ∃ S : (Fin m → ℝ) →ₗ[ℝ] (Fin s → ℝ),
        (realBasisMatrix b).mulVecLin.comp S = LinearMap.id ∧
        (m = 0 → ∀ r, S r = 0)

end ArithmeticShiftLaws.CharacterLatticeSpec

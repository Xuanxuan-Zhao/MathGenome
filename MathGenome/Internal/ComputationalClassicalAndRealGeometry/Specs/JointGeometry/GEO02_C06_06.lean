import Mathlib.Basic.Sign.Defs
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace Specs.JointGeometry.GEO02_C06_06

open Polynomial
open scoped Polynomial

/-- The map of (6.2) in the order `(A, B)`. For positive `d`, the
bound `(d - 1) + d` is `2d - 1`. -/
noncomputable def sylvesterMap (F : ℝ[X]) (d : ℕ) (hF : F.natDegree ≤ d) :
    ℝ[X]_(d - 1) × ℝ[X]_d →ₗ[ℝ] ℝ[X]_((d - 1) + d) :=
  Polynomial.sylvesterMap F.derivative F
    ((natDegree_derivative_le F).trans (Nat.sub_le_sub_right hF 1)) hF

/-- The matrix in monomial bases, with columns for `A` followed by
columns for `B`. -/
noncomputable def sylvesterMatrix (F : ℝ[X]) (d : ℕ) :
    Matrix (Fin ((d - 1) + d)) (Fin ((d - 1) + d)) ℝ :=
  F.derivative.sylvester F (d - 1) d

/-- The number of distinct complex roots is the real Sylvester rank
minus the degree plus one. -/
def rootCount_eq_sylvesterRank : Prop :=
  ∀ (F : ℝ[X]) (d : ℕ), 1 ≤ d → ∀ (hF : F.natDegree = d),
    (F.rootSet ℂ).ncard =
      Module.finrank ℝ (sylvesterMap F d hF.le).range - d + 1

/-- On a set of fixed positive degree and constant Sylvester minor signs,
the number of distinct complex roots is constant. -/
def rootCount_constant_of_minorSigns : Prop :=
  ∀ {ι : Type*} (C : Set ι) (F : ι → ℝ[X]) (d : ℕ), 1 ≤ d →
    (∀ x ∈ C, (F x).natDegree = d) →
    (∀ (k : ℕ) (r c : Fin k ↪ Fin ((d - 1) + d)) ⦃x y : ι⦄, x ∈ C → y ∈ C →
      SignType.sign ((sylvesterMatrix (F x) d).submatrix r c).det =
        SignType.sign ((sylvesterMatrix (F y) d).submatrix r c).det) →
    ∀ x ∈ C, ∀ y ∈ C, ((F x).rootSet ℂ).ncard = ((F y).rootSet ℂ).ncard

end Specs.JointGeometry.GEO02_C06_06

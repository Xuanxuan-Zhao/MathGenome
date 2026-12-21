import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHMajorant
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential

noncomputable section

namespace Specs.GeoEleven.C02.BCHMatrixSum

open scoped Matrix.Norms.Operator
open NormedSpace
open Filter

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

def sumType := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι],
  Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ

/-- Sum of the universal BCH terms in the matrix operator norm. -/
def sum {ι : Type u} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑' n, BCHPolynomials.B n A B

def expExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A B : Matrix ι ι ℝ),
    ‖A‖ + ‖B‖ < Real.log 2 → exp (sum A B) = exp A * exp B

def continuousExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    ContinuousOn (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ => sum x.1 x.2)
      {x | ‖x.1‖ + ‖x.2‖ < Real.log 2}

def tendstoExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι],
    Tendsto (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ => sum x.1 x.2)
      (nhds (0, 0)) (nhds 0)

end Specs.GeoEleven.C02.BCHMatrixSum

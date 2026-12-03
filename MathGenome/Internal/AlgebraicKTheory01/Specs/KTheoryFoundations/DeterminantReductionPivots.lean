import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.RingTheory.Spectrum.Maximal.Defs

/-! Finite elementary pivoting and diagonal reduction for B06. -/

namespace KTheoryFoundations.Specs.DeterminantReductionPivots

open StableLinear ElementaryGroups

/-- Elementary column operations can make the first entry of the first row a unit. -/
def HasElementaryPivot (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ) (A : FiniteGL R (n + 1)), ∃ C ∈ FiniteElementarySubgroup R (n + 1),
    IsUnit ((A * C).val 0 0)

/-- At the original finite size, elementary row and column operations give a unit diagonal. -/
def HasElementaryDiagonalReduction (R : Type*) [CommRing R] : Prop :=
  ∀ (n : ℕ) (A : FiniteGL R n), ∃ (L C : FiniteGL R n) (d : Fin n → Rˣ),
    L ∈ FiniteElementarySubgroup R n ∧ C ∈ FiniteElementarySubgroup R n ∧
      (L * A * C).val = Matrix.diagonal (fun i => (d i : R))

def FieldPivot : Prop := ∀ (R : Type*) [Field R], HasElementaryPivot R
def EuclideanPivot : Prop := ∀ (R : Type*) [EuclideanDomain R], HasElementaryPivot R
/-- A semilocal pivot can be obtained by adding multiples of the other columns
to the first column, with coefficient one on the original first column. -/
def SemilocalPivotCoefficients : Prop :=
  ∀ (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)] (n : ℕ)
    (A : FiniteGL R (n + 1)), ∃ t : Fin n → R,
      IsUnit (A.val 0 0 + ∑ i : Fin n, A.val 0 i.succ * t i)

def SemilocalPivot : Prop :=
  ∀ (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)], HasElementaryPivot R

def FieldDiagonalReduction : Prop :=
  ∀ (R : Type*) [Field R], HasElementaryDiagonalReduction R
def EuclideanDiagonalReduction : Prop :=
  ∀ (R : Type*) [EuclideanDomain R], HasElementaryDiagonalReduction R
def SemilocalDiagonalReduction : Prop :=
  ∀ (R : Type*) [CommRing R] [Finite (MaximalSpectrum R)], HasElementaryDiagonalReduction R

end KTheoryFoundations.Specs.DeterminantReductionPivots

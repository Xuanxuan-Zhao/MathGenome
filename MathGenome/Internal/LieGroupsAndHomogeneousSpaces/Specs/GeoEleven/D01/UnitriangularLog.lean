import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.RingTheory.Nilpotent.Exp

open scoped ContDiff Matrix.Norms.Operator

noncomputable section

namespace Specs.GeoEleven.UnitriangularLog

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Strictly upper triangular matrices with their linear subspace structure. -/
def strictUpperValue (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := { X | ∀ i j, j ≤ i → X i j = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j hij
    simp [hX i j hij, hY i j hij]
  smul_mem' := by
    intro r X hX i j hij
    simp [hX i j hij]

def strictUpperType := (n : ℕ) → Submodule ℝ (Mat n)

/-- Upper unitriangular matrices, in affine coordinates given by subtraction of the identity. -/
def unitriangularValue (n : ℕ) : Set (Mat n) :=
  { A | A - 1 ∈ strictUpperValue n }

def unitriangularType := (n : ℕ) → Set (Mat n)

/-- The finite logarithm of an upper unitriangular matrix. -/
def logValue {n : ℕ} (A : Mat n) : Mat n :=
  ∑ j ∈ Finset.Ico 1 n, (((-1 : ℝ) ^ (j + 1)) / (j : ℝ)) • (A - 1) ^ j

def logType := {n : ℕ} → Mat n → Mat n

def pow_eq_zeroType : Prop :=
  ∀ (n : ℕ) (X : Mat n), X ∈ strictUpperValue n → X ^ n = 0

def exp_eq_sumType : Prop :=
  ∀ (n : ℕ) (X : Mat n), X ∈ strictUpperValue n →
    NormedSpace.exp X = ∑ j ∈ Finset.range n, ((j.factorial : ℝ)⁻¹) • X ^ j

def exp_eq_nilpotent_expType : Prop :=
  ∀ (n : ℕ) (X : Mat n), X ∈ strictUpperValue n →
    NormedSpace.exp X = IsNilpotent.exp X

def exp_logType : Prop :=
  ∀ (n : ℕ) (A : Mat n), A ∈ unitriangularValue n →
    logValue A ∈ strictUpperValue n ∧ NormedSpace.exp (logValue A) = A

def log_expType : Prop :=
  ∀ (n : ℕ) (X : Mat n), X ∈ strictUpperValue n →
    NormedSpace.exp X ∈ unitriangularValue n ∧ logValue (NormedSpace.exp X) = X

/-- The diffeomorphism in the global affine chart that subtracts the identity
on the unitriangular matrices. Smoothness uses the subspace norm. -/
def exp_diffeomorphismType : Prop :=
  ∀ n : ℕ, ∃ e : strictUpperValue n ≃ strictUpperValue n,
    ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    (∀ X : strictUpperValue n, (e X : Mat n) = NormedSpace.exp (X : Mat n) - 1) ∧
    (∀ U : strictUpperValue n, (e.symm U : Mat n) = logValue (1 + (U : Mat n)))

end Specs.GeoEleven.UnitriangularLog

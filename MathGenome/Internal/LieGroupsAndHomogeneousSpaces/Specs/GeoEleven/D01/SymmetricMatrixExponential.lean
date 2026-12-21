import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Trace

open scoped InnerProductSpace
open NormedSpace

noncomputable section

namespace Specs.GeoEleven.SymmetricMatrixExponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict positivity of the quadratic form of a symmetric endomorphism. -/
def PositiveDefiniteValue (A : E →L[ℝ] E) : Prop :=
  A.toLinearMap.IsSymmetric ∧ ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ

def PositiveDefiniteType : Type _ :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E →L[ℝ] E) → Prop

variable [FiniteDimensional ℝ E]

/-- The real logarithm in an orthonormal eigenbasis of a positive definite operator. -/
def positiveLogValue (P : E →L[ℝ] E) (hP : PositiveDefiniteValue P) : E →L[ℝ] E :=
  let b := (hP.1.eigenvectorBasis rfl).toBasis
  Module.End.toContinuousLinearMap E <|
    (LinearMap.toMatrixAlgEquiv b).symm
      (Matrix.diagonal (fun i => Real.log (hP.1.eigenvalues rfl i)))

def positiveLogType : Type _ :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], (P : E →L[ℝ] E) → PositiveDefiniteValue P → E →L[ℝ] E

def expBijOnType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E],
    Set.BijOn (exp : (E →L[ℝ] E) → E →L[ℝ] E)
      {A | A.toLinearMap.IsSymmetric} {P | PositiveDefiniteValue P}

def positiveLogInverseType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E],
    (∀ (P : E →L[ℝ] E) (hP : PositiveDefiniteValue P),
      (positiveLogValue P hP).toLinearMap.IsSymmetric ∧ exp (positiveLogValue P hP) = P) ∧
    ∀ (A : E →L[ℝ] E) (_hA : A.toLinearMap.IsSymmetric)
      (hP : PositiveDefiniteValue (exp A)), positiveLogValue (exp A) hP = A

def positiveLogEigenvectorType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E],
    ∀ (P : E →L[ℝ] E) (hP : PositiveDefiniteValue P) (eigenvalue : ℝ) (v : E),
      P v = eigenvalue • v → positiveLogValue P hP v = Real.log eigenvalue • v

def detExpType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E],
    ∀ (A : E →L[ℝ] E), A.toLinearMap.IsSymmetric →
      (exp A).det = Real.exp (LinearMap.trace ℝ E A.toLinearMap)

def isOpenPositiveDefiniteType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E],
    IsOpen {P : {A : E →L[ℝ] E // A.toLinearMap.IsSymmetric} | PositiveDefiniteValue P.val}

end Specs.GeoEleven.SymmetricMatrixExponential

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricMatrixExponential
import Mathlib.Analysis.Calculus.ContDiff.Defs

open scoped ContDiff Classical
open NormedSpace

noncomputable section

namespace Specs.GeoEleven.PositiveLogSmooth

open Specs.GeoEleven.SymmetricMatrixExponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normed linear space of self-adjoint endomorphisms. -/
def symmetricEnd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (E →L[ℝ] E) where
  carrier := {A | A.toLinearMap.IsSymmetric}
  zero_mem' := LinearMap.IsSymmetric.zero
  add_mem' := fun hA hB => hA.add hB
  smul_mem' := fun r _ hA => hA.smul (by simp)

variable [FiniteDimensional ℝ E]

/-- The positive square root given by exponentiating half of the spectral logarithm. -/
def positiveSqrtValue (P : E →L[ℝ] E) (hP : PositiveDefiniteValue P) : E →L[ℝ] E :=
  exp ((2 : ℝ)⁻¹ • positiveLogValue P hP)

def positiveSqrtType : Type _ :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E], (P : E →L[ℝ] E) → PositiveDefiniteValue P → E →L[ℝ] E

/-- Smoothness on the open positive cone in the self-adjoint subspace. -/
def positiveLogSmoothType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ContDiffOn ℝ ∞
      (fun P : symmetricEnd E => if h : PositiveDefiniteValue P.val then positiveLogValue P.val h else 0)
      {P : symmetricEnd E | PositiveDefiniteValue P.val}

def positiveSqrtSmoothType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ContDiffOn ℝ ∞
      (fun P : symmetricEnd E => if h : PositiveDefiniteValue P.val then positiveSqrtValue P.val h else 0)
      {P : symmetricEnd E | PositiveDefiniteValue P.val}

def positiveSqrtUniqueType : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : E →L[ℝ] E) (hP : PositiveDefiniteValue P),
      PositiveDefiniteValue (positiveSqrtValue P hP) ∧ positiveSqrtValue P hP ^ 2 = P ∧
        ∀ Q : E →L[ℝ] E, PositiveDefiniteValue Q → Q ^ 2 = P → Q = positiveSqrtValue P hP

end Specs.GeoEleven.PositiveLogSmooth

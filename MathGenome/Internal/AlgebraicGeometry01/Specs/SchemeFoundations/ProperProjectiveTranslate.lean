import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveMatrixAction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u v

namespace Specs.SchemeFoundations.ProperProjectiveTranslate

open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.ProjectiveMatrixAction
  (Projective ProjectiveMatrixAction)
open Specs.SchemeFoundations.ProperIntersectionTorCycle (ProperIn IntersectionSupport)

noncomputable section

/-- The free entries of a matrix preserving the coordinate line at `i`. -/
abbrev StabilizerEntries {I : Type v} (i : I) :=
  {ab : I × I // ab.2 ≠ i ∨ ab.1 = i}

/-- The universal matrix with the off-diagonal entries of column `i` set to zero. -/
def stabilizerMatrix (k : Type u) [Field k] {I : Type v} [DecidableEq I] (i : I) :
    Matrix I I (MvPolynomial (StabilizerEntries i) k) :=
  fun a b ↦ if h : b ≠ i ∨ a = i then MvPolynomial.X ⟨(a, b), h⟩ else 0

def StabilizerMatrixType :=
  ∀ (k : Type u) [Field k] {I : Type v} [DecidableEq I] (i : I),
    Matrix I I (MvPolynomial (StabilizerEntries i) k)

def StabilizerDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] {N : ℕ} (i : ULift.{u} (Fin (N + 1))),
    topologicalKrullDim (Spec (.of (Localization.Away (stabilizerMatrix k i).det))) =
      (((N + 1)^2 - N : ℕ) : WithBot ℕ∞)

def ExistsInvertibleMatrixAvoidingStatement : Prop :=
  ∀ {k : Type u} [Field k] [Infinite k] {I : Type v} [Fintype I] [DecidableEq I]
    (f : MvPolynomial (I × I) k), f ≠ 0 →
    ∃ g : Matrix.GeneralLinearGroup I k,
      MvPolynomial.eval (fun ab ↦ g.val ab.1 ab.2) f ≠ 0

def ExistsMatrixWithNormalizedColumnStatement : Prop :=
  ∀ {R : Type u} [CommRing R] {I : Type v} [Fintype I] [DecidableEq I]
    (i : I) (v : I → R), v i = 1 →
    ∃ g : Matrix.GeneralLinearGroup I R, ∀ a, g.val a i = v a

/-- A single translate of an integral closed subvariety is proper against every
member of the finite family. The negative expected dimension case is empty. -/
def ExistsProperTranslateStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {N : ℕ}
    {D : StandardCharts (Spec (.of k)) N} (A : ProjectiveMatrixAction D)
    {C : Scheme.{u}} [IsIntegral C] (iC : C ⟶ Projective k N) [IsClosedImmersion iC]
    (c : ℕ), topologicalKrullDim C = (c : WithBot ℕ∞) →
    ∀ {J : Type u} [Finite J] (Y : J → Scheme.{u}) [∀ j, IsIntegral (Y j)]
      (iY : ∀ j, Y j ⟶ Projective k N) [∀ j, IsClosedImmersion (iY j)]
      (d : J → ℕ), (∀ j, topologicalKrullDim (Y j) = (d j : WithBot ℕ∞)) →
      ∃ g : Matrix.GeneralLinearGroup (Fin (N + 1)) k, ∀ j,
        let S := IntersectionSupport (iY j) (iC ≫ (A.translate g).hom)
        let e : ℤ := (d j : ℤ) + c - N
        ProperIn S e ∧ (e < 0 → S = ∅)

end

end Specs.SchemeFoundations.ProperProjectiveTranslate

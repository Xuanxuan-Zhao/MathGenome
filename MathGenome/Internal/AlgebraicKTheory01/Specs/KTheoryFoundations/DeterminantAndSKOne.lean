import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.AbsoluteKOne
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups

/-! The stable determinant and the special Whitehead group (B05). -/

noncomputable section

universe u

namespace KTheoryFoundations.Specs.DeterminantAndSKOne

open AbsoluteKOne ElementaryGroups StableLinear
open scoped QuotientGroup

variable {R : Type u} [CommRing R]

/-- The ordinary determinant on units of a finite matrix ring. -/
abbrev finiteDet (n : ℕ) : FiniteGL R n →* Rˣ := Matrix.GeneralLinearGroup.det

theorem finiteDet_blockGL {n m : ℕ} (h : n ≤ m) (A : FiniteGL R n) :
    finiteDet m (blockGL h A) = finiteDet n A := by
  apply Units.ext
  let e : Fin n ⊕ Fin (m - n) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  change (Matrix.reindex e e (Matrix.fromBlocks A.val 0 0
    (1 : Matrix (Fin (m - n)) (Fin (m - n)) R))).det = A.val.det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The determinant on the stable group, induced by the compatible finite determinants. -/
def stableDet (R : Type u) [CommRing R] : StableGL R →* Rˣ :=
  lift finiteDet finiteDet_blockGL

/-- The determinant-one subgroup at a finite size, including size zero. -/
def finiteSLSubgroup (R : Type u) [CommRing R] (n : ℕ) : Subgroup (FiniteGL R n) :=
  (finiteDet n).ker

/-- The determinant-one subgroup of the stable general linear group. -/
def stableSLSubgroup (R : Type u) [CommRing R] : Subgroup (StableGL R) :=
  (stableDet R).ker

abbrev stableSL (R : Type u) [CommRing R] := ↥(stableSLSubgroup R)

/-- The stable elementary subgroup restricted to the determinant-one group. -/
def elementaryInSL (R : Type u) [CommRing R] : Subgroup (stableSL R) :=
  (ElementarySubgroup R).subgroupOf (stableSLSubgroup R)

/-- The special Whitehead group is the quotient of stable SL by stable E. -/
abbrev skOne (R : Type u) [CommRing R] := stableSL R ⧸ elementaryInSL R

/-- The determinant on the abelianization. -/
def det (R : Type u) [CommRing R] : KOne R →* Rˣ := Abelianization.lift (stableDet R)

/-- The class of the diagonal with the given unit in the first position. -/
def unitSection (R : Type u) [CommRing R] : Rˣ →* KOne R := of.comp (ofUnit R)

abbrev FiniteDetType := ∀ {R : Type u} [CommRing R] (n : ℕ), FiniteGL R n →* Rˣ
abbrev StableDetType := ∀ (R : Type u) [CommRing R], StableGL R →* Rˣ
abbrev FiniteSLSubgroupType := ∀ (R : Type u) [CommRing R] (n : ℕ), Subgroup (FiniteGL R n)
abbrev StableSLSubgroupType := ∀ (R : Type u) [CommRing R], Subgroup (StableGL R)
abbrev StableSLType := ∀ (R : Type u) [CommRing R], Type u
abbrev ElementaryInSLType := ∀ (R : Type u) [CommRing R], Subgroup (stableSL R)
abbrev SKOneType := ∀ (R : Type u) [CommRing R], Type u
abbrev DetType := ∀ (R : Type u) [CommRing R], KOne R →* Rˣ
abbrev UnitSectionType := ∀ (R : Type u) [CommRing R], Rˣ →* KOne R

def FiniteDetVal : Prop := ∀ {R : Type u} [CommRing R] {n : ℕ} (A : FiniteGL R n),
  (finiteDet n A).val = A.val.det

def FiniteDetBlockGL : Prop := ∀ {R : Type u} [CommRing R] {n m : ℕ}
    (h : n ≤ m) (A : FiniteGL R n),
  finiteDet m (blockGL h A) = finiteDet n A

def FiniteDetTransvection : Prop := ∀ {R : Type u} [CommRing R] {n : ℕ}
    (i j : Fin n) (hij : i ≠ j) (a : R),
  finiteDet n (finiteTransvection i j hij a) = 1

def StableDetOfFinite : Prop := ∀ {R : Type u} [CommRing R] {n : ℕ} (A : FiniteGL R n),
  stableDet R (ofFinite n A) = finiteDet n A

def MemStableSLSubgroup : Prop := ∀ {R : Type u} [CommRing R] (x : StableGL R),
  x ∈ stableSLSubgroup R ↔
    ∃ (n : ℕ) (A : FiniteGL R n), A ∈ finiteSLSubgroup R n ∧ ofFinite n A = x

def ElementaryLeStableSL : Prop := ∀ (R : Type u) [CommRing R],
  ElementarySubgroup R ≤ stableSLSubgroup R

def ElementaryInSLNormal : Prop := ∀ (R : Type u) [CommRing R],
  (elementaryInSL R).Normal

def DetOf : Prop := ∀ {R : Type u} [CommRing R] (x : StableGL R),
  det R (of x) = stableDet R x

def UnitSectionOfDiagonal : Prop := ∀ {R : Type u} [CommRing R] {n : ℕ} (h : 1 ≤ n) (a : Rˣ),
  unitSection R a = of (ofFinite n (unitDiagonal h a))

def DetCompUnitSection : Prop := ∀ (R : Type u) [CommRing R],
  (det R).comp (unitSection R) = MonoidHom.id Rˣ

def DetSurjective : Prop := ∀ (R : Type u) [CommRing R], Function.Surjective (det R)

/-- A special-linear coset corresponds to the class of its representative in the kernel. -/
def EquivDetKer : Prop := ∀ (R : Type u) [CommRing R],
  ∃ h : (elementaryInSL R).Normal,
    letI := h
    ∃ e : skOne R ≃* (det R).ker, ∀ x : stableSL R,
      (e (QuotientGroup.mk x) : KOne R) = of (x : StableGL R)

/-- The inverse product isomorphism multiplies the unit section by the special-linear class. -/
def EquivUnitsProdSKOne : Prop := ∀ (R : Type u) [CommRing R],
  ∃ h : (elementaryInSL R).Normal,
    letI := h
    ∃ e : KOne R ≃* (Rˣ × skOne R),
      ∀ (a : Rˣ) (x : stableSL R),
        e.symm (a, QuotientGroup.mk x) = unitSection R a * of (x : StableGL R)

end KTheoryFoundations.Specs.DeterminantAndSKOne

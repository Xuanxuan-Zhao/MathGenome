import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations

/-- A tower of ambient conflations ending at the indicated object. The index counts
the conflations. Each middle object and the last kernel satisfy the object predicate. -/
inductive AdmissibleResolutionData {H : Type u} [Category.{v} H] [Preadditive H]
    [HasFiniteBiproducts H] (A : ExactStructureData H) (P : ObjectProperty H) :
    ℕ → H → Type (max u v)
  | nil {M : H} (hM : P M) : AdmissibleResolutionData A P 0 M
  | cons {n : ℕ} {K X M : H} (i : K ⟶ X) (p : X ⟶ M) (w : i ≫ p = 0)
      (h : A.IsConflation (ShortComplex.mk i p w)) (hX : P X)
      (tail : AdmissibleResolutionData A P n K) :
      AdmissibleResolutionData A P (n + 1) M

namespace Specs.D02Def

-- These declarations describe polymorphic signatures as values.
set_option linter.checkUnivs false

variable {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]

def AdmissibleResolutionType :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H],
    ExactStructureData H → ObjectProperty H → ℕ → H → Type (max u v)

def admissibleResolutionValue : AdmissibleResolutionType :=
  fun A P n M => AdmissibleResolutionData A P n M

def HasAdmissibleResolutionOfLengthLEType :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H],
    ExactStructureData H → ObjectProperty H → ℕ → ObjectProperty H

def hasAdmissibleResolutionOfLengthLEValue : HasAdmissibleResolutionOfLengthLEType :=
  fun A P r M => ∃ n ≤ r, Nonempty (AdmissibleResolutionData A P n M)

def HasFiniteAdmissibleResolutionType :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H],
    ExactStructureData H → ObjectProperty H → ObjectProperty H

def hasFiniteAdmissibleResolutionValue : HasFiniteAdmissibleResolutionType :=
  fun A P M => ∃ n, Nonempty (AdmissibleResolutionData A P n M)

def LengthSubcategoryType :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H],
    ExactStructureData H → ObjectProperty H → ℕ → Type u

abbrev lengthSubcategoryValue : LengthSubcategoryType :=
  fun A P r => (hasAdmissibleResolutionOfLengthLEValue A P r).FullSubcategory

def LengthSubcategoryInclusionType :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) (r : ℕ), lengthSubcategoryValue A P r ⥤ H

abbrev lengthSubcategoryInclusionValue : LengthSubcategoryInclusionType :=
  fun A P r => (hasAdmissibleResolutionOfLengthLEValue A P r).ι

def IsLengthSubcategoryConflationType :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) (r : ℕ),
    ShortComplex (lengthSubcategoryValue A P r) → Prop

def isLengthSubcategoryConflationValue : IsLengthSubcategoryConflationType :=
  fun A P r S => A.IsConflation (S.map (lengthSubcategoryInclusionValue A P r))

def HasAdmissibleResolutionOfLengthLEZero : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) (M : H),
    hasAdmissibleResolutionOfLengthLEValue A P 0 M ↔ P M

def HasAdmissibleResolutionOfLengthLEIffNonempty : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) [HasZeroObject P.FullSubcategory]
    (r : ℕ) (M : H),
    hasAdmissibleResolutionOfLengthLEValue A P r M ↔
      Nonempty (AdmissibleResolutionData A P r M)

end Specs.D02Def
end KTheoryFoundations

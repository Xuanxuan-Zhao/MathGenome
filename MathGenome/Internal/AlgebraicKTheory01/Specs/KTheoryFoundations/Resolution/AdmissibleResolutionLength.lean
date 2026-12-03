import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Resolution.AdmissibleResolutions

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Resolution

variable {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]

/-- Closure under extensions measured using the chosen ambient conflations. -/
def IsClosedUnderConflationExtensions (A : ExactStructureData H) (P : ObjectProperty H) : Prop :=
  ∀ ⦃S : ShortComplex H⦄, A.IsConflation S → P S.X₁ → P S.X₃ → P S.X₂

/-- Kernels of ambient admissible epimorphisms between objects in the property
also satisfy the property. -/
def IsClosedUnderDeflationKernels (A : ExactStructureData H) (P : ObjectProperty H) : Prop :=
  ∀ ⦃S : ShortComplex H⦄, A.IsConflation S → P S.X₂ → P S.X₃ → P S.X₁

end KTheoryFoundations.Resolution

namespace KTheoryFoundations.Specs.D02Length

open Resolution
open D02Def (hasAdmissibleResolutionOfLengthLEValue hasFiniteAdmissibleResolutionValue
  lengthSubcategoryValue isLengthSubcategoryConflationValue)

local notation "L" => hasAdmissibleResolutionOfLengthLEValue
local notation "F" => hasFiniteAdmissibleResolutionValue

set_option linter.checkUnivs false

def LengthZero : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H), L A P 0 = P

def LengthMonotone : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H), Monotone (L A P)

def LengthExhaustive : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H),
    (∀ M, F A P M) → ∀ M, ∃ r, L A P r M

def KernelOfDeflationToResolvingObject : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) [HasZeroObject P.FullSubcategory],
    IsClosedUnderDeflationKernels A P →
    ∀ (r : ℕ) ⦃S : ShortComplex H⦄, A.IsConflation S → L A P r S.X₂ → P S.X₃ →
      L A P r S.X₁

def LengthExtensionClosed : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) [HasZeroObject P.FullSubcategory],
    IsClosedUnderConflationExtensions A P → IsClosedUnderDeflationKernels A P →
    (∀ M, F A P M) →
    ∀ r, IsClosedUnderConflationExtensions A (L A P r)

def KernelOfDeflationFromResolvingObject : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) [HasZeroObject P.FullSubcategory],
    IsClosedUnderConflationExtensions A P → IsClosedUnderDeflationKernels A P →
    (∀ M, F A P M) →
    ∀ (r : ℕ) ⦃S : ShortComplex H⦄, A.IsConflation S → P S.X₂ → L A P (r + 1) S.X₃ →
      L A P r S.X₁

/-- In particular, the inclusion of the preceding length subcategory is closed
under admissible subobjects in the current length subcategory. -/
def KernelOfDeflationFromPrecedingLength : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) [HasZeroObject P.FullSubcategory],
    IsClosedUnderConflationExtensions A P → IsClosedUnderDeflationKernels A P →
    (∀ M, F A P M) →
    ∀ (r : ℕ) ⦃S : ShortComplex H⦄, A.IsConflation S → L A P r S.X₂ → L A P (r + 1) S.X₃ →
      L A P r S.X₁

/-- The first conflation of the resolution is inside the larger full subcategory
since both of its first two terms belong to the preceding one. -/
def OneStepResolutionFromPrecedingLength : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) [HasZeroObject P.FullSubcategory],
    ∀ (r : ℕ) (M : H), L A P (r + 1) M →
      ∃ (K Q : H) (i : K ⟶ Q) (p : Q ⟶ M) (w : i ≫ p = 0),
        A.IsConflation (ShortComplex.mk i p w) ∧ L A P r K ∧ L A P r Q

def LengthInheritedExact : Prop :=
  ∀ {H : Type u} [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
    (A : ExactStructureData H) (P : ObjectProperty H) [HasZeroObject P.FullSubcategory],
    IsClosedUnderConflationExtensions A P → IsClosedUnderDeflationKernels A P →
    (∀ M, F A P M) →
    ∀ r, ∃ b : HasFiniteBiproducts (lengthSubcategoryValue A P r),
      ∃ B : @ExactStructureData (lengthSubcategoryValue A P r) _ _ b,
        ∀ S, B.IsConflation S ↔ isLengthSubcategoryConflationValue A P r S

end KTheoryFoundations.Specs.D02Length

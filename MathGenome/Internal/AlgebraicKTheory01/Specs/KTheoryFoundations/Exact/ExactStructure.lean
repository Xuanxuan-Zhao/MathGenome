import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Exact structures (C01)

The common data live here so that later specifications can formulate statements about
the same chosen exact structure without importing an implementation.
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u' v'

namespace KTheoryFoundations

namespace ExactStructureData

variable {E : Type u} [Category.{v} E] [Preadditive E]

/-- A first leg of a selected pair. -/
def IsFirstLeg (P : ShortComplex E → Prop) {X Y : E} (i : X ⟶ Y) : Prop :=
  ∃ (Z : E) (p : Y ⟶ Z) (w : i ≫ p = 0), P (ShortComplex.mk i p w)

/-- A second leg of a selected pair. -/
def IsSecondLeg (P : ShortComplex E → Prop) {Y Z : E} (p : Y ⟶ Z) : Prop :=
  ∃ (X : E) (i : X ⟶ Y) (w : i ≫ p = 0), P (ShortComplex.mk i p w)

end ExactStructureData

/-- An exact structure on an additive category. Finite biproducts of the ambient
category provide its chosen zero object and its finite direct sums. -/
structure ExactStructureData (E : Type u) [Category.{v} E] [Preadditive E]
    [HasFiniteBiproducts E] where
  /-- The specified class of kernel–cokernel pairs. -/
  IsConflation : ShortComplex E → Prop
  /-- The first leg is a kernel of the second. -/
  isKernel : ∀ ⦃S : ShortComplex E⦄, IsConflation S →
    Nonempty (IsLimit (KernelFork.ofι S.f S.zero))
  /-- The second leg is a cokernel of the first. -/
  isCokernel : ∀ ⦃S : ShortComplex E⦄, IsConflation S →
    Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))
  /-- Membership is invariant under isomorphism of pairs. -/
  conflation_of_iso : ∀ ⦃S T : ShortComplex E⦄, (S ≅ T) → IsConflation S → IsConflation T
  /-- Axiom (E0). -/
  admissibleMono_id : ∀ X : E, ExactStructureData.IsFirstLeg IsConflation (𝟙 X)
  /-- Dual of (E0). -/
  admissibleEpi_id : ∀ X : E, ExactStructureData.IsSecondLeg IsConflation (𝟙 X)
  /-- Axiom (E1). -/
  admissibleMono_comp : ∀ ⦃X Y Z : E⦄ ⦃i : X ⟶ Y⦄ ⦃j : Y ⟶ Z⦄,
    ExactStructureData.IsFirstLeg IsConflation i → ExactStructureData.IsFirstLeg IsConflation j →
    ExactStructureData.IsFirstLeg IsConflation (i ≫ j)
  /-- Dual of (E1). -/
  admissibleEpi_comp : ∀ ⦃X Y Z : E⦄ ⦃p : X ⟶ Y⦄ ⦃q : Y ⟶ Z⦄,
    ExactStructureData.IsSecondLeg IsConflation p → ExactStructureData.IsSecondLeg IsConflation q →
    ExactStructureData.IsSecondLeg IsConflation (p ≫ q)
  /-- Axiom (E2). The leg out of the new source is admissible. -/
  admissibleMono_pushout : ∀ ⦃X Y X' : E⦄ ⦃i : X ⟶ Y⦄,
    ExactStructureData.IsFirstLeg IsConflation i → ∀ f : X ⟶ X',
    ∃ (P : E) (j : Y ⟶ P) (i' : X' ⟶ P),
      IsPushout i f j i' ∧ ExactStructureData.IsFirstLeg IsConflation i'
  /-- Dual of (E2). The leg into the new target is admissible. -/
  admissibleEpi_pullback : ∀ ⦃Y Z Z' : E⦄ ⦃p : Y ⟶ Z⦄,
    ExactStructureData.IsSecondLeg IsConflation p → ∀ f : Z' ⟶ Z,
    ∃ (P : E) (q : P ⟶ Y) (p' : P ⟶ Z'),
      IsPullback q p' p f ∧ ExactStructureData.IsSecondLeg IsConflation p'

namespace Specs.C01

-- These declarations describe polymorphic signatures as values.
set_option linter.checkUnivs false

def ExactStructureType :=
  ∀ (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E], Type (max u v)

def exactStructureValue : ExactStructureType :=
  fun E _ _ _ => ExactStructureData E

def AdmissibleLegType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → ∀ {X Y : E}, (X ⟶ Y) → Prop

def admissibleMonoValue : AdmissibleLegType :=
  fun {_} [_] [_] [_] A {_ _} i => ExactStructureData.IsFirstLeg A.IsConflation i

def admissibleEpiValue : AdmissibleLegType :=
  fun {_} [_] [_] [_] A {_ _} p => ExactStructureData.IsSecondLeg A.IsConflation p

def IsExactFunctorType :=
  ∀ {E : Type u} {D : Type u'} [Category.{v} E] [Category.{v'} D]
    [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D],
    ExactStructureData E → ExactStructureData D → (E ⥤ D) → Prop

def isExactFunctorValue : IsExactFunctorType :=
  fun A B F => ∃ h : F.Additive,
    letI := h
    ∀ ⦃S : ShortComplex _⦄, A.IsConflation S → B.IsConflation (S.map F)

def ZeroObjectType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → E

noncomputable def zeroObjectValue : ZeroObjectType := fun _ => 0

def IsZeroZeroObject : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), IsZero (zeroObjectValue A)

def ConflationCompZero : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) {S : ShortComplex E}, A.IsConflation S → S.f ≫ S.g = 0

def FIsKernelType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) {S : ShortComplex E},
    A.IsConflation S → IsLimit (KernelFork.ofι S.f S.zero)

noncomputable def fIsKernelValue : FIsKernelType :=
  fun {_} [_] [_] [_] A {_} h => Classical.choice (A.isKernel h)

def GIsCokernelType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) {S : ShortComplex E},
    A.IsConflation S → IsColimit (CokernelCofork.ofπ S.g S.zero)

noncomputable def gIsCokernelValue : GIsCokernelType :=
  fun {_} [_] [_] [_] A {_} h => Classical.choice (A.isCokernel h)

end Specs.C01
end KTheoryFoundations

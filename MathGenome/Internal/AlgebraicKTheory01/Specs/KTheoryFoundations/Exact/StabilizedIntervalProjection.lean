import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.MarkedIntervals
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

/-! The interval quotient, its strict fibers, and cartesian base change. -/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v u₁ v₁

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.Specs.IntervalProjection

open MarkedIntervals Action.Stabilized
attribute [local instance] C03.categoryValue hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable (A : ExactStructureData E)

abbrev quotientObj (I : Marked A) : QuillenObject A := ⟨I.complex.X₃⟩

/-- The apex is a cokernel of the outer kernel in the inner middle object,
and both span legs are induced by the original interval arrows. -/
def Presents {I J : Marked A} (f : I ⟶ J)
    (S : C03.AdmissibleSpan A I.complex.X₃ J.complex.X₃) : Prop :=
  ∃ (d : I.complex.X₂ ⟶ S.apex)
    (w : (leftLeg A f.hom ≫ I.complex.f) ≫ d = 0),
    A.IsConflation (ShortComplex.mk (leftLeg A f.hom ≫ I.complex.f) d w) ∧
    d ≫ S.l = I.complex.g ∧ d ≫ S.r = rightLeg A f.hom ≫ J.complex.g

def Projects (q : Marked A ⥤ QuillenObject A) : Prop :=
  ∃ h : ∀ I, q.obj I = quotientObj A I,
    ∀ {I J : Marked A} (f : I ⟶ J), ∀ a : quotientObj A I ⟶ quotientObj A J,
      (eqToHom (h I).symm ≫ q.map f ≫ eqToHom (h J) = a) ↔
      ∃ S : C03.AdmissibleSpan A I.complex.X₃ J.complex.X₃,
        Presents A f S ∧ C03.classOfSpanValue S = a

def Stabilizes (q : Marked A ⥤ QuillenObject A)
    (p : StabilizedMarked A ⥤ QuillenObject A) : Prop :=
  ∃ (ha : ∀ X, p.obj X = q.obj X.interval)
    (hb : ∀ (T : E) (I : Marked A), q.obj (markedAdd A T I) = q.obj I),
    ∀ {X Y : StabilizedMarked A} (f : Rep (markedAction A) X Y),
      eqToHom (ha X).symm ≫ p.map (represented f) ≫ eqToHom (ha Y) =
        eqToHom (hb f.summand X.interval).symm ≫ q.map f.leg

/-- The lift over a span uses the inverse image of its right leg and the
composite deflation to the specified source quotient. -/
def PullbackLift {I J : Marked A} (f : I ⟶ J)
    (S : C03.AdmissibleSpan A I.complex.X₃ J.complex.X₃) : Prop :=
  ∃ d : I.complex.X₂ ⟶ S.apex,
    IsPullback (rightLeg A f.hom) d J.complex.g S.r ∧ d ≫ S.l = I.complex.g

def zeroLift {I J : Marked A} (L : E) (f : I ⟶ J) :
    (⟨L, I⟩ : StabilizedMarked A) ⟶ ⟨L, J⟩ :=
  represented ⟨0, C07.leftUnit L, ((markedAction A).unit I).hom ≫ f⟩

def LiftsSpans (q : Marked A ⥤ QuillenObject A)
    (p : StabilizedMarked A ⥤ QuillenObject A) : Prop :=
  (∀ (J : Marked A) (C : E) (S : C03.AdmissibleSpan A C J.complex.X₃),
    ∃ (I : Marked A) (h : I.complex.X₃ = C) (f : I ⟶ J),
      PullbackLift A f (h ▸ S)) ∧
  (∀ {I J : Marked A} (f : I ⟶ J)
    (S : C03.AdmissibleSpan A I.complex.X₃ J.complex.X₃), PullbackLift A f S →
      q.IsStronglyCartesian (q.map f) f ∧
        ∀ L : E, p.IsStronglyCartesian (p.map (zeroLift A L f)) (zeroLift A L f))

def FiberIdentification {D : Type*} {W : Type*} [Category D] [Category W]
    (q : W ⥤ QuillenObject A) (C : E) (F : D ⥤ W) : Prop :=
  ∃ h : F ⋙ q = (Functor.const D).obj (⟨C⟩ : QuillenObject A),
    (Functor.Fiber.inducedFunctor h).IsEquivalence

end IntervalProjection

section BaseChange

variable {B : Type*} {W : Type*} [Category B] [Category W]
variable (p : W ⥤ B)

open Functor

/-- The strict fiber includes in the comma category by its identity arrow. -/
def strictFiberToComma (C : B) : Fiber p C ⥤ StructuredArrow C p where
  obj X := StructuredArrow.mk (eqToHom X.2.symm)
  map {X Y} f := StructuredArrow.homMk (Fiber.fiberInclusion.map f) (by
    change eqToHom X.property.symm ≫ p.map (Fiber.fiberInclusion.map f) =
      eqToHom Y.property.symm
    rw [IsHomLift.fac' p (𝟙 C) (Fiber.fiberInclusion.map f)]
    simp)
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

/-- Base change is comma precomposition between the fiber inclusion and the
cartesian retraction. -/
def fiberBaseChange (R : ∀ C : B, StructuredArrow C p ⥤ Fiber p C)
    {C D : B} (f : C ⟶ D) : Fiber p D ⥤ Fiber p C :=
  strictFiberToComma p D ⋙ StructuredArrow.map f ⋙ R C

/-- The unit and composition comparisons obey both unit laws and the
associativity law. The laws are stated componentwise in the strict fiber. -/
def CoherentBaseChange (R : ∀ C : B, StructuredArrow C p ⥤ Fiber p C) : Prop :=
  ∃ (unit : ∀ C : B, fiberBaseChange p R (𝟙 C) ≅ 𝟭 (Fiber p C))
    (comp : ∀ {C D F : B} (f : C ⟶ D) (g : D ⟶ F),
      fiberBaseChange p R (f ≫ g) ≅ fiberBaseChange p R g ⋙ fiberBaseChange p R f),
    (∀ {C D : B} (f : C ⟶ D) (X : Fiber p D),
      (comp (𝟙 C) f).hom.app X ≫ (unit C).hom.app ((fiberBaseChange p R f).obj X) =
        eqToHom (congrArg (fun a => (fiberBaseChange p R a).obj X) (Category.id_comp f))) ∧
    (∀ {C D : B} (f : C ⟶ D) (X : Fiber p D),
      (comp f (𝟙 D)).hom.app X ≫ (fiberBaseChange p R f).map ((unit D).hom.app X) =
        eqToHom (congrArg (fun a => (fiberBaseChange p R a).obj X) (Category.comp_id f))) ∧
    (∀ {C D F G : B} (f : C ⟶ D) (g : D ⟶ F) (h : F ⟶ G) (X : Fiber p G),
      (comp (f ≫ g) h).hom.app X ≫ (comp f g).hom.app ((fiberBaseChange p R h).obj X) =
        eqToHom (congrArg (fun a => (fiberBaseChange p R a).obj X) (Category.assoc f g h)) ≫
          (comp f (g ≫ h)).hom.app X ≫ (fiberBaseChange p R f).map ((comp g h).hom.app X))

/-- A choice of cartesian retractions of the comma categories, with the
composition and precomposition comparisons for base change. -/
def CartesianBaseChange : Prop :=
  ∃ (R : ∀ C : B, StructuredArrow C p ⥤ Fiber p C)
    (adj : ∀ C : B, strictFiberToComma p C ⊣ R C),
    (∀ (C : B) (Z : StructuredArrow C p),
      p.IsStronglyCartesian Z.hom ((adj C).counit.app Z).right) ∧
    (∀ C : B,
      Nonempty ((strictFiberToComma p C ⋙ R C) ≅ 𝟭 (Fiber p C))) ∧
    (∀ {C D : B} (f : C ⟶ D),
      Nonempty ((StructuredArrow.map f ⋙ R C) ≅
        (R D ⋙ strictFiberToComma p D ⋙ StructuredArrow.map f ⋙ R C))) ∧
    CoherentBaseChange p R

end BaseChange

namespace IntervalProjection

open MarkedIntervals
attribute [local instance] C03.categoryValue

def QuotientProjection : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), ∃ q : Marked A ⥤ QuillenObject A, Projects A q

def StabilizedProjection : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (q : Marked A ⥤ QuillenObject A), Projects A q →
    ∃ p : StabilizedMarked A ⥤ QuillenObject A, Stabilizes A q p

def IntervalFibration : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E),
    ∃ (q : Marked A ⥤ QuillenObject A) (p : StabilizedMarked A ⥤ QuillenObject A),
      Projects A q ∧ Stabilizes A q p ∧ LiftsSpans A q p ∧ q.IsFibered ∧ p.IsFibered ∧
      (∀ C : E, FiberIdentification A q C (Fixed.toMarked A C) ∧
        FiberIdentification A p C (stabilizedFixedForget A C)) ∧
      CartesianBaseChange q ∧ CartesianBaseChange p

def IntervalBaseChange : Prop :=
  ∀ {B : Type u} {W : Type v} [Category.{u₁} B] [Category.{v₁} W]
    (p : W ⥤ B), p.IsFibered → CartesianBaseChange p

end IntervalProjection
end KTheoryFoundations.Specs

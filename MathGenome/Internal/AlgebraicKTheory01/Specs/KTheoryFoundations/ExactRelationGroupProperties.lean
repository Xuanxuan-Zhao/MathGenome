import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroup
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ProjectiveModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

universe w v u

namespace KTheoryFoundations

noncomputable section

/-- The small type of isomorphism classes of objects of an essentially small category. -/
abbrev DirectSumClass (E : Type u) [Category.{v} E] [EssentiallySmall.{w} E] : Type w :=
  ExactKZeroPresentation.ObjectClasses.{w} E

namespace DirectSumClass

open ExactKZeroPresentation

variable {E : Type u} [Category.{v} E] [EssentiallySmall.{w} E]

/-- The isomorphism class of an object. -/
abbrev of (X : E) : DirectSumClass.{w} E := objectClass.{w} X

private def representative (a : DirectSumClass.{w} E) : E :=
  (fromSkeleton E).obj ((equivShrink (Skeleton E)).symm a)

variable [Preadditive E] [HasFiniteBiproducts E]

private def addClasses (a b : DirectSumClass.{w} E) : DirectSumClass.{w} E :=
  of (representative a ⊞ representative b)

private theorem addClasses_of (X Y : E) :
    addClasses (of.{w} X) (of.{w} Y) = of.{w} (X ⊞ Y) := by
  have repIso (T : E) : representative (of.{w} T) ≅ T := by
    simpa only [representative, of, objectClass, Equiv.symm_apply_apply] using
      fromSkeletonToSkeletonIso T
  exact objectClass_eq_iff.mpr ⟨biprod.mapIso (repIso X) (repIso Y)⟩

/-- The direct-sum monoid, with unit the isomorphism class of a zero object. -/
instance : AddCommMonoid (DirectSumClass.{w} E) where
  zero := of (0 : E)
  add := addClasses
  zero_add a := by
    obtain ⟨X, rfl⟩ := objectClass_surjective.{w} a
    change addClasses (of (0 : E)) (of X) = of X
    rw [addClasses_of]
    exact objectClass_eq_iff.mpr ⟨(isoZeroBiprod (X := (0 : E)) (Y := X) (isZero_zero E)).symm⟩
  add_zero a := by
    obtain ⟨X, rfl⟩ := objectClass_surjective.{w} a
    change addClasses (of X) (of (0 : E)) = of X
    rw [addClasses_of]
    exact objectClass_eq_iff.mpr ⟨(isoBiprodZero (X := X) (Y := (0 : E)) (isZero_zero E)).symm⟩
  add_assoc a b c := by
    obtain ⟨X, rfl⟩ := objectClass_surjective.{w} a
    obtain ⟨Y, rfl⟩ := objectClass_surjective.{w} b
    obtain ⟨Z, rfl⟩ := objectClass_surjective.{w} c
    change addClasses (addClasses (of X) (of Y)) (of Z) =
      addClasses (of X) (addClasses (of Y) (of Z))
    simp only [addClasses_of]
    exact objectClass_eq_iff.mpr ⟨biprod.associator X Y Z⟩
  add_comm a b := by
    obtain ⟨X, rfl⟩ := objectClass_surjective.{w} a
    obtain ⟨Y, rfl⟩ := objectClass_surjective.{w} b
    change addClasses (of X) (of Y) = addClasses (of Y) (of X)
    simp only [addClasses_of]
    exact objectClass_eq_iff.mpr ⟨biprod.braiding X Y⟩
  nsmul := @nsmulRec _ ⟨of (0 : E)⟩ ⟨addClasses⟩

theorem of_biprod (X Y : E) : of.{w} (X ⊞ Y) = of.{w} X + of.{w} Y :=
  (addClasses_of X Y).symm

end DirectSumClass

namespace Specs.A06

open A06Def
open _root_.Specs.KTheoryFoundations (MonoidCompletion)
open _root_.Specs.KTheoryFoundations.MonoidCompletion (of)

/-- The category of finite projectives is essentially small as a full subcategory
of the category of finitely generated modules over the opposite ring. -/
instance finiteProjectiveEssentiallySmall (R : Type u) [Ring R] :
    EssentiallySmall.{u} (FiniteProjective.{u,v} R) := by
  let h : IsFiniteProjective.{u,v} R ≤ ModuleCat.isFG Rᵐᵒᵖ := fun _ h => h.1
  let F : FiniteProjective.{u,v} R ⥤ FGModuleCat.{v} Rᵐᵒᵖ := ObjectProperty.ιOfLE h
  let : F.Full := (ObjectProperty.fullyFaithfulιOfLE h).full
  let : F.Faithful := (ObjectProperty.fullyFaithfulιOfLE h).faithful
  exact essentiallySmall_of_fully_faithful F

/-- For the split structure the relation group is the group completion of the
direct-sum monoid, by the map taking each generator to its completed class. -/
def SplitComparison : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    [EssentiallySmall.{w} E] (A : ExactStructureData E),
    (∀ S : ShortComplex E, A.IsConflation S ↔ Nonempty S.Splitting) →
    ∃ e : exactKZeroValue.{w} A ≃+ MonoidCompletion (DirectSumClass.{w} E),
      ∀ X : E, e (ofObjValue.{w} A X) = of (DirectSumClass.of.{w} X)

/-- The inherited exact structure on finite projective right modules computes
the projective Grothendieck group of the ring. -/
def ProjectiveComparison : Prop :=
  ∀ (R : Type u) [Ring R] [HasFiniteBiproducts (FiniteProjective.{u,max u v} R)]
    (A : ExactStructureData (FiniteProjective.{u,max u v} R)),
    (∀ S : ShortComplex (FiniteProjective.{u,max u v} R),
      A.IsConflation S ↔ (S.map (inclusion R)).ShortExact) →
    ∃ e : exactKZeroValue.{u} A ≃+ KZero R,
      ∀ P : FiniteProjective.{u,max u v} R, e (ofObjValue.{u} A P) = KZero.of P

/-- The finite projective category admits the inherited split structure, and
its relation group agrees with (K_0(R)) on each object class. -/
def ProjectiveInheritedComparison : Prop :=
  ∀ (R : Type u) [Ring R],
    ∃ h : HasFiniteBiproducts (FiniteProjective.{u,max u v} R),
      letI := h
      ∃ A : ExactStructureData (FiniteProjective.{u,max u v} R),
        (∀ S : ShortComplex (FiniteProjective.{u,max u v} R),
          (A.IsConflation S ↔ Nonempty S.Splitting) ∧
          (A.IsConflation S ↔ (S.map (inclusion R)).ShortExact)) ∧
        ∃ e : exactKZeroValue.{u} A ≃+ KZero R,
          ∀ P : FiniteProjective.{u,max u v} R, e (ofObjValue.{u} A P) = KZero.of P

end Specs.A06
end
end KTheoryFoundations

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ProjectiveModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationUniversalProperty
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroupProperties
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe w v u m

namespace KTheoryFoundations

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace ExactKZero

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  [EssentiallySmall.{w} E]

private theorem ofObj_biprod (A : ExactStructure E) (X Y : E) :
    ofObj.{w} A (X ⊞ Y) = ofObj.{w} A X + ofObj.{w} A Y :=
  ofObj_conflation A (A.biprod_isConflation X Y)

private theorem ofObj_zero (A : ExactStructure E) : ofObj.{w} A (0 : E) = 0 := by
  have h := (ofObj_iso.{w} A (isoBiprodZero (X := (0 : E)) (isZero_zero E))).trans
    (ofObj_biprod A (0 : E) 0)
  apply add_left_cancel (a := ofObj.{w} A (0 : E))
  simpa only [add_zero] using h.symm

/-- The comparison works for any model of the isomorphism-class monoid. -/
private theorem exists_addEquiv_of_classMonoid
    (A : ExactStructure E) (hSplit : ∀ S : ShortComplex E, A.IsConflation S → Nonempty S.Splitting)
    {M : Type m} [AddCommMonoid M] (c : E → M) (hcSurj : Function.Surjective c)
    (hcIso : ∀ X Y, c X = c Y ↔ Nonempty (X ≅ Y))
    (hcZero : c 0 = 0) (hcAdd : ∀ X Y, c (X ⊞ Y) = c X + c Y) :
    ∃ e : ExactKZero.{w} A ≃+ MonoidCompletion M,
      ∀ X, e (ofObj.{w} A X) = MonoidCompletion.of (c X) := by
  obtain ⟨f, hf, _⟩ := existsUnique_lift.{w} A
    (fun X => MonoidCompletion.of (c X))
    (fun {X Y} i => congrArg MonoidCompletion.of ((hcIso X Y).2 ⟨i⟩))
    (by
      intro S hS
      obtain ⟨s⟩ := hSplit S hS
      rw [(hcIso _ _).2 ⟨s.isoBinaryBiproduct⟩, hcAdd, map_add])
  let representative (a : M) : E := (hcSurj a).choose
  have hRep (X : E) : ofObj.{w} A (representative (c X)) = ofObj.{w} A X := by
    have h : c (representative (c X)) = c X := (hcSurj (c X)).choose_spec
    obtain ⟨i⟩ := (hcIso _ _).1 h
    exact ofObj_iso A i
  let onClasses : M →+ ExactKZero.{w} A :=
    { toFun := fun a => ofObj A (representative a)
      map_zero' := by
        simpa only [hcZero, ofObj_zero] using hRep (0 : E)
      map_add' := by
        intro a b
        obtain ⟨X, rfl⟩ := hcSurj a
        obtain ⟨Y, rfl⟩ := hcSurj b
        rw [← hcAdd, hRep, ofObj_biprod, hRep X, hRep Y] }
  let g := MonoidCompletion.lift onClasses
  have hg (X : E) : g (MonoidCompletion.of (c X)) = ofObj.{w} A X :=
    (DFunLike.congr_fun (MonoidCompletion.lift_comp_of onClasses) (c X)).trans (hRep X)
  have left : g.comp f = AddMonoidHom.id (ExactKZero.{w} A) := by
    apply hom_ext A
    intro X
    exact (congrArg g (hf X)).trans (hg X)
  have right : f.comp g = AddMonoidHom.id (MonoidCompletion M) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    apply AddMonoidHom.ext
    intro a
    obtain ⟨X, rfl⟩ := hcSurj a
    exact (congrArg f (hg X)).trans (hf X)
  exact ⟨{ toFun := f
           invFun := g
           left_inv := DFunLike.congr_fun left
           right_inv := DFunLike.congr_fun right
           map_add' := f.map_add }, hf⟩

/-- For a split exact structure, the relation group completes the direct-sum monoid. -/
theorem exists_addEquiv_completion_of_split (A : ExactStructure E)
    (hSplit : ∀ S : ShortComplex E, A.IsConflation S ↔ Nonempty S.Splitting) :
    ∃ e : ExactKZero.{w} A ≃+ MonoidCompletion (DirectSumClass.{w} E),
      ∀ X : E, e (ofObj.{w} A X) = MonoidCompletion.of (DirectSumClass.of.{w} X) :=
  exists_addEquiv_of_classMonoid A (fun S => (hSplit S).mp)
    DirectSumClass.of ExactKZeroPresentation.objectClass_surjective
    (fun _ _ => ExactKZeroPresentation.objectClass_eq_iff) rfl DirectSumClass.of_biprod

open private splitting_iff_ambient_shortExact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ProjectiveModuleCategory

/-- Ambient short exact sequences yield exactly the projective Grothendieck group. -/
theorem exists_addEquiv_projective (R : Type u) [Ring R]
    [HasFiniteBiproducts (FiniteProjective.{u,max u v} R)]
    (A : ExactStructure (FiniteProjective.{u,max u v} R))
    (hAmbient : ∀ S : ShortComplex (FiniteProjective.{u,max u v} R),
      A.IsConflation S ↔ (S.map (FiniteProjective.inclusion R)).ShortExact) :
    ∃ e : ExactKZero.{u} A ≃+ KZero R,
      ∀ P : FiniteProjective.{u,max u v} R, e (ofObj.{u} A P) = KZero.of P := by
  have hSurj : Function.Surjective (ProjectiveClass.of : FiniteProjective.{u,max u v} R → _) := by
    intro a
    obtain ⟨P, hP⟩ := ProjectiveClass.of_surjective a
    let e : ULift.{v} P.obj ≃ₗ[Rᵐᵒᵖ] P.obj := ULift.moduleEquiv
    let Q : FiniteProjective.{u,max u v} R :=
      ⟨ModuleCat.of Rᵐᵒᵖ (ULift.{v} P.obj),
        Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
    exact ⟨Q, ((ProjectiveClass.of_eq_iff Q P).2 ⟨e⟩).trans hP⟩
  have hZero : ProjectiveClass.of (0 : FiniteProjective.{u,max u v} R) = 0 := by
    let i := (isZero_zero (FiniteProjective.{u,max u v} R)).iso (FiniteProjective.zero_isZero R)
    exact ((ProjectiveClass.of_eq_iff_iso _ _).2 ⟨i⟩).trans (ProjectiveClass.of_zero R)
  have hAdd (P Q : FiniteProjective.{u,max u v} R) :
      ProjectiveClass.of (P ⊞ Q) = ProjectiveClass.of P + ProjectiveClass.of Q := by
    let i := (biprod.uniqueUpToIso P Q (FiniteProjective.directSum_isBilimit P Q).some).symm
    exact ((ProjectiveClass.of_eq_iff_iso _ _).2 ⟨i⟩).trans (ProjectiveClass.of_directSum P Q)
  exact exists_addEquiv_of_classMonoid A
    (fun S hS => (splitting_iff_ambient_shortExact S).mpr ((hAmbient S).mp hS))
    ProjectiveClass.of hSurj ProjectiveClass.of_eq_iff_iso hZero hAdd

end ExactKZero

namespace FiniteProjective

/-- The inherited split exact structure exists and recovers the projective (K_0). -/
theorem exists_exactStructure_addEquiv (R : Type u) [Ring R] :
    ∃ h : HasFiniteBiproducts (FiniteProjective.{u,max u v} R),
      letI := h
      ∃ A : ExactStructure (FiniteProjective.{u,max u v} R),
        (∀ S : ShortComplex (FiniteProjective.{u,max u v} R),
          (A.IsConflation S ↔ Nonempty S.Splitting) ∧
          (A.IsConflation S ↔ (S.map (inclusion R)).ShortExact)) ∧
        ∃ e : ExactKZero.{u} A ≃+ KZero R,
          ∀ P : FiniteProjective.{u,max u v} R, e (ExactKZero.ofObj.{u} A P) = KZero.of P := by
  obtain ⟨h, A, hA⟩ := exactStructure_exists.{u,max u v} R
  exact ⟨h, A, hA, @ExactKZero.exists_addEquiv_projective R _ h A (fun S => (hA S).2)⟩

end FiniteProjective
end KTheoryFoundations

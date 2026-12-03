import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.FiniteModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroup
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-! The finite-module Grothendieck group and the comparison on projective classes. -/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.A07

noncomputable section

open C02Modules ExactKZeroPresentation

variable (R : Type u) [Ring R]

instance finiteModuleEssentiallySmall :
    EssentiallySmall.{u} (finiteModuleCategoryValue.{u, v} R) :=
  inferInstanceAs (EssentiallySmall.{u} (FGModuleCat.{v} Rᵐᵒᵖ))

/-- The full inclusion of finite projective right modules into finite right modules. -/
def fromProjectivesValue : FiniteProjective.{u, v} R ⥤ finiteModuleCategoryValue.{u, v} R :=
  ObjectProperty.ιOfLE (fun _ h => h.1)

instance fromProjectivesAdditive : (fromProjectivesValue.{u, v} R).Additive where
  map_add := by intros; rfl

set_option linter.checkUnivs false in
def FromProjectivesType :=
  ∀ (R : Type u) [Ring R], FiniteProjective.{u, v} R ⥤ finiteModuleCategoryValue.{u, v} R

variable [IsNoetherianRing Rᵐᵒᵖ]

/-- The relators for the usual short exact sequences in the finite-module category. -/
def relationsValue :
    AddSubgroup (FreeAbelianGroup (ObjectClasses.{u} (finiteModuleCategoryValue.{u, v} R))) :=
  AddSubgroup.closure
    {r | ∃ S : ShortComplex (finiteModuleCategoryValue.{u, v} R), S.ShortExact ∧
      generator S.X₂ - generator S.X₁ - generator S.X₃ = r}

def GZeroType := ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ], Type u

abbrev gZeroValue : GZeroType.{u} :=
  fun R _ _ =>
    FreeAbelianGroup (ObjectClasses.{u} (finiteModuleCategoryValue.{u, v} R)) ⧸
      relationsValue.{u, v} R

set_option linter.checkUnivs false in
def OfType :=
  ∀ {R : Type u} [Ring R] [IsNoetherianRing Rᵐᵒᵖ],
    finiteModuleCategoryValue.{u, v} R → gZeroValue.{u, v} R

def ofValue : OfType.{u, v} :=
  fun {R} _ _ M => QuotientAddGroup.mk' (relationsValue.{u, v} R) (generator M)

private theorem of_iso {X Y : finiteModuleCategoryValue.{u, v} R} (i : X ≅ Y) :
    ofValue X = ofValue Y :=
  congrArg (fun c => QuotientAddGroup.mk' (relationsValue.{u, v} R) (FreeAbelianGroup.of c))
    (objectClass_eq_iff.mpr ⟨i⟩)

private theorem of_shortExact {S : ShortComplex (finiteModuleCategoryValue.{u, v} R)}
    (hS : S.ShortExact) : ofValue S.X₂ = ofValue S.X₁ + ofValue S.X₃ := by
  apply sub_eq_zero.mp
  let r := generator S.X₂ - generator S.X₁ - generator S.X₃
  have h : QuotientAddGroup.mk' (relationsValue.{u, v} R) r = 0 :=
    (QuotientAddGroup.eq_zero_iff r).2 (AddSubgroup.subset_closure ⟨S, hS, rfl⟩)
  simpa only [r, map_sub, map_add, sub_sub, ofValue] using h

private theorem of_projective_directSum (P Q : FiniteProjective.{u, v} R) :
    ofValue ((fromProjectivesValue R).obj (directSum P Q)) =
      ofValue ((fromProjectivesValue R).obj P) + ofValue ((fromProjectivesValue R).obj Q) := by
  let b := directSumBicone P Q
  let S := ShortComplex.mk b.inl b.snd b.inl_snd
  let s : S.Splitting :=
    { r := b.fst
      s := b.inr
      f_r := b.inl_fst
      s_g := b.inr_snd
      id := by
        apply ObjectProperty.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (P.obj × Q.obj) at x
        change (x.1, 0) + (0, x.2) = x
        simp }
  let Z := (fromProjectivesValue R).obj (zero.{u, v} R)
  let : HasZeroObject (finiteModuleCategoryValue.{u, v} R) :=
    ⟨⟨Z, IsZero.of_full_of_faithful_of_isZero (inclusionValue R) Z
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of Rᵐᵒᵖ (PUnit : Type v)))⟩⟩
  exact of_shortExact R (s.map (fromProjectivesValue R)).shortExact

omit [IsNoetherianRing Rᵐᵒᵖ] in
private theorem projectiveClass_surjective :
    Function.Surjective (ProjectiveClass.of : FiniteProjective.{u, max u v} R → _) := by
  intro c
  obtain ⟨P, hP⟩ := ProjectiveClass.of_surjective c
  let : Module.Finite Rᵐᵒᵖ P.obj := P.property.1
  let : Module.Projective Rᵐᵒᵖ P.obj := P.property.2
  let e : ULift.{v} P.obj ≃ₗ[Rᵐᵒᵖ] P.obj := ULift.moduleEquiv
  let Q : FiniteProjective.{u, max u v} R :=
    ⟨ModuleCat.of Rᵐᵒᵖ (ULift.{v} P.obj),
      Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
  exact ⟨Q, ((ProjectiveClass.of_eq_iff Q P).2 ⟨e⟩).trans hP⟩

/-- The defining action of the comparison on all projective object classes. -/
def IsComparison (f : KZero R →+ gZeroValue.{u, max u v} R) : Prop :=
  ∀ P : FiniteProjective.{u, max u v} R,
    f (KZero.of P) = ofValue ((fromProjectivesValue R).obj P)

theorem comparison_ext {f g : KZero R →+ gZeroValue.{u, max u v} R}
    (hf : IsComparison R f) (hg : IsComparison R g) : f = g := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  apply AddMonoidHom.ext
  intro c
  obtain ⟨P, rfl⟩ := projectiveClass_surjective.{u, v} R c
  exact (hf P).trans (hg P).symm

/-- Existence of the homomorphism specified by the projective generators.
This construction uses the group completion and the direct-sum short exact sequences. -/
private theorem exists_comparison : ∃ f, IsComparison.{u, v} R f := by
  let F := fromProjectivesValue.{u, max u v} R
  let rep (c : ProjectiveClass R) := (projectiveClass_surjective.{u, v} R c).choose
  let onClasses (c : ProjectiveClass R) := ofValue (F.obj (rep c))
  have hRep (P : FiniteProjective.{u, max u v} R) :
      onClasses (ProjectiveClass.of P) = ofValue (F.obj P) := by
    have h : ProjectiveClass.of (rep (ProjectiveClass.of P)) = ProjectiveClass.of P :=
      (projectiveClass_surjective.{u, v} R (ProjectiveClass.of P)).choose_spec
    obtain ⟨e⟩ := (ProjectiveClass.of_eq_iff _ _).mp h
    exact of_iso R (ObjectProperty.isoMk (finiteRightModulePropertyValue R) e.toModuleIso)
  have hAdd (c d : ProjectiveClass R) : onClasses (c + d) = onClasses c + onClasses d := by
    obtain ⟨P, rfl⟩ := projectiveClass_surjective.{u, v} R c
    obtain ⟨Q, rfl⟩ := projectiveClass_surjective.{u, v} R d
    rw [← ProjectiveClass.of_directSum, hRep, hRep, hRep]
    exact of_projective_directSum R P Q
  let h : ProjectiveClass R →+ gZeroValue.{u, max u v} R :=
    { toFun := onClasses
      map_zero' := by
        have h0 : onClasses 0 = onClasses 0 + onClasses 0 := by
          simpa only [zero_add] using hAdd 0 0
        exact add_left_cancel (show onClasses 0 + onClasses 0 = onClasses 0 + 0 by
          rw [add_zero, ← h0])
      map_add' := hAdd }
  refine ⟨Algebra.GrothendieckAddGroup.lift h, fun P => ?_⟩
  exact (DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply h)
    (ProjectiveClass.of P)).trans (hRep P)

def ComparisonType :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ], KZero R →+ gZeroValue.{u, max u v} R

/-- The unique homomorphism taking the class of a projective to its finite-module class. -/
def comparisonValue : ComparisonType.{u, v} :=
  fun R _ _ => (exists_comparison.{u, v} R).choose

def ComparisonOf : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ],
    IsComparison.{u, v} R (comparisonValue.{u, v} R)

end
end KTheoryFoundations.Specs.A07

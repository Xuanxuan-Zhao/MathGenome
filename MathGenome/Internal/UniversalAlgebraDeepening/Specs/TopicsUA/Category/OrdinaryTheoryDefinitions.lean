import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryAritySkeleton
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.ShrinkYoneda

open CategoryTheory CategoryTheory.Limits

universe w t v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace Specs.TopicsUA

/-- The arity bound is on all arrows, including identities. -/
def PreservesArityColimits {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (κ : Cardinal.{w}) (F : C ⥤ D) : Prop :=
  ∀ (J : Type w) [SmallCategory J], HasCardinalLT (Arrow J) κ → PreservesColimitsOfShape J F

/-- Preservation of limits of shapes with fewer than `κ` arrows. -/
def PreservesArityLimits {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (κ : Cardinal.{w}) (F : C ⥤ D) : Prop :=
  ∀ (J : Type w) [SmallCategory J], HasCardinalLT (Arrow J) κ → PreservesLimitsOfShape J F

/-- A theory with a small object type and an arbitrary hom universe. -/
structure OrdinaryTheory (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) where
  target : Cat.{t, w}
  j : A ⥤ target
  bijective : Function.Bijective j.obj
  preserves : PreservesArityColimits κ j

namespace OrdinaryTheory

variable {A : Type w} [SmallCategory A] {κ : Cardinal.{w}}

@[ext]
structure Hom (T U : OrdinaryTheory.{w, t} A κ) where
  functor : T.target ⥤ U.target
  comm : T.j ⋙ functor = U.j

instance : Category (OrdinaryTheory.{w, t} A κ) where
  Hom := Hom
  id T := ⟨𝟭 _, Functor.comp_id T.j⟩
  comp f g := ⟨f.functor ⋙ g.functor, (Functor.assoc ..).symm.trans
    ((congrArg (· ⋙ g.functor) f.comm).trans g.comm)⟩
  id_comp f := Hom.ext (Functor.id_comp f.functor)
  comp_id f := Hom.ext (Functor.comp_id f.functor)
  assoc f g h := Hom.ext (Functor.assoc f.functor g.functor h.functor)

theorem hom_ext {T U : OrdinaryTheory.{w, t} A κ} {f g : T ⟶ U}
    (h : f.functor = g.functor) : f = g :=
  Hom.ext h

/-- A strict target has literally the label type `A` with the identity object map. -/
def isLabelled : ObjectProperty (OrdinaryTheory.{w, t} A κ) :=
  fun T => T.target.α = A ∧ HEq T.j.obj (id : A → A)

def Labelled (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) :=
  (isLabelled (A := A) (κ := κ)).FullSubcategory

instance : Category (Labelled.{w, t} A κ) :=
  inferInstanceAs (Category ((isLabelled (A := A) (κ := κ)).FullSubcategory))

def forgetLabels : Labelled.{w, t} A κ ⥤ OrdinaryTheory.{w, t} A κ :=
  isLabelled.ι

/-- The restriction of presheaves along the opposite of a functor. -/
def restriction {C : Type u₂} [Category.{v₂} C] {B : Type u₁} [Category.{v₁} B]
    (j : C ⥤ B) : (Bᵒᵖ ⥤ Type w) ⥤ (Cᵒᵖ ⥤ Type w) :=
  (Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ (Type w)).obj j.op

/-- The CA06 model predicate on a `B`-presheaf. -/
def isModel {B : Type u₁} [Category.{v₁} B] (κ : Cardinal.{w}) (j : A ⥤ B) :
    ObjectProperty (Bᵒᵖ ⥤ Type w) :=
  fun M => PreservesArityLimits κ (j.op ⋙ M)

abbrev ModelCategory {B : Type u₁} [Category.{v₁} B] (κ : Cardinal.{w}) (j : A ⥤ B) :=
  (isModel κ j).FullSubcategory

def Models (T : OrdinaryTheory.{w, t} A κ) := ModelCategory κ T.j

instance (T : OrdinaryTheory.{w, t} A κ) : Category (Models T) :=
  inferInstanceAs (Category ((isModel κ T.j).FullSubcategory))

def isoComma {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u} [Category.{v} E] (L : C ⥤ D) (N : E ⥤ D) : ObjectProperty (Comma L N) :=
  fun M => IsIso M.hom

/-- Concrete models are the triples `(M, X, α)` in the comma category with `α` invertible. -/
def isConcreteModel {B : Type u₁} [Category.{v₁} B] {E : Type u} [Category.{v} E]
    (j : A ⥤ B) (N : E ⥤ Aᵒᵖ ⥤ Type w) : ObjectProperty (Comma (restriction j) N) :=
  isoComma (restriction j) N

abbrev ConcreteModelCategory {B : Type u₁} [Category.{v₁} B] {E : Type u} [Category.{v} E]
    (j : A ⥤ B) (N : E ⥤ Aᵒᵖ ⥤ Type w) := (isConcreteModel j N).FullSubcategory

def ConcreteModels {E : Type u} [Category.{v} E]
    (T : OrdinaryTheory.{w, t} A κ) (N : E ⥤ Aᵒᵖ ⥤ Type w) := ConcreteModelCategory T.j N

instance {E : Type u} [Category.{v} E] (T : OrdinaryTheory.{w, t} A κ)
    (N : E ⥤ Aᵒᵖ ⥤ Type w) : Category (ConcreteModels T N) :=
  inferInstanceAs (Category ((isConcreteModel T.j N).FullSubcategory))

def carrier {E : Type u} [Category.{v} E] (T : OrdinaryTheory.{w, t} A κ)
    (N : E ⥤ Aᵒᵖ ⥤ Type w) : ConcreteModels T N ⥤ E :=
  (isConcreteModel T.j N).ι ⋙ Comma.snd _ N

/-- Reindex the target of `j` by its object map, keeping its maps on arrows. -/
def relabel {B : Type u₁} [Category.{v₁} B] (j : A ⥤ B) :
    A ⥤ InducedCategory B j.obj where
  obj := id
  map f := InducedCategory.homMk (j.map f)
  map_id X := InducedCategory.hom_ext (j.map_id X)
  map_comp f g := InducedCategory.hom_ext (j.map_comp f g)

@[simp]
theorem relabel_comp {B : Type u₁} [Category.{v₁} B] (j : A ⥤ B) :
    relabel j ⋙ inducedFunctor j.obj = j := rfl

section Restriction

variable {B : Type u₁} [Category.{v₁} B] {D : Type u₂} [Category.{v₂} D]
  {G : Type u₃} [Category.{v₃} G]
  {j : A ⥤ B} {k : A ⥤ D} {l : A ⥤ G}

theorem restriction_triangle (F : B ⥤ D) (h : j ⋙ F = k) :
    (restriction F ⋙ restriction j : (Dᵒᵖ ⥤ Type w) ⥤ (Aᵒᵖ ⥤ Type w)) =
      restriction k := by
  subst k
  rfl

/-- Restriction of models along a commuting triangle. -/
def pullModels (F : B ⥤ D) (h : j ⋙ F = k) :
    ModelCategory κ k ⥤ ModelCategory κ j :=
  (isModel κ j).lift ((isModel κ k).ι ⋙ restriction F) (fun M => by
    change PreservesArityLimits κ ((restriction F ⋙ restriction j).obj M.obj)
    rw [restriction_triangle F h]
    exact M.property)

theorem pullModels_id : pullModels (κ := κ) (𝟭 B) (Functor.comp_id j) = 𝟭 _ := rfl

theorem pullModels_comp (F : B ⥤ D) (H : D ⥤ G)
    (h : j ⋙ F = k) (h' : k ⋙ H = l) :
    pullModels (κ := κ) (F ⋙ H) ((Functor.assoc ..).symm.trans
      ((congrArg (· ⋙ H) h).trans h')) =
        pullModels (κ := κ) H h' ⋙ pullModels (κ := κ) F h := rfl

/-- Contravariant model categories, with maps given by precomposition. -/
def modelsFunctor : (OrdinaryTheory.{w, t} A κ)ᵒᵖ ⥤ Cat where
  obj T := Cat.of (Models T.unop)
  map f := (pullModels f.unop.functor f.unop.comm).toCatHom
  map_id _ := Cat.ext pullModels_id
  map_comp f g := Cat.ext (pullModels_comp g.unop.functor f.unop.functor g.unop.comm f.unop.comm)

end Restriction

section IsoComma

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {G : Type u₃} [Category.{v₃} G] {R : Type u₄} [Category.{v₄} R]
  {E : Type u} [Category.{v} E] {N : E ⥤ R}
  {L : C ⥤ R} {L' : D ⥤ R} {L'' : G ⥤ R}

/-- Pullback in the invertible part of the comma category along a strict triangle. -/
private def pullIsoComma (H : D ⥤ C) (h : H ⋙ L = L') :
    (isoComma L' N).FullSubcategory ⥤ (isoComma L N).FullSubcategory := by
  subst L'
  exact (isoComma L N).lift {
    obj M := ⟨H.obj M.obj.left, M.obj.right, M.obj.hom⟩
    map f := ⟨H.map f.hom.left, f.hom.right, f.hom.w⟩
    map_id _ := CommaMorphism.ext (H.map_id _) rfl
    map_comp f g := CommaMorphism.ext (H.map_comp f.hom.left g.hom.left) rfl
  } (fun M => M.property)

private theorem pullIsoComma_id :
    pullIsoComma (N := N) (𝟭 C) (Functor.id_comp L) = 𝟭 _ := rfl

private theorem pullIsoComma_comp (H : D ⥤ C) (K : G ⥤ D)
    (h : H ⋙ L = L') (h' : K ⋙ L' = L'') :
    pullIsoComma (N := N) (K ⋙ H) ((Functor.assoc ..).trans
      ((congrArg (K ⋙ ·) h).trans h')) =
        pullIsoComma (N := N) K h' ⋙ pullIsoComma (N := N) H h := by
  subst L''
  subst L'
  rfl

theorem pullIsoComma_carrier (H : D ⥤ C) (h : H ⋙ L = L') :
    pullIsoComma (N := N) H h ⋙ (isoComma L N).ι ⋙ Comma.snd L N =
      (isoComma L' N).ι ⋙ Comma.snd L' N := by
  subst L'
  rfl

end IsoComma

section Concrete

variable {B : Type u₁} [Category.{v₁} B] {D : Type u₂} [Category.{v₂} D]
  {G : Type u₃} [Category.{v₃} G] {E : Type u} [Category.{v} E]
  {N : E ⥤ Aᵒᵖ ⥤ Type w} {j : A ⥤ B} {k : A ⥤ D} {l : A ⥤ G}

/-- Restriction of a concrete model retains its carrier and its identification with the nerve. -/
def pullConcreteModels (F : B ⥤ D) (h : j ⋙ F = k) :
    ConcreteModelCategory k N ⥤ ConcreteModelCategory j N :=
  pullIsoComma (restriction F) (restriction_triangle F h)

theorem pullConcreteModels_id :
    pullConcreteModels (N := N) (𝟭 B) (Functor.comp_id j) = 𝟭 _ := pullIsoComma_id

theorem pullConcreteModels_comp (F : B ⥤ D) (H : D ⥤ G)
    (h : j ⋙ F = k) (h' : k ⋙ H = l) :
    pullConcreteModels (N := N) (F ⋙ H) ((Functor.assoc ..).symm.trans
      ((congrArg (· ⋙ H) h).trans h')) =
        pullConcreteModels (N := N) H h' ⋙ pullConcreteModels (N := N) F h :=
  pullIsoComma_comp (restriction F) (restriction H) (restriction_triangle F h)
    (restriction_triangle H h')

/-- The contravariant functor taking a theory to its concrete models. -/
def concreteModelsFunctor (N : E ⥤ Aᵒᵖ ⥤ Type w) :
    (OrdinaryTheory.{w, t} A κ)ᵒᵖ ⥤ Cat where
  obj T := Cat.of (ConcreteModels T.unop N)
  map f := (pullConcreteModels f.unop.functor f.unop.comm).toCatHom
  map_id _ := Cat.ext pullConcreteModels_id
  map_comp f g := Cat.ext
    (pullConcreteModels_comp g.unop.functor f.unop.functor g.unop.comm f.unop.comm)

theorem pullConcreteModels_carrier {T U : OrdinaryTheory.{w, t} A κ} (f : T ⟶ U) :
    pullConcreteModels (N := N) f.functor f.comm ⋙ carrier T N = carrier U N :=
  pullIsoComma_carrier _ (restriction_triangle f.functor f.comm)


/-- Lift both ends of a functor to a common object and hom universe. -/
private def liftFunctor.{q} {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : AsSmall.{q} C ⥤ AsSmall.{q} D :=
  AsSmall.down ⋙ F ⋙ AsSmall.up

/-- Concrete semantics as a functor to the slice of categories over the ambient category.
The common universe lift has inverse `AsSmall.down` on carriers. -/
def concreteModelsOver (N : E ⥤ Aᵒᵖ ⥤ Type w) :
    (OrdinaryTheory.{w, t} A κ)ᵒᵖ ⥤ Over (Cat.of (AsSmall.{max (w+1) t u v} E)) where
  obj T := Over.mk (liftFunctor.{_, _, _, _, max (w+1) t u v} (carrier T.unop N)).toCatHom
  map {X Y} f := by
    let H := pullConcreteModels (N := N) f.unop.functor f.unop.comm
    let H' := liftFunctor.{_, _, _, _, max (w+1) t u v} H
    refine Over.homMk H'.toCatHom ?_
    apply Cat.ext
    exact congrArg (fun K : ConcreteModels X.unop N ⥤ E =>
      liftFunctor.{_, _, _, _, max (w+1) t u v} K) (pullConcreteModels_carrier (N := N) f.unop)
  map_id X := by
    apply CostructuredArrow.hom_ext
    apply Cat.ext
    exact congrArg (fun K : ConcreteModels X.unop N ⥤ ConcreteModels X.unop N =>
      liftFunctor.{_, _, _, _, max (w+1) t u v} K) pullConcreteModels_id
  map_comp {X _ Z} f g := by
    apply CostructuredArrow.hom_ext
    apply Cat.ext
    exact congrArg (fun K : ConcreteModels X.unop N ⥤ ConcreteModels Z.unop N =>
      liftFunctor.{_, _, _, _, max (w+1) t u v} K) (pullConcreteModels_comp
        g.unop.functor f.unop.functor g.unop.comm f.unop.comm)

end Concrete


section CompareModels

variable {E : Type u} [Category.{v} E] {N : E ⥤ Aᵒᵖ ⥤ Type w}
  {T : OrdinaryTheory.{w, t} A κ}

/-- Forget the chosen carrier, once the nerve takes values in the limit-preserving presheaves. -/
def concreteToModels (hN : ∀ X, PreservesArityLimits κ (N.obj X)) :
    ConcreteModels T N ⥤ Models T :=
  (isModel κ T.j).lift ((isConcreteModel T.j N).ι ⋙ Comma.fst _ N)
    (fun M => by
      have : IsIso M.obj.hom := M.property
      intro J _ hJ
      have : PreservesLimitsOfShape J (N.obj M.obj.right) := hN M.obj.right J hJ
      exact preservesLimitsOfShape_of_natIso (asIso M.obj.hom).symm)

end CompareModels

end OrdinaryTheory

/-- Monads whose underlying endofunctor is `κ`-accessible, with ordinary monad morphisms. -/
def AccessibleMonads (E : Type u) [Category.{v} E]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] :=
  ObjectProperty.FullSubcategory (fun P : Monad E => (P : E ⥤ E).IsCardinalAccessible κ)

instance (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    Category (AccessibleMonads E κ) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

/-- The restricted Yoneda nerve with hom sets in the arity universe. -/
noncomputable def arityNerve (E : Type u) [Category.{v} E]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ] :
    E ⥤ (_root_.TopicsUA.AritySkeleton E κ)ᵒᵖ ⥤ Type w :=
  letI : LocallySmall.{w} E := (inferInstance : HasCardinalFilteredGenerator E κ).toLocallySmall
  shrinkYoneda.{w} ⋙ OrdinaryTheory.restriction (_root_.TopicsUA.AritySkeleton.inclusion E κ)

end Specs.TopicsUA

namespace Specs.TopicsUA.OrdinaryTheoryExpected
-- Expected type templates package the universe-polymorphic signatures of the reference data.
set_option linter.checkUnivs false

open OrdinaryTheory

private abbrev typeOf.{q} {α : Sort q} (_ : α) : Sort q := α

abbrev PreservesArityColimitsValue := @Specs.TopicsUA.PreservesArityColimits
abbrev PreservesArityLimitsValue := @Specs.TopicsUA.PreservesArityLimits
abbrev OrdinaryTheoryValue := @Specs.TopicsUA.OrdinaryTheory
abbrev AccessibleMonadsValue := @Specs.TopicsUA.AccessibleMonads
noncomputable abbrev arityNerveValue := @Specs.TopicsUA.arityNerve
abbrev OrdinaryTheory_HomValue := @Specs.TopicsUA.OrdinaryTheory.Hom
abbrev OrdinaryTheory_LabelledValue := @Specs.TopicsUA.OrdinaryTheory.Labelled
abbrev OrdinaryTheory_forgetLabelsValue := @Specs.TopicsUA.OrdinaryTheory.forgetLabels
abbrev OrdinaryTheory_restrictionValue := @Specs.TopicsUA.OrdinaryTheory.restriction
abbrev OrdinaryTheory_isModelValue := @Specs.TopicsUA.OrdinaryTheory.isModel
abbrev OrdinaryTheory_ModelsValue := @Specs.TopicsUA.OrdinaryTheory.Models
abbrev OrdinaryTheory_ConcreteModelsValue := @Specs.TopicsUA.OrdinaryTheory.ConcreteModels
abbrev OrdinaryTheory_carrierValue := @Specs.TopicsUA.OrdinaryTheory.carrier
abbrev OrdinaryTheory_relabelValue := @Specs.TopicsUA.OrdinaryTheory.relabel
abbrev OrdinaryTheory_pullModelsValue := @Specs.TopicsUA.OrdinaryTheory.pullModels
abbrev OrdinaryTheory_modelsFunctorValue := @Specs.TopicsUA.OrdinaryTheory.modelsFunctor
abbrev OrdinaryTheory_pullConcreteModelsValue := @Specs.TopicsUA.OrdinaryTheory.pullConcreteModels
abbrev OrdinaryTheory_concreteModelsFunctorValue := @Specs.TopicsUA.OrdinaryTheory.concreteModelsFunctor
abbrev OrdinaryTheory_concreteModelsOverValue := @Specs.TopicsUA.OrdinaryTheory.concreteModelsOver

def PreservesArityColimitsType.{q1, q2, q3, q4, q5} := typeOf (@PreservesArityColimitsValue.{q1, q2, q3, q4, q5})
def PreservesArityLimitsType.{q1, q2, q3, q4, q5} := typeOf (@PreservesArityLimitsValue.{q1, q2, q3, q4, q5})
def OrdinaryTheoryType.{q1, q2} := typeOf (@OrdinaryTheoryValue.{q1, q2})
def AccessibleMonadsType.{q1, q2, q3} := typeOf (@AccessibleMonadsValue.{q1, q2, q3})
def arityNerveType.{q1, q2, q3} := typeOf (@arityNerveValue.{q1, q2, q3})
def OrdinaryTheory_HomType.{q1, q2} := typeOf (@OrdinaryTheory_HomValue.{q1, q2})
def OrdinaryTheory_LabelledType.{q1, q2} := typeOf (@OrdinaryTheory_LabelledValue.{q1, q2})
def OrdinaryTheory_forgetLabelsType.{q1, q2} := typeOf (@OrdinaryTheory_forgetLabelsValue.{q1, q2})
def OrdinaryTheory_restrictionType.{q1, q2, q3, q4, q5} := typeOf (@OrdinaryTheory_restrictionValue.{q1, q2, q3, q4, q5})
def OrdinaryTheory_isModelType.{q1, q2, q3} := typeOf (@OrdinaryTheory_isModelValue.{q1, q2, q3})
def OrdinaryTheory_ModelsType.{q1, q2} := typeOf (@OrdinaryTheory_ModelsValue.{q1, q2})
def OrdinaryTheory_ConcreteModelsType.{q1, q2, q3, q4} := typeOf (@OrdinaryTheory_ConcreteModelsValue.{q1, q2, q3, q4})
def OrdinaryTheory_carrierType.{q1, q2, q3, q4} := typeOf (@OrdinaryTheory_carrierValue.{q1, q2, q3, q4})
def OrdinaryTheory_relabelType.{q1, q2, q3} := typeOf (@OrdinaryTheory_relabelValue.{q1, q2, q3})
def OrdinaryTheory_pullModelsType.{q1, q2, q3, q4, q5} := typeOf (@OrdinaryTheory_pullModelsValue.{q1, q2, q3, q4, q5})
def OrdinaryTheory_modelsFunctorType.{q1, q2} := typeOf (@OrdinaryTheory_modelsFunctorValue.{q1, q2})
def OrdinaryTheory_pullConcreteModelsType.{q1, q2, q3, q4, q5, q6, q7} := typeOf (@OrdinaryTheory_pullConcreteModelsValue.{q1, q2, q3, q4, q5, q6, q7})
def OrdinaryTheory_concreteModelsFunctorType.{q1, q2, q3, q4} := typeOf (@OrdinaryTheory_concreteModelsFunctorValue.{q1, q2, q3, q4})
def OrdinaryTheory_concreteModelsOverType.{q1, q2, q3, q4} := typeOf (@OrdinaryTheory_concreteModelsOverValue.{q1, q2, q3, q4})

def PreservesArityColimits_of_hasCardinalLT : Prop :=
  ∀ {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {κ : Cardinal.{w}} {F : C ⥤ D}, PreservesArityColimits κ F →
    ∀ (J : Type u₃) [Category.{v₃} J], HasCardinalLT (Arrow J) κ →
      PreservesColimitsOfShape J F

def PreservesArityLimits_of_hasCardinalLT : Prop :=
  ∀ {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {κ : Cardinal.{w}} {F : C ⥤ D}, PreservesArityLimits κ F →
    ∀ (J : Type u₃) [Category.{v₃} J], HasCardinalLT (Arrow J) κ →
      PreservesLimitsOfShape J F

def OrdinaryTheory_relabel_preserves : Prop :=
  ∀ {A : Type w} [SmallCategory A] {κ : Cardinal.{w}} {B : Type u₁}
    [Category.{v₁} B] (j : A ⥤ B), Function.Bijective j.obj →
      PreservesArityColimits κ j → PreservesArityColimits κ (relabel j)

def OrdinaryTheory_forgetLabels_isEquivalence : Prop :=
  ∀ {A : Type w} [SmallCategory A] {κ : Cardinal.{w}},
    (forgetLabels : Labelled.{w, t} A κ ⥤ OrdinaryTheory.{w, t} A κ).IsEquivalence

def OrdinaryTheory_modelRelabelling : Prop :=
  ∀ {A : Type w} [SmallCategory A] {κ : Cardinal.{w}} {D : Type u₂}
    [Category.{v₂} D] (k : A ⥤ D), Function.Bijective k.obj →
      Nonempty (IsoCat (ModelCategory κ k) (ModelCategory κ (relabel k)))

def OrdinaryTheory_concreteModelRelabelling : Prop :=
  ∀ {A : Type w} [SmallCategory A] {D : Type u₂} [Category.{v₂} D]
    {E : Type u} [Category.{v} E] (k : A ⥤ D), Function.Bijective k.obj →
    ∀ (N : E ⥤ Aᵒᵖ ⥤ Type w),
      Nonempty (IsoCat (ConcreteModelCategory k N) (ConcreteModelCategory (relabel k) N))

def OrdinaryTheory_pullConcreteModels_carrier : Prop :=
  ∀ {A : Type w} [SmallCategory A] {κ : Cardinal.{w}} {E : Type u} [Category.{v} E]
    {N : E ⥤ Aᵒᵖ ⥤ Type w} {T U : OrdinaryTheory.{w, t} A κ} (f : T ⟶ U),
      pullConcreteModels (N := N) f.functor f.comm ⋙ carrier T N = carrier U N

def OrdinaryTheory_concreteToModels_isEquivalence : Prop :=
  ∀ {A : Type w} [SmallCategory A] {κ : Cardinal.{w}} {E : Type u} [Category.{v} E]
    {N : E ⥤ Aᵒᵖ ⥤ Type w} {T : OrdinaryTheory.{w, t} A κ} [N.Full] [N.Faithful]
    (hN : ∀ X, PreservesArityLimits κ (N.obj X)),
    (∀ W : Aᵒᵖ ⥤ Type w, PreservesArityLimits κ W → ∃ X : E, Nonempty (W ≅ N.obj X)) →
      (concreteToModels (T := T) hN).IsEquivalence

end Specs.TopicsUA.OrdinaryTheoryExpected

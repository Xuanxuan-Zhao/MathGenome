import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryTheoryDefinitions
import Mathlib.CategoryTheory.SmallRepresentatives

open CategoryTheory CategoryTheory.Limits

universe w t v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace TopicsUA

abbrev PreservesArityColimits := @Specs.TopicsUA.PreservesArityColimits
abbrev PreservesArityLimits := @Specs.TopicsUA.PreservesArityLimits

theorem PreservesArityColimits.of_hasCardinalLT {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {κ : Cardinal.{w}} {F : C ⥤ D}
    (h : PreservesArityColimits κ F) (J : Type u₃) [Category.{v₃} J]
    (hJ : HasCardinalLT (Arrow J) κ) : PreservesColimitsOfShape J F := by
  obtain ⟨S, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence κ J hJ
  have := h _ (S.hasCardinalLT κ)
  exact preservesColimitsOfShape_of_equiv e F

theorem PreservesArityLimits.of_hasCardinalLT {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {κ : Cardinal.{w}} {F : C ⥤ D}
    (h : PreservesArityLimits κ F) (J : Type u₃) [Category.{v₃} J]
    (hJ : HasCardinalLT (Arrow J) κ) : PreservesLimitsOfShape J F := by
  obtain ⟨S, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence κ J hJ
  have := h _ (S.hasCardinalLT κ)
  exact preservesLimitsOfShape_of_equiv e F

abbrev OrdinaryTheory := @Specs.TopicsUA.OrdinaryTheory
abbrev AccessibleMonads := @Specs.TopicsUA.AccessibleMonads
noncomputable abbrev arityNerve := @Specs.TopicsUA.arityNerve

namespace OrdinaryTheory

abbrev Hom := @Specs.TopicsUA.OrdinaryTheory.Hom
abbrev Labelled := @Specs.TopicsUA.OrdinaryTheory.Labelled
abbrev forgetLabels := @Specs.TopicsUA.OrdinaryTheory.forgetLabels
abbrev restriction := @Specs.TopicsUA.OrdinaryTheory.restriction
abbrev isModel := @Specs.TopicsUA.OrdinaryTheory.isModel
abbrev Models := @Specs.TopicsUA.OrdinaryTheory.Models
abbrev ConcreteModels := @Specs.TopicsUA.OrdinaryTheory.ConcreteModels
abbrev carrier := @Specs.TopicsUA.OrdinaryTheory.carrier

open Specs.TopicsUA.OrdinaryTheory
  (isLabelled ModelCategory ConcreteModelCategory pullModels_id pullModels_comp
    pullConcreteModels_id pullConcreteModels_comp)

variable {A : Type w} [SmallCategory A] {κ : Cardinal.{w}}

abbrev relabel := @Specs.TopicsUA.OrdinaryTheory.relabel

@[simp]
theorem relabel_comp {B : Type u₁} [Category.{v₁} B] (j : A ⥤ B) :
    relabel j ⋙ inducedFunctor j.obj = j := Specs.TopicsUA.OrdinaryTheory.relabel_comp j

/-- The comparison is a strict isomorphism on targets, so it gives strict triangles. -/
noncomputable def relabelIso {B : Type u₁} [Category.{v₁} B]
    (j : A ⥤ B) (h : Function.Bijective j.obj) :
    IsoCat (InducedCategory B j.obj) B :=
  letI := isIso_inducedFunctor_of_bijective j.obj h
  (inducedFunctor j.obj).asIsomorphism

theorem relabel_preserves {B : Type u₁} [Category.{v₁} B]
    (j : A ⥤ B) (h : Function.Bijective j.obj)
    (hj : PreservesArityColimits κ j) : PreservesArityColimits κ (relabel j) := by
  intro J _ hJ
  have := isIso_inducedFunctor_of_bijective j.obj h
  have : PreservesColimitsOfShape J (relabel j ⋙ inducedFunctor j.obj) := hj J hJ
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (inducedFunctor j.obj)

/-- Construct a theory using the original labels and the identity object map. -/
def labelled (c : Category.{t} A) (j : @Functor A ‹SmallCategory A› A c)
    (h : j.obj = (id : A → A)) (hj : PreservesArityColimits κ j) : Labelled.{w, t} A κ :=
  ⟨⟨@Cat.of _ c, j, by rw [h]; exact Function.bijective_id, hj⟩,
    rfl, heq_of_eq h⟩

/-- The presentation of a theory on its strict labels. -/
noncomputable def onLabels (T : OrdinaryTheory.{w, t} A κ) : Labelled.{w, t} A κ :=
  let c : Category.{t} (InducedCategory T.target T.j.obj) := inferInstance
  labelled c (relabel T.j) rfl (relabel_preserves T.j T.bijective T.preserves)

set_option backward.isDefEq.respectTransparency false in
/-- The relabelling maps give an isomorphism under the arities. -/
noncomputable def onLabelsIso (T : OrdinaryTheory.{w, t} A κ) :
    (forgetLabels.obj (onLabels T)) ≅ T where
  hom := ⟨(relabelIso T.j T.bijective).functor, relabel_comp T.j⟩
  inv := ⟨(relabelIso T.j T.bijective).inverse, by
    change T.j ⋙ (relabelIso T.j T.bijective).inverse = relabel T.j
    calc
      _ = (relabel T.j ⋙ (relabelIso T.j T.bijective).functor) ⋙
          (relabelIso T.j T.bijective).inverse := by rw [show
            relabel T.j ⋙ (relabelIso T.j T.bijective).functor = T.j from relabel_comp T.j]
      _ = relabel T.j := by
        rw [Functor.assoc, ← (relabelIso T.j T.bijective).unit_eq, Functor.comp_id]⟩
  hom_inv_id := Specs.TopicsUA.OrdinaryTheory.hom_ext (relabelIso T.j T.bijective).unit_eq.symm
  inv_hom_id := Specs.TopicsUA.OrdinaryTheory.hom_ext (relabelIso T.j T.bijective).counit_eq

instance forgetLabels_isEquivalence : (forgetLabels : Labelled.{w, t} A κ ⥤ OrdinaryTheory.{w, t} A κ).IsEquivalence where
  faithful := isLabelled.faithful_ι
  full := isLabelled.full_ι
  essSurj.mem_essImage T := ⟨onLabels T, ⟨onLabelsIso T⟩⟩

/-- The full category on the original labels presents the category of theories. -/
noncomputable def labelledEquivalence :
    Labelled.{w, t} A κ ≌ OrdinaryTheory.{w, t} A κ :=
  forgetLabels.asEquivalence

abbrev pullModels := @Specs.TopicsUA.OrdinaryTheory.pullModels
abbrev modelsFunctor := @Specs.TopicsUA.OrdinaryTheory.modelsFunctor
abbrev pullConcreteModels := @Specs.TopicsUA.OrdinaryTheory.pullConcreteModels
abbrev concreteModelsFunctor := @Specs.TopicsUA.OrdinaryTheory.concreteModelsFunctor
abbrev concreteModelsOver := @Specs.TopicsUA.OrdinaryTheory.concreteModelsOver

theorem pullConcreteModels_carrier {E : Type u} [Category.{v} E]
    {N : E ⥤ Aᵒᵖ ⥤ Type w} {T U : OrdinaryTheory.{w, t} A κ} (f : T ⟶ U) :
    pullConcreteModels (N := N) f.functor f.comm ⋙ carrier T N = carrier U N :=
  Specs.TopicsUA.OrdinaryTheory.pullConcreteModels_carrier f


section ModelRelabelling

variable {B : Type u₁} [Category.{v₁} B] {D : Type u₂} [Category.{v₂} D]
  {E : Type u} [Category.{v} E] {N : E ⥤ Aᵒᵖ ⥤ Type w}
  {j : A ⥤ B} {k : A ⥤ D}

private theorem inverse_triangle (e : IsoCat B D) (h : j ⋙ e.functor = k) :
    k ⋙ e.inverse = j := by
  rw [← h, Functor.assoc, ← e.unit_eq, Functor.comp_id]

private theorem pullModels_congr {F G : B ⥤ D} (e : F = G) (h : j ⋙ F = k) (h' : j ⋙ G = k) :
    pullModels (κ := κ) F h = pullModels (κ := κ) G h' := by
  subst G
  rfl

private theorem pullConcreteModels_congr {F G : B ⥤ D} (e : F = G)
    (h : j ⋙ F = k) (h' : j ⋙ G = k) :
    pullConcreteModels (N := N) F h = pullConcreteModels (N := N) G h' := by
  subst G
  rfl

/-- A strict isomorphism of targets under the arities gives a strict isomorphism of model categories. -/
def modelIso (e : IsoCat B D) (h : j ⋙ e.functor = k) :
    IsoCat (ModelCategory κ k) (ModelCategory κ j) where
  functor := pullModels e.functor h
  inverse := pullModels e.inverse (inverse_triangle e h)
  unit_eq := by
    symm
    rw [← pullModels_comp]
    exact (pullModels_congr e.counit_eq _ _).trans pullModels_id
  counit_eq := by
    rw [← pullModels_comp]
    exact (pullModels_congr e.unit_eq.symm _ _).trans pullModels_id

/-- The same change of labels acts on concrete models by precomposition. -/
def concreteModelIso (e : IsoCat B D) (h : j ⋙ e.functor = k) :
    IsoCat (ConcreteModelCategory k N) (ConcreteModelCategory j N) where
  functor := pullConcreteModels e.functor h
  inverse := pullConcreteModels e.inverse (inverse_triangle e h)
  unit_eq := by
    symm
    rw [← pullConcreteModels_comp]
    exact (pullConcreteModels_congr e.counit_eq _ _).trans pullConcreteModels_id
  counit_eq := by
    rw [← pullConcreteModels_comp]
    exact (pullConcreteModels_congr e.unit_eq.symm _ _).trans pullConcreteModels_id

theorem modelRelabelling (k : A ⥤ D) (h : Function.Bijective k.obj) :
    Nonempty (IsoCat (ModelCategory κ k) (ModelCategory κ (relabel k))) :=
  ⟨modelIso (relabelIso k h) (relabel_comp k)⟩

theorem concreteModelRelabelling (k : A ⥤ D) (h : Function.Bijective k.obj)
    (N : E ⥤ Aᵒᵖ ⥤ Type w) :
    Nonempty (IsoCat (ConcreteModelCategory k N) (ConcreteModelCategory (relabel k) N)) :=
  ⟨concreteModelIso (relabelIso k h) (relabel_comp k)⟩

end ModelRelabelling

section CompareModels

variable {E : Type u} [Category.{v} E] {N : E ⥤ Aᵒᵖ ⥤ Type w}
  {T : OrdinaryTheory.{w, t} A κ}

abbrev concreteToModels := @Specs.TopicsUA.OrdinaryTheory.concreteToModels

/-- If the nerve is fully faithful and its essential image is the limit-preserving presheaves,
forgetting the choice of carrier and its isomorphism is an equivalence. -/
theorem concreteToModels_isEquivalence [N.Full] [N.Faithful]
    (hN : ∀ X, PreservesArityLimits κ (N.obj X))
    (hImage : ∀ W : Aᵒᵖ ⥤ Type w, PreservesArityLimits κ W →
      ∃ X : E, Nonempty (W ≅ N.obj X)) :
    (concreteToModels (T := T) hN).IsEquivalence where
  faithful.map_injective := by
    intro M P f g h
    have : IsIso M.obj.hom := M.property
    have hleft : f.hom.left = g.hom.left := congrArg (fun x => x.hom) h
    apply InducedCategory.hom_ext
    apply CommaMorphism.ext hleft
    apply N.map_injective
    apply (cancel_epi M.obj.hom).mp
    rw [← f.hom.w, ← g.hom.w, hleft]
  full.map_surjective := by
    intro M P f
    have : IsIso M.obj.hom := M.property
    let g := N.preimage (inv M.obj.hom ≫ (restriction T.j).map f.hom ≫ P.obj.hom)
    refine ⟨⟨⟨f.hom, g, ?_⟩⟩, rfl⟩
    change (restriction T.j).map f.hom ≫ P.obj.hom = M.obj.hom ≫ N.map g
    simp [g]
    rfl
  essSurj.mem_essImage M := by
    obtain ⟨X, ⟨e⟩⟩ := hImage (T.j.op ⋙ M.obj) M.property
    let Q : ConcreteModels T N := ⟨⟨M.obj, X, e.hom⟩, e.isIso_hom⟩
    exact ⟨Q, ⟨Iso.refl _⟩⟩

end CompareModels

/-- Theory families on the small presentable skeleton of the given ambient category. -/
abbrev On (E : Type u) [Category.{v} E]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ] :=
  OrdinaryTheory.{w, w} (AritySkeleton E κ) κ

/-- Concrete semantics on the small presentable skeleton with its restricted Yoneda nerve. -/
noncomputable abbrev arityModelsFunctor (E : Type u) [Category.{v} E]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ] :
    (On E κ)ᵒᵖ ⥤ Cat :=
  concreteModelsFunctor (arityNerve E κ)


end OrdinaryTheory
end TopicsUA

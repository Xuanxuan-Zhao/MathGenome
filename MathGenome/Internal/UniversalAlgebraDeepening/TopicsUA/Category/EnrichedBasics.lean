import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Category MonoidalCategory

universe w v i u₁ u₂ u₃

/-- A symmetric monoidal closed base with limits and colimits for small indexing
categories whose object types are in `Type i`. -/
abbrev WeightedEnrichmentBase (V : Type v) [Category.{w} V] [MonoidalCategory V] :
    Type (max v w) :=
  EnrichedBase.{w, v, i} V

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
  {E : Type u₃} [EnrichedCategory V E]

/-- The type of strict natural transformations between two enriched functors. -/
abbrev EnrichedTransformation (F G : EnrichedFunctor V C D) :
    Type (max u₁ w) :=
  StrictNatTrans F G

/-- Enriched full faithfulness means that every hom-object map is an isomorphism. -/
def EnrichedFullyFaithful (F : EnrichedFunctor V C D) : Prop :=
  ∀ x y : C, IsIso (F.map x y)

namespace StrictNatTrans

variable {F G H : EnrichedFunctor V C D}

/-- The identity on an enriched functor. -/
abbrev id (F : EnrichedFunctor V C D) : StrictNatTrans F F :=
  EnrichedBasicsSpec.id F

/-- Vertical composition, using the enriched composition of components. -/
abbrev comp (a : StrictNatTrans F G) (b : StrictNatTrans G H) : StrictNatTrans F H :=
  EnrichedBasicsSpec.comp a b

/-- Precompose a strict transformation with an enriched functor. -/
abbrev whiskerLeft (K : EnrichedFunctor V E C) (a : StrictNatTrans F G) :
    StrictNatTrans (K.comp V F) (K.comp V G) :=
  EnrichedBasicsSpec.whiskerLeft K a

/-- Postcompose a strict transformation with an enriched functor. -/
abbrev whiskerRight (a : StrictNatTrans F G) (K : EnrichedFunctor V D E) :
    StrictNatTrans (F.comp V K) (G.comp V K) :=
  EnrichedBasicsSpec.whiskerRight a K

@[simp] theorem id_app (F : EnrichedFunctor V C D) (x : C) :
    (id F).app x = eId V (F.obj x) := rfl

@[simp] theorem comp_app (a : StrictNatTrans F G) (b : StrictNatTrans G H) (x : C) :
    (comp a b).app x = (λ_ (𝟙_ V)).inv ≫ (a.app x ⊗ₘ b.app x) ≫ eComp V _ _ _ := rfl

@[simp] theorem whiskerLeft_app (K : EnrichedFunctor V E C) (a : StrictNatTrans F G) (x : E) :
    (whiskerLeft K a).app x = a.app (K.obj x) := rfl

@[simp] theorem whiskerRight_app (a : StrictNatTrans F G) (K : EnrichedFunctor V D E) (x : C) :
    (whiskerRight a K).app x = a.app x ≫ K.map (F.obj x) (G.obj x) := rfl

/-- The action equation written with tensor products of the functor maps and components. -/
theorem naturality_formula : EnrichedBasicsSpec.NaturalityFormula := by
  intro V _ _ C _ D _ F G a
  unfold StrictNaturality
  simp only [leftUnitor_inv_comp_tensorHom_assoc, rightUnitor_inv_comp_tensorHom_assoc]
  exact ⟨fun h x y ↦ (h x y).symm, fun h x y ↦ (h x y).symm⟩

set_option backward.isDefEq.respectTransparency false in
open BraidedCategory in
/-- Strict transformations are precisely the graded transformations of degree the tensor unit. -/
def equivGraded [BraidedCategory V] (F G : EnrichedFunctor V C D) :
    StrictNatTrans F G ≃ GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V)) F G where
  toFun a :=
    { app := a.app
      naturality := by
        intro x y
        have h := (naturality_formula F G a.app).mp a.naturality x y
        change (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ _ = _
        rw [← cancel_epi (λ_ (x ⟶[V] y)).inv]
        simpa only [braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc] using h.symm }
  invFun a :=
    { app := a.app
      naturality := (naturality_formula F G a.app).mpr (by
        intro x y
        have h := congrArg ((λ_ (x ⟶[V] y)).inv ≫ ·) (a.naturality x y)
        change (λ_ (x ⟶[V] y)).inv ≫ (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ _ =
          (λ_ (x ⟶[V] y)).inv ≫ _ at h
        simpa only [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, Category.assoc] using h.symm) }
  left_inv a := StrictNatTrans.ext (by rfl)
  right_inv a := GradedNatTrans.ext (by rfl)

/-- Forget to an ordinary transformation on categories with unit-shaped arrows. -/
def forget (a : StrictNatTrans F G) : F.forget ⟶ G.forget where
  app x := ForgetEnrichment.homOf V (a.app (ForgetEnrichment.to V x))
  naturality x y f := by
    let x' := ForgetEnrichment.to V x
    let y' := ForgetEnrichment.to V y
    let f' := ForgetEnrichment.homTo V f
    change ForgetEnrichment.homOf V (f' ≫ F.map x' y') ≫
        ForgetEnrichment.homOf V (a.app y') =
      ForgetEnrichment.homOf V (a.app x') ≫ ForgetEnrichment.homOf V (f' ≫ G.map x' y')
    rw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_comp]
    congr 1
    have h := (naturality_formula F G a.app).mp a.naturality x' y'
    calc
      _ = f' ≫ (ρ_ (x' ⟶[V] y')).inv ≫ (F.map x' y' ⊗ₘ a.app y') ≫ eComp V _ _ _ := by
        rw [rightUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom_assoc,
          ← unitors_inv_equal]
      _ = f' ≫ (λ_ (x' ⟶[V] y')).inv ≫ (a.app x' ⊗ₘ G.map x' y') ≫ eComp V _ _ _ :=
        congrArg (f' ≫ ·) h.symm
      _ = _ := by
        rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom_assoc]

end StrictNatTrans

/-- The type of strict natural isomorphisms between enriched functors. -/
abbrev EnrichedNaturalIso (F G : EnrichedFunctor V C D) : Type (max u₁ w) :=
  StrictNatIso F G

/-- Two enriched categories are equivalent via enriched quasi-inverse functors
with strict natural isomorphisms. -/
abbrev EnrichedCategoryEquivalence (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D] :
    Type (max w u₁ u₂) :=
  EnrichedEquivalence V C D

namespace StrictNatIso

variable {F G : EnrichedFunctor V C D}

/-- A strict natural isomorphism is an isomorphism in the strict functor category. -/
def toIso (e : StrictNatIso F G) : StrictEnrichedFunctor.of F ≅ StrictEnrichedFunctor.of G where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- Forget a strict natural isomorphism to the underlying natural isomorphism. -/
def forget (e : StrictNatIso F G) : F.forget ≅ G.forget where
  hom := e.hom.forget
  inv := e.inv.forget
  hom_inv_id := by
    ext x
    have h := congrArg (fun a : StrictNatTrans F F ↦
      ForgetEnrichment.homOf V (a.app (ForgetEnrichment.to V x))) e.hom_inv_id
    simpa only [NatTrans.comp_app, NatTrans.id_app, StrictNatTrans.forget, EnrichedFunctor.forget_obj,
      EnrichedBasicsSpec.comp, EnrichedBasicsSpec.id, ForgetEnrichment.homOf_comp,
      ForgetEnrichment.homOf_eId] using! h
  inv_hom_id := by
    ext x
    have h := congrArg (fun a : StrictNatTrans G G ↦
      ForgetEnrichment.homOf V (a.app (ForgetEnrichment.to V x))) e.inv_hom_id
    simpa only [NatTrans.comp_app, NatTrans.id_app, StrictNatTrans.forget, EnrichedFunctor.forget_obj,
      EnrichedBasicsSpec.comp, EnrichedBasicsSpec.id, ForgetEnrichment.homOf_comp,
      ForgetEnrichment.homOf_eId] using! h

end StrictNatIso

/-- An enriched equivalence induces an equivalence on underlying categories. -/
def EnrichedEquivalence.forget (e : EnrichedEquivalence V C D) :
    ForgetEnrichment V C ≌ ForgetEnrichment V D :=
  CategoryTheory.Equivalence.mk e.functor.forget e.inverse.forget
    ((EnrichedFunctor.forgetId V C).symm ≪≫ e.unitIso.forget ≪≫
      e.functor.forgetComp e.inverse)
    ((e.inverse.forgetComp e.functor).symm ≪≫ e.counitIso.forget ≪≫
      EnrichedFunctor.forgetId V D)

section Opposite

open Opposite BraidedCategory

variable [BraidedCategory V]

/-- The opposite enriched functor, with the two arguments of the hom-object action reversed. -/
def enrichedFunctorOp (F : EnrichedFunctor V C D) : EnrichedFunctor V Cᵒᵖ Dᵒᵖ where
  obj x := op (F.obj x.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    rw [tensorHom_eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp]
    rfl

end Opposite

section TypeEnrichment

attribute [local instance] categoryOfEnrichedCategoryType

/-- Strict naturality for Type-enriched functors is ordinary naturality. -/
theorem strictNaturality_type : EnrichedBasicsSpec.TypeNaturality.{v, u₁, u₂} := by
  intro C _ D _ F G a
  rw [StrictNatTrans.naturality_formula]
  constructor
  · intro h x y f
    exact congr($(h x y) f).symm
  · intro h x y
    ext f
    exact (h x y f).symm

/-- Strict transformations between Type-enriched functors are ordinary transformations. -/
def strictNatTransTypeEquiv {C : Type u₁} [EnrichedCategory (Type v) C]
    {D : Type u₂} [EnrichedCategory (Type v) D]
    (F G : EnrichedFunctor (Type v) C D) :
    StrictNatTrans F G ≃ (enrichedFunctorTypeEquivFunctor F ⟶ enrichedFunctorTypeEquivFunctor G) where
  toFun a :=
    { app := fun x ↦ a.app x PUnit.unit
      naturality := by
        apply (strictNaturality_type F G _).mp
        convert a.naturality using 2 }
  invFun a :=
    { app := fun x ↦ ↾fun _ ↦ a.app x
      naturality := (strictNaturality_type F G _).mpr (fun _ _ f ↦ a.naturality f) }
  left_inv a := by
    apply StrictNatTrans.ext
    funext x
    ext ⟨⟩
    rfl
  right_inv a := by ext; rfl

end TypeEnrichment
end TopicsUA

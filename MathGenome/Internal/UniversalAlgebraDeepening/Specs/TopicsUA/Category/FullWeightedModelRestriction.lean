import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.AbsoluteWeightedArityPresentations
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedChangeOfIndex
import Mathlib.CategoryTheory.Equivalence

/-! Small-label restriction of models of a theory on all presentable arities. -/

noncomputable section

namespace TopicsUA.FullWeightedModelRestrictionSpec

open CategoryTheory CategoryTheory.Category MonoidalCategory
open scoped MonoidalClosed
open EnrichedTheorySpec EnrichedNaturalHomSpec EnrichedChangeOfIndexSpec
open WeightedLimitsSpec WeightClassSpec WeightedArityNerveSpec
open AbsoluteWeightedArityPresentationsSpec

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]

/-- The category of all presentable arities, with the homs inherited from the base. -/
abbrev AllArities {K : Type u} [EnrichedCategory V K] (Φ : Class.{w,v,i} V) :=
  {x : K // Presentable Φ x}

/-- The fixed small arities as a diagram in the full category of presentables. -/
abbrev smallInclusion {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
    {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A₀ K} (hI : ArityHypotheses Φ I) :
    EnrichedFunctor V A₀ (AllArities (K := K) Φ) :=
  restrictTo I hI.presentable

/-- A full restriction of a labelled theory. The labels of the small theory are
those of the fixed small arities, even when the ambient inclusion is given by
a fully faithful functor on labels. -/
structure SmallTheory {A₀ : Type i} [EnrichedCategory V A₀]
    {A : Type u} [EnrichedCategory V A] {Φ : Class.{w,v,i} V}
    (κ : EnrichedFunctor V A₀ A) (E : Lawvere (A := A) Φ) where
  theory : Lawvere (A := A₀) Φ
  incl : EnrichedFunctor V theory.L E.L
  full : EnrichedBasicsSpec.fullyFaithful incl
  square : (opposite κ).comp V E.lawvereArity = theory.lawvereArity.comp V incl

section Presheaves

variable {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]

/-- A comparison on an ordinary equivalence and its enrichment with the same
objects and underlying arrows. Full faithfulness on hom-objects gives the
enriched restriction equivalence. -/
structure RestrictionEquivalence {X Y : Type*} [Category X] [Category Y]
    [EnrichedOrdinaryCategory V X] [EnrichedOrdinaryCategory V Y] (R : X ⥤ Y) where
  ordinary : R.IsEquivalence
  action : HomAction (V := V) R
  fullyFaithful : ∀ x y, IsIso (action.map x y)

variable (J : EnrichedFunctor V D C)

/-- The coend extension is taken along the opposite of the indicated inclusion.
Objects of `C` and `D` here are labels in the contravariant presentation. -/
structure PresheafRecovery where
  equivalence : StrictEnrichedFunctor V C V ≌ StrictEnrichedFunctor V D V
  restriction : equivalence.functor = precompose J
  formula : ∀ H : StrictEnrichedFunctor V D V,
    PointwiseFormula (opposite J) (asOppositePresheaf H.toEnrichedFunctor)
      (asOppositePresheaf (equivalence.inverse.obj H).toEnrichedFunctor)
  unit_insert : ∀ (M : StrictEnrichedFunctor V C V) (d : D),
    (ρ_ _).inv ≫ MonoidalClosed.uncurry ((equivalence.unitIso.hom.app M).app (J.obj d)) =
      eqToHom (congrArg (fun R : StrictEnrichedFunctor V C V ⥤ StrictEnrichedFunctor V D V =>
        (R.obj M).toEnrichedFunctor.obj d) restriction).symm ≫
      insertUnit (formula (equivalence.functor.obj M)) (Opposite.op d)
  /-- The map back to a full presheaf is induced by its action on the hom-objects. -/
  recovery_action : ∀ (M : StrictEnrichedFunctor V C V) (c : C) (d : D),
    let H := equivalence.functor.obj M
    let p := formula H
    p.inclusion (Opposite.op c) (Opposite.op d) ≫ (ρ_ _).inv ≫
        MonoidalClosed.uncurry ((equivalence.unitIso.inv.app M).app c) =
      (eqToHom (congrArg (fun R : StrictEnrichedFunctor V C V ⥤ StrictEnrichedFunctor V D V =>
        (R.obj M).toEnrichedFunctor.obj d) restriction) ▷ (J.obj d ⟶[V] c)) ≫
          MonoidalClosed.uncurry (M.toEnrichedFunctor.map (J.obj d) c)

/-- The small hom-object represents the parameterized families on the entire
domain. The formula using composition with projections is natural in the parameter. -/
structure PresheafHomRepresentation
    (e : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V C V)) where
  comparison : ∀ F G : StrictEnrichedFunctor V C V,
    e.toEnrichedCategory.Hom F G ≅
      homObj ((J.comp V F.toEnrichedFunctor)) ((J.comp V G.toEnrichedFunctor))
  component : ∀ (F G : StrictEnrichedFunctor V C V) (c : C),
    e.toEnrichedCategory.Hom F G ⟶ (ihom (F.toEnrichedFunctor.obj c)).obj (G.toEnrichedFunctor.obj c)
  restrict_component : ∀ (F G : StrictEnrichedFunctor V C V) (d : D),
    component F G (J.obj d) =
      (comparison F G).hom ≫ proj (J.comp V F.toEnrichedFunctor) (J.comp V G.toEnrichedFunctor) d
  natural : ∀ F G, IsNatural F.toEnrichedFunctor G.toEnrichedFunctor (component F G)
  represents : ∀ (F G : StrictEnrichedFunctor V C V) (Z : V)
    (a : ∀ c : C, Z ⟶ (ihom (F.toEnrichedFunctor.obj c)).obj (G.toEnrichedFunctor.obj c)),
    IsNatural F.toEnrichedFunctor G.toEnrichedFunctor a ↔
      ∃! f : Z ⟶ e.toEnrichedCategory.Hom F G, ∀ c, f ≫ component F G c = a c
  strict_component : ∀ (F G : StrictEnrichedFunctor V C V) (f : F ⟶ G) (c : C),
    e.homEquiv f ≫ component F G c = f.app c
  identity_component : ∀ (F : StrictEnrichedFunctor V C V) (c : C),
    e.toEnrichedCategory.id F ≫ component F F c = eId V (F.toEnrichedFunctor.obj c)
  composition_component : ∀ (F G H : StrictEnrichedFunctor V C V) (c : C),
    e.toEnrichedCategory.comp F G H ≫ component F H c =
      (component F G c ⊗ₘ component G H c) ≫
        eComp V (F.toEnrichedFunctor.obj c) (G.toEnrichedFunctor.obj c) (H.toEnrichedFunctor.obj c)

/-- Restriction is an ordinary and enriched equivalence on the strict functor
categories, with a canonical small-coend inverse. -/
structure PresheafRestriction where
  recovery : PresheafRecovery J
  fullEnrichment : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V C V)
  smallEnrichment : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V D V)
  families : PresheafHomRepresentation J fullEnrichment
  smallHom : ∀ F G : StrictEnrichedFunctor V D V,
    smallEnrichment.toEnrichedCategory.Hom F G = homObj F.toEnrichedFunctor G.toEnrichedFunctor
  small_component : ∀ (F G : StrictEnrichedFunctor V D V) (f : F ⟶ G) (d : D),
    smallEnrichment.homEquiv f ≫ eqToHom (smallHom F G) ≫
      proj F.toEnrichedFunctor G.toEnrichedFunctor d = f.app d
  enriched : letI := fullEnrichment; letI := smallEnrichment
             RestrictionEquivalence (V := V) (precompose (U := V) J)
  enriched_component : ∀ (F G : StrictEnrichedFunctor V C V) (d : D),
    enriched.action.map F G ≫ eqToHom (smallHom _ _) ≫
      proj (J.comp V F.toEnrichedFunctor) (J.comp V G.toEnrichedFunctor) d =
      families.component F G (J.obj d)

end Presheaves

section Models

variable {A₀ : Type i} [EnrichedCategory V A₀] {A : Type u} [EnrichedCategory V A]
  {Φ : Class.{w,v,i} V} {κ : EnrichedFunctor V A₀ A} {E : Lawvere (A := A) Φ}

def modelTest (S : SmallTheory κ E) : Prop :=
  ∀ M : StrictEnrichedFunctor V E.L V,
    Continuous Φ (E.lawvereArity.comp V M.toEnrichedFunctor) ↔
      Continuous Φ (S.theory.lawvereArity.comp V (S.incl.comp V M.toEnrichedFunctor))

/-- The restriction of model objects and strict model transformations. -/
def restrictModels (S : SmallTheory κ E) (h : modelTest S) : Model E ⥤ Model S.theory where
  obj M := ⟨(precompose S.incl).obj M.obj, (h M.obj).mp M.property⟩
  map f := ObjectProperty.homMk ((precompose S.incl).map f.hom)
  map_id _ := ObjectProperty.hom_ext _ (StrictNatTrans.ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (StrictNatTrans.ext rfl)

/-- Natural restriction of models along commuting triangles preserves the
small-label restriction square. -/
def RestrictsTriangles (S : SmallTheory κ E) (h : modelTest S)
    {E' : Lawvere (A := A) Φ} (S' : SmallTheory κ E') (h' : modelTest S') (f : E ⟶ E') : Prop :=
  ∃ (f₀ : S.theory ⟶ S'.theory)
    (F : Model E' ⥤ Model E) (F₀ : Model S'.theory ⥤ Model S.theory),
    S.incl.comp V (triangleFunctor f) = (triangleFunctor f₀).comp V S'.incl ∧
    F ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ precompose (triangleFunctor f) ∧
    F₀ ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ ⋙ precompose (triangleFunctor f₀) ∧
    Nonempty (F ⋙ restrictModels S h ≅ restrictModels S' h' ⋙ F₀)

/-- The existing category of concrete presentations has its carrier projection. -/
abbrev carrier {K : Type u} [EnrichedCategory V K]
    {W : Type*} [EnrichedCategory V W] {F : Lawvere (A := W) Φ}
    {N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Wᵒᵖ V} :
    Concrete F N ⥤ ForgetEnrichment V K :=
  ObjectProperty.ι _ ⋙ Comma.snd _ _

/-- The existing category of concrete presentations has its model projection. -/
abbrev modelProjection {K : Type u} [EnrichedCategory V K]
    {W : Type*} [EnrichedCategory V W] {F : Lawvere (A := W) Φ}
    {N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Wᵒᵖ V} :
    Concrete F N ⥤ Model F :=
  ObjectProperty.ι _ ⋙ Comma.fst _ _

/-- A full or small nerve, with the prescribed object and arrow actions. -/
def IsNerve {K : Type u} [EnrichedCategory V K]
    {W : Type*} [EnrichedCategory V W] (ι : EnrichedFunctor V W K)
    (N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Wᵒᵖ V) : Prop :=
  (∀ x, (N.obj x).toEnrichedFunctor = nerve ι (ForgetEnrichment.to V x)) ∧
  ∀ {x y} (f : x ⟶ y) (d : Wᵒᵖ), HEq ((N.map f).app d)
    (ForgetEnrichment.homTo V f ≫ (homFrom (V := V) (ι.obj d.unop)).map
        (ForgetEnrichment.to V x) (ForgetEnrichment.to V y))

/-- A model family has exactly one compatible carrier family. The carrier
comparison uses the full nerve on the represented homs. -/
def UniqueCarrier {K : Type u} [EnrichedCategory V K]
    {N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Aᵒᵖ V}
    [EnrichedOrdinaryCategory V (StrictEnrichedFunctor V Aᵒᵖ V)]
    [EnrichedOrdinaryCategory V (Model E)]
    (f : HomAction (V := V) (restriction E)) (n : HomAction (V := V) N) : Prop :=
  ∀ (X Y : Concrete E N) (Z : V) (p : Z ⟶ X.obj.left ⟶[V] Y.obj.left),
    ∃! q : Z ⟶ X.obj.right ⟶[V] Y.obj.right,
      p ≫ f.map X.obj.left Y.obj.left ≫
          eHomWhiskerLeft V ((restriction E).obj X.obj.left) Y.obj.hom =
        q ≫ n.map X.obj.right Y.obj.right ≫
          eHomWhiskerRight V X.obj.hom (N.obj Y.obj.right)

/-- Model restriction and its concrete version with the same carrier objects
and maps. Model homs are inherited from the presheaf enrichments. -/
structure ModelRestriction {K : Type u} [EnrichedCategory V K]
    (ι : EnrichedFunctor V A K) (I : EnrichedFunctor V A₀ K)
    (S : SmallTheory κ E) (h : modelTest S)
    (RA : PresheafRestriction (opposite κ)) (RB : PresheafRestriction S.incl) where
  fullModel : EnrichedOrdinaryCategory V (Model E)
  smallModel : EnrichedOrdinaryCategory V (Model S.theory)
  fullForget : @HomAction V _ _ (Model E) (StrictEnrichedFunctor V E.L V)
    _ _ fullModel RB.fullEnrichment (ObjectProperty.ι _)
  smallForget : @HomAction V _ _ (Model S.theory) (StrictEnrichedFunctor V S.theory.L V)
    _ _ smallModel RB.smallEnrichment (ObjectProperty.ι _)
  fullForget_fullyFaithful :
    letI := fullModel
    letI := RB.fullEnrichment
    ∀ M P, IsIso (fullForget.map M P)
  smallForget_fullyFaithful :
    letI := smallModel
    letI := RB.smallEnrichment
    ∀ M P, IsIso (smallForget.map M P)
  models : letI := fullModel; letI := smallModel
    RestrictionEquivalence (V := V) (restrictModels S h)
  models_action :
    letI := fullModel
    letI := smallModel
    letI := RB.fullEnrichment
    letI := RB.smallEnrichment
    ∀ M P,
    HEq (models.action.map M P ≫
        (@HomAction.map _ _ _ _ _ _ _ smallModel RB.smallEnrichment
          (ObjectProperty.ι _ : Model S.theory ⥤ StrictEnrichedFunctor V S.theory.L V) smallForget)
          ((restrictModels S h).obj M) ((restrictModels S h).obj P))
      ((@HomAction.map _ _ _ _ _ _ _ fullModel RB.fullEnrichment
          (ObjectProperty.ι _ : Model E ⥤ StrictEnrichedFunctor V E.L V) fullForget) M P ≫
        RB.enriched.action.map M.obj P.obj)
  nerveFunctor : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Aᵒᵖ V
  smallNerveFunctor : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V A₀ᵒᵖ V
  isNerve : IsNerve ι nerveFunctor
  isSmallNerve : IsNerve I smallNerveFunctor
  nerveSquare : nerveFunctor ⋙ precompose (opposite κ) ≅ smallNerveFunctor
  aritySquare : restriction E ⋙ precompose (opposite κ) ≅ restrictModels S h ⋙ restriction S.theory
  nerveAction : letI := RA.fullEnrichment; HomAction (V := V) nerveFunctor
  nerveFullyFaithful :
    letI := RA.fullEnrichment
    ∀ x y, IsIso (nerveAction.map x y)
  nerve_component :
    letI := RA.fullEnrichment
    ∀ (x y : ForgetEnrichment V K) (d : Aᵒᵖ),
    HEq (nerveAction.map x y ≫ RA.families.component (nerveFunctor.obj x) (nerveFunctor.obj y) d)
      ((homFrom (V := V) (ι.obj d.unop)).map
        (ForgetEnrichment.to V x) (ForgetEnrichment.to V y))
  arityAction :
    letI := fullModel
    letI := RA.fullEnrichment
    HomAction (V := V) (restriction E)
  arity_component :
    letI := fullModel
    letI := RA.fullEnrichment
    letI := RB.fullEnrichment
    ∀ (M P : Model E) (d : Aᵒᵖ),
    arityAction.map M P ≫ RA.families.component ((restriction E).obj M) ((restriction E).obj P) d =
      fullForget.map M P ≫ RB.families.component M.obj P.obj (E.lawvereArity.obj d)
  oneCarrier : letI := fullModel; letI := RA.fullEnrichment; UniqueCarrier arityAction nerveAction
  fullConcrete : EnrichedOrdinaryCategory V (Concrete E nerveFunctor)
  smallConcrete : EnrichedOrdinaryCategory V (Concrete S.theory smallNerveFunctor)
  concrete : Concrete E nerveFunctor ⥤ Concrete S.theory smallNerveFunctor
  concreteEnriched : letI := fullConcrete; letI := smallConcrete
    RestrictionEquivalence (V := V) concrete
  overCarrier : concrete ⋙ carrier = carrier
  overModel : concrete ⋙ modelProjection = modelProjection ⋙ restrictModels S h
  comparison_action : ∀ X : Concrete E nerveFunctor,
    HEq (concrete.obj X).obj.hom
      (aritySquare.inv.app X.obj.left ≫ (precompose (opposite κ)).map X.obj.hom ≫
        nerveSquare.hom.app X.obj.right)
  modelAction :
    letI := fullConcrete
    letI := fullModel
    HomAction (V := V) (modelProjection (F := E) (N := nerveFunctor))
  smallModelAction :
    letI := smallConcrete
    letI := smallModel
    HomAction (V := V) (modelProjection (F := S.theory) (N := smallNerveFunctor))
  modelAction_fullyFaithful :
    letI := fullConcrete
    letI := fullModel
    ∀ X Y, IsIso (modelAction.map X Y)
  smallModelAction_fullyFaithful :
    letI := smallConcrete
    letI := smallModel
    ∀ X Y, IsIso (smallModelAction.map X Y)
  carrierAction :
    letI := fullConcrete
    HomAction (V := V) (carrier (F := E) (N := nerveFunctor))
  smallCarrierAction :
    letI := smallConcrete
    HomAction (V := V) (carrier (F := S.theory) (N := smallNerveFunctor))
  concrete_compatible :
    letI := fullConcrete
    letI := fullModel
    letI := RA.fullEnrichment
    ∀ X Y : Concrete E nerveFunctor,
    modelAction.map X Y ≫ arityAction.map X.obj.left Y.obj.left ≫
        eHomWhiskerLeft V ((restriction E).obj X.obj.left) Y.obj.hom =
      carrierAction.map X Y ≫ nerveAction.map X.obj.right Y.obj.right ≫
        eHomWhiskerRight V X.obj.hom (nerveFunctor.obj Y.obj.right)
  overCarrier_hom : ∀ X Y,
    HEq (concreteEnriched.action.map X Y ≫ smallCarrierAction.map (concrete.obj X) (concrete.obj Y))
      (carrierAction.map X Y)

end Models

/-- For any fixed small generating choice, all-arity models restrict
equivalently to the models on those small labels, compatibly with carriers and
theory triangles. Both presheaf restriction comparisons use small coends. -/
def FullModelRestriction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
    (Φ : Class.{w,v,i} V) (I : EnrichedFunctor V A₀ K),
    LocallySmall Φ → Saturated Φ → AxiomA Φ → B1 Φ K →
    ∀ hI : ArityHypotheses Φ I,
      let κ := smallInclusion hI
      let ι := fullInclusion (K := K) (Presentable Φ)
      ∃ RA : PresheafRestriction (opposite κ),
        (∀ E : Lawvere (A := AllArities Φ) Φ, Nonempty (SmallTheory κ E)) ∧
        (∀ (E : Lawvere (A := AllArities Φ) Φ) (S : SmallTheory κ E),
          ∃ h : modelTest S, ∃ RB : PresheafRestriction S.incl,
            Nonempty (ModelRestriction ι I S h RA RB)) ∧
        (∀ {E E' : Lawvere (A := AllArities Φ) Φ}
          (S : SmallTheory κ E) (S' : SmallTheory κ E') (h : modelTest S) (h' : modelTest S')
          (f : E ⟶ E'), RestrictsTriangles S h S' h' f)

end TopicsUA.FullWeightedModelRestrictionSpec

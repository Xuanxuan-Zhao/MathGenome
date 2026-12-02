import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedBasics
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedNaturalHom

/-! Natural hom-objects and the enrichment of strict enriched functors. -/

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open BraidedCategory
open scoped MonoidalClosed

universe w v i u

/-- The category of enriched functors and strict enriched transformations. -/
abbrev EnrichedFunctorCategory (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (D : Type i) [EnrichedCategory V D] (C : Type u) [EnrichedCategory V C] :=
  StrictEnrichedFunctor V D C

/-- The enriched presheaves on a small enriched category. -/
abbrev EnrichedPresheaf (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (D : Type i) [EnrichedCategory V D] [MonoidalClosed V] :=
  EnrichedNaturalHomSpec.FunctorCategory V Dᵒᵖ V

namespace NaturalHom

open EnrichedNaturalHomSpec

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]

attribute [local instance] baseHasEqualizers

section Equalizer

variable [EnrichedBase.{w, v, i} V]

/-- The natural hom-object of two enriched functors. -/
abbrev obj (F G : EnrichedFunctor V D C) : V :=
  equalizer (naturalityLeft F G) (naturalityRight F G)

/-- The component projection from the natural hom-object. -/
def π (F G : EnrichedFunctor V D C) (x : D) : obj F G ⟶ F.obj x ⟶[V] G.obj x :=
  equalizer.ι _ _ ≫ Pi.π (fun x : D ↦ F.obj x ⟶[V] G.obj x) x

private theorem proj_eq_π (F G : EnrichedFunctor V D C) (x : D) :
    proj F G x = π F G x := rfl

variable {F G : EnrichedFunctor V D C} {Z : V}

private theorem condition_iff (k : Z ⟶ componentProduct F G) :
    k ≫ naturalityLeft F G = k ≫ naturalityRight F G ↔
      IsNatural F G (fun x ↦ k ≫ Pi.π (fun x : D ↦ F.obj x ⟶[V] G.obj x) x) := by
  let factors (p : D × D) := (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2)
  have components :
      k ≫ naturalityLeft F G = k ≫ naturalityRight F G ↔
      ∀ p : D × D, (k ≫ naturalityLeft F G) ≫ Pi.π factors p =
        (k ≫ naturalityRight F G) ≫ Pi.π factors p :=
    ⟨fun h p ↦ congrArg (· ≫ Pi.π factors p) h, fun h ↦ Pi.hom_ext _ _ h⟩
  have atPair (x y : D) :
      (k ≫ naturalityLeft F G) ≫ Pi.π factors (x, y) =
        (k ≫ naturalityRight F G) ≫ Pi.π factors (x, y) ↔
      (β_ Z (x ⟶[V] y)).hom ≫
        (F.map x y ⊗ₘ (k ≫ Pi.π (fun x : D ↦ F.obj x ⟶[V] G.obj x) y)) ≫ eComp V _ _ _ =
      ((k ≫ Pi.π (fun x : D ↦ F.obj x ⟶[V] G.obj x) x) ⊗ₘ G.map x y) ≫ eComp V _ _ _ := by
    dsimp only [factors]
    simp only [Category.assoc, naturalityLeft, naturalityRight, Pi.lift_comp_π,
      ← MonoidalClosed.curry_natural_left]
    rw [MonoidalClosed.curry_injective.eq_iff, whiskerLeft_comp_tensorHom_assoc,
      braiding_naturality_right_assoc, whiskerRight_comp_tensorHom_assoc,
      SymmetricCategory.braiding_swap_eq_inv_braiding]
    exact ⟨fun h ↦ by rw [h, Iso.hom_inv_id_assoc],
      fun h ↦ by rw [← h, Iso.inv_hom_id_assoc]⟩
  rw [components]
  exact ⟨fun h x y ↦ (atPair x y).mp (h (x, y)), fun h p ↦ (atPair p.1 p.2).mpr (h p.1 p.2)⟩

/-- A morphism into the natural hom-object is determined by its components. -/
@[ext]
theorem hom_ext {f g : Z ⟶ obj F G} (h : ∀ x, f ≫ π F G x = g ≫ π F G x) : f = g := by
  apply equalizer.hom_ext
  exact Pi.hom_ext _ _ (by simpa only [π, proj, Category.assoc] using h)

/-- Evaluation of the universal family satisfies enriched naturality. -/
theorem naturality (F G : EnrichedFunctor V D C) : IsNatural F G (π F G) :=
  condition_iff (equalizer.ι (naturalityLeft F G) (naturalityRight F G)) |>.mp (equalizer.condition _ _)

/-- Lift a natural family to the hom-object. -/
def lift (a : ∀ x : D, Z ⟶ F.obj x ⟶[V] G.obj x) (h : IsNatural F G a) : Z ⟶ obj F G :=
  equalizer.lift (Pi.lift a) ((condition_iff (Pi.lift a)).mpr
    (by simpa only [Pi.lift_comp_π] using h))

@[reassoc (attr := simp)]
theorem lift_π (a : ∀ x : D, Z ⟶ F.obj x ⟶[V] G.obj x) (h : IsNatural F G a) (x : D) :
    lift a h ≫ π F G x = a x := by
  rw [π, ← Category.assoc, lift, equalizer.lift_ι, Pi.lift_comp_π]

/-- Evaluating a map into the equalizer produces a natural family. -/
theorem naturality_of_hom (f : Z ⟶ obj F G) : IsNatural F G (fun x ↦ f ≫ π F G x) := by
  simpa only [π, proj, Category.assoc] using
    (condition_iff (f ≫ equalizer.ι (naturalityLeft F G) (naturalityRight F G))).mp
      (by simpa only [Category.assoc] using congrArg (f ≫ ·) (equalizer.condition
        (naturalityLeft F G) (naturalityRight F G)))

/-- The universal property of the natural hom-object for all parameters. -/
theorem parameterRepresentation : ParameterRepresentation := by
  intro V _ _ D _ C _ _ F G Z a
  refine ⟨fun h ↦ ⟨lift a h, lift_π a h, ?_⟩, ?_⟩
  · intro f hf
    exact hom_ext (fun x ↦ (hf x).trans (lift_π a h x).symm)
  · rintro ⟨f, hf, _⟩
    simp only [proj_eq_π] at hf
    simpa only [hf] using naturality_of_hom f

/-- Universality expressed as a bijection with graded enriched transformations. -/
def familyEquiv (F G : EnrichedFunctor V D C) (Z : V) :
    (Z ⟶ obj F G) ≃ Family Z F G where
  toFun f := ⟨fun x ↦ f ≫ π F G x, naturality_of_hom f⟩
  invFun a := lift a.app a.naturality
  left_inv f := hom_ext (fun x ↦ lift_π _ (naturality_of_hom f) x)
  right_inv a := GradedNatTrans.ext (funext (fun x ↦ lift_π a.app a.naturality x))

@[simp]
theorem familyEquiv_app (F G : EnrichedFunctor V D C) (Z : V) (f : Z ⟶ obj F G) (x : D) :
    (familyEquiv F G Z f).app x = f ≫ π F G x := rfl

/-- The family bijection is natural in the parameter. -/
theorem familyEquiv_precomp {W : V} (p : W ⟶ Z) (f : Z ⟶ obj F G) :
    familyEquiv F G W (p ≫ f) =
      (enrichedNatTransYoneda F G).map p.op (familyEquiv F G Z f) := by
  apply GradedNatTrans.ext
  funext x
  exact Category.assoc p f (π F G x)

end Equalizer

/-- Enriched identities give the unit-parameter natural family. -/
theorem identityNaturality : IdentityNaturality := by
  intro V _ _ _ D _ C _ F
  exact (StrictNatTrans.equivGraded F F (StrictNatTrans.id F)).naturality

private theorem comp_three {A B R : V} {T U X Y : C}
    (f : A ⟶ T ⟶[V] U) (g : B ⟶ U ⟶[V] X) (h : R ⟶ X ⟶[V] Y) :
    (α_ A B R).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ eComp V U X Y)) ≫ eComp V T U Y =
      (((f ⊗ₘ g) ≫ eComp V T U X) ⊗ₘ h) ≫ eComp V T X Y := by
  rw [← tensorHom_comp_whiskerLeft_assoc, ← tensorHom_comp_whiskerRight_assoc,
    ← e_assoc, associator_inv_naturality_assoc, Iso.hom_inv_id_assoc]

/-- Pointwise composition of families uses the tensor product of their parameters. -/
theorem compositionNaturality : CompositionNaturality := by
  intro V _ _ _ D _ C _ F G H Z W a b ha hb x y
  let K := x ⟶[V] y
  let f := F.map x y
  let g := G.map x y
  let h := H.map x y
  change (β_ (Z ⊗ W) K).hom ≫ (f ⊗ₘ ((a y ⊗ₘ b y) ≫ eComp V _ _ _)) ≫ eComp V _ _ _ =
    (((a x ⊗ₘ b x) ≫ eComp V _ _ _) ⊗ₘ h) ≫ eComp V _ _ _
  have ha' : (β_ Z K).hom ≫ (f ⊗ₘ a y) ≫ eComp V _ _ _ =
      (a x ⊗ₘ g) ≫ eComp V _ _ _ := ha x y
  have hb' : (β_ W K).hom ≫ (g ⊗ₘ b y) ≫ eComp V _ _ _ =
      (b x ⊗ₘ h) ≫ eComp V _ _ _ := hb x y
  calc
    _ = (α_ Z W K).hom ≫ Z ◁ (β_ W K).hom ≫ (α_ Z K W).inv ≫
        ((((β_ Z K).hom ≫ (f ⊗ₘ a y) ≫ eComp V _ _ _) ⊗ₘ b y) ≫ eComp V _ _ _) := by
      rw [braiding_tensor_left_hom, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, comp_three, whiskerRight_comp_tensorHom_assoc]
    _ = (α_ Z W K).hom ≫ (a x ⊗ₘ ((β_ W K).hom ≫ (g ⊗ₘ b y) ≫ eComp V _ _ _)) ≫
        eComp V _ _ _ := by
      rw [ha', ← comp_three, Iso.inv_hom_id_assoc, whiskerLeft_comp_tensorHom_assoc]
    _ = _ := by rw [hb', comp_three]

section Self

variable [MonoidalClosed V]

private theorem uncurry_comp {A B P Q R : V}
    (f : A ⟶ (ihom P).obj Q) (g : B ⟶ (ihom Q).obj R) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ eComp V P Q R) =
      (α_ P A B).inv ≫ MonoidalClosed.uncurry f ▷ B ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
    MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    tensorHom_comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq, tensorHom_def]
  simp only [Category.assoc, MonoidalClosed.uncurry_eq g, Functor.id_obj]

end Self

section TensorFamilies

variable [EnrichedBase.{w, v, i} V]

@[simp]
theorem evaluate_transpose {Z P Q : V} (f : Z ⊗ P ⟶ Q) :
    evaluate (transpose f) = f := by
  simp only [transpose, evaluate, MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]

@[simp]
theorem transpose_evaluate {Z P Q : V} (f : Z ⟶ (ihom P).obj Q) :
    transpose (evaluate f) = f := by
  simp only [transpose, evaluate, Iso.hom_inv_id_assoc, MonoidalClosed.curry_uncurry]

/-- Adjunction identifies the componentwise tensor equation with enriched naturality. -/
theorem tensorNaturality : TensorNaturality := by
  intro V _ _ D _ _ F G Z a
  unfold IsTensorNatural IsNatural
  refine forall_congr' (fun x ↦ forall_congr' (fun y ↦ ?_))
  conv_rhs =>
    rw [← MonoidalClosed.uncurry_injective.eq_iff, MonoidalClosed.uncurry_natural_left,
      uncurry_comp, uncurry_comp]
    simp only [transpose, MonoidalClosed.uncurry_curry, Category.assoc]

/-- The equalizer represents tensor-parametrized natural families into the closed base. -/
theorem tensorRepresentation : TensorRepresentation := by
  intro V _ _ D _ _ F G Z a
  rw [tensorNaturality F G Z a, parameterRepresentation F G Z (fun x ↦ transpose (a x))]
  have compare (k : Z ⟶ obj F G) (x : D) :
      k ≫ π F G x = transpose (a x) ↔ evaluate (k ≫ π F G x) = a x :=
    ⟨fun h ↦ by rw [h, evaluate_transpose], fun h ↦ by rw [← h, transpose_evaluate]⟩
  simp only [proj_eq_π, compare]

/-- The tensor form of the universal family bijection. -/
def tensorFamilyEquiv (F G : EnrichedFunctor V D V) (Z : V) :
    (Z ⟶ obj F G) ≃ {a : ∀ x : D, Z ⊗ F.obj x ⟶ G.obj x // IsTensorNatural F G a} where
  toFun f := ⟨fun x ↦ evaluate (f ≫ π F G x),
    (tensorNaturality F G Z _).mpr
      (by simpa only [transpose_evaluate] using naturality_of_hom f)⟩
  invFun a := lift (fun x ↦ transpose (a.val x)) ((tensorNaturality F G Z _).mp a.property)
  left_inv f := hom_ext (fun x ↦ by simp)
  right_inv a := Subtype.ext (funext (fun x ↦ by simp))

@[simp]
theorem tensorFamilyEquiv_app (F G : EnrichedFunctor V D V) (Z : V)
    (f : Z ⟶ obj F G) (x : D) :
    (tensorFamilyEquiv F G Z f).val x = evaluate (f ≫ π F G x) := rfl

end TensorFamilies

section Enrichment

variable [EnrichedBase.{w, v, i} V]

/-- The limits defining natural hom-objects admit pointwise identities and composition. -/
def pointwiseOperations : PointwiseOperations (V := V) (D := D) (C := C) where
  identity F := lift (fun x ↦ eId V (F.toEnrichedFunctor.obj x))
    (identityNaturality F.toEnrichedFunctor)
  compose F G H := lift
    (fun x ↦ (π F.toEnrichedFunctor G.toEnrichedFunctor x ⊗ₘ
      π G.toEnrichedFunctor H.toEnrichedFunctor x) ≫ eComp V _ _ _)
    (compositionNaturality _ _ (naturality F.toEnrichedFunctor G.toEnrichedFunctor)
      (naturality G.toEnrichedFunctor H.toEnrichedFunctor))
  identity_proj _ x := lift_π _ _ x
  compose_proj _ _ _ x := lift_π _ _ x

local notation "ops" => (pointwiseOperations (V := V) (D := D) (C := C))

@[reassoc (attr := simp)]
theorem identity_π (F : EnrichedFunctorCategory V D C) (x : D) :
    (ops).identity F ≫ π F.toEnrichedFunctor F.toEnrichedFunctor x = eId V (F.toEnrichedFunctor.obj x) :=
  (ops).identity_proj F x

@[reassoc (attr := simp)]
theorem compose_π (F G H : EnrichedFunctorCategory V D C) (x : D) :
    (ops).compose F G H ≫ π F.toEnrichedFunctor H.toEnrichedFunctor x =
      (π F.toEnrichedFunctor G.toEnrichedFunctor x ⊗ₘ π G.toEnrichedFunctor H.toEnrichedFunctor x) ≫
        eComp V _ _ _ :=
  (ops).compose_proj F G H x

/-- The enriched category on enriched functors, with hom-objects given by the equalizer. -/
@[instance_reducible]
def category : EnrichedCategory V (EnrichedFunctorCategory V D C) where
  Hom F G := obj F.toEnrichedFunctor G.toEnrichedFunctor
  id := (ops).identity
  comp := (ops).compose
  id_comp F G := by
    apply hom_ext
    intro x
    simp only [Category.assoc, compose_π, Category.id_comp,
      whiskerRight_comp_tensorHom_assoc, identity_π,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
  comp_id F G := by
    apply hom_ext
    intro x
    simp only [Category.assoc, compose_π, Category.id_comp,
      whiskerLeft_comp_tensorHom_assoc, identity_π,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]
  assoc F G H J := by
    apply hom_ext
    intro x
    simp only [Category.assoc, compose_π,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    rw [← comp_three, Iso.inv_hom_id_assoc]

/-- Identify ordinary strict transformations with unit-shaped maps to the natural hom. -/
def strictEquiv (F G : EnrichedFunctor V D C) : StrictNatTrans F G ≃ (𝟙_ V ⟶ obj F G) :=
  (StrictNatTrans.equivGraded F G).trans (familyEquiv F G (𝟙_ V)).symm

@[reassoc (attr := simp)]
theorem strictEquiv_π {F G : EnrichedFunctor V D C} (a : StrictNatTrans F G) (x : D) :
    strictEquiv F G a ≫ π F G x = a.app x :=
  lift_π _ ((StrictNatTrans.equivGraded F G a).naturality) x

/-- The functor category's underlying arrows are the strict enriched transformations. -/
instance enrichedOrdinaryCategory :
    EnrichedOrdinaryCategory V (EnrichedFunctorCategory V D C) where
  toEnrichedCategory := category
  homEquiv {F G} := strictEquiv F.toEnrichedFunctor G.toEnrichedFunctor
  homEquiv_id F := by
    apply hom_ext
    intro x
    change strictEquiv _ _ (EnrichedBasicsSpec.id F.toEnrichedFunctor) ≫ π _ _ x =
      (ops).identity F ≫ π _ _ x
    simp only [strictEquiv_π, EnrichedBasicsSpec.id_app, identity_π]
  homEquiv_comp {F G H} f g := by
    apply hom_ext
    intro x
    change strictEquiv _ _ (EnrichedBasicsSpec.comp f g) ≫ π _ _ x =
      ((λ_ (𝟙_ V)).inv ≫ (strictEquiv _ _ f ⊗ₘ strictEquiv _ _ g) ≫ (ops).compose F G H) ≫ π _ _ x
    simp only [strictEquiv_π, EnrichedBasicsSpec.comp_app, Category.assoc,
      compose_π, tensorHom_comp_tensorHom_assoc]

/-- The constructed ordinary-enriched structure uses the required hom-objects
and has the prescribed pointwise operations and evaluation maps. -/
theorem functorEnrichment : FunctorEnrichment := by
  intro V _ _ D _ C _ _
  refine ⟨pointwiseOperations, enrichedOrdinaryCategory, rfl, fun _ ↦ HEq.rfl,
    fun _ _ _ ↦ HEq.rfl, ?_⟩
  intro F G f x
  exact strictEquiv_π f x

/-- Evaluation at an object is an enriched functor. -/
def evaluation (x : D) : EnrichedFunctor V (EnrichedFunctorCategory V D C) C where
  obj F := F.toEnrichedFunctor.obj x
  map F G := π F.toEnrichedFunctor G.toEnrichedFunctor x
  map_id F := (ops).identity_proj F x
  map_comp F G H := (ops).compose_proj F G H x

/-- A full subcategory of enriched functors inherits the same enriched hom-objects. -/
def fullSubcategoryInclusion (P : ObjectProperty (EnrichedFunctorCategory V D C)) :
    EnrichedFunctor V P.FullSubcategory (EnrichedFunctorCategory V D C) where
  obj F := F.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]
    rfl

/-- The inherited enrichment makes the inclusion fully faithful on hom-objects. -/
theorem fullSubcategoryInclusion_fullyFaithful
    (P : ObjectProperty (EnrichedFunctorCategory V D C)) :
    EnrichedFullyFaithful (fullSubcategoryInclusion P) := by
  intro F G
  change IsIso (𝟙 _)
  infer_instance

end Enrichment

end NaturalHom

end TopicsUA

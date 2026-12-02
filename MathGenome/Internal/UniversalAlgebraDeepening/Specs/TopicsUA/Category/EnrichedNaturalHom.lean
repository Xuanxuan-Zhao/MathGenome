import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! The natural hom-object for an enriched source category. -/

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open BraidedCategory
open scoped MonoidalClosed

universe w v i u

namespace EnrichedNaturalHomSpec

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]

section Families

variable [BraidedCategory V]

/-- The strict naturality equation for a family parametrized by an arbitrary base object. -/
def IsNatural {Z : V} (F G : EnrichedFunctor V D C)
    (a : ∀ x : D, Z ⟶ F.obj x ⟶[V] G.obj x) : Prop :=
  ∀ x y : D,
    (β_ Z (x ⟶[V] y)).hom ≫ (F.map x y ⊗ₘ a y) ≫ eComp V _ _ _ =
      (a x ⊗ₘ G.map x y) ≫ eComp V _ _ _

/-- A parameterized natural family, with the usual braiding on its parameter. -/
abbrev Family (Z : V) (F G : EnrichedFunctor V D C) :=
  GradedNatTrans ((Center.ofBraided V).obj Z) F G

end Families

/-- Limits of size i include the finite parallel-pair limits. -/
theorem baseHasEqualizers [EnrichedBase.{w, v, i} V] : HasEqualizers V := by
  letI : HasLimitsOfSize.{0, 0} V := hasLimitsOfSizeShrink V
  infer_instance

attribute [local instance] baseHasEqualizers

section Equalizer

variable [EnrichedBase.{w, v, i} V]

/-- The product of the component hom-objects. -/
abbrev componentProduct (F G : EnrichedFunctor V D C) : V :=
  ∏ᶜ (fun x : D ↦ F.obj x ⟶[V] G.obj x)

/-- The product that records naturality on all enriched source hom-objects. -/
abbrev equationProduct (F G : EnrichedFunctor V D C) : V :=
  ∏ᶜ (fun p : D × D ↦ (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2))

/-- Act first by the source functor and then take the component at the target. -/
def naturalityLeft (F G : EnrichedFunctor V D C) :
    componentProduct F G ⟶ equationProduct F G :=
  Pi.lift fun p : D × D ↦ MonoidalClosed.curry
    ((F.map p.1 p.2 ⊗ₘ Pi.π (fun x : D ↦ F.obj x ⟶[V] G.obj x) p.2) ≫ eComp V _ _ _)

/-- Take the component at the source and then act by the target functor. -/
def naturalityRight (F G : EnrichedFunctor V D C) :
    componentProduct F G ⟶ equationProduct F G :=
  Pi.lift fun p : D × D ↦ MonoidalClosed.curry
    ((β_ (p.1 ⟶[V] p.2) (componentProduct F G)).hom ≫
      (Pi.π (fun x : D ↦ F.obj x ⟶[V] G.obj x) p.1 ⊗ₘ G.map p.1 p.2) ≫ eComp V _ _ _)

/-- The natural hom-object is the equalizer of the two transposed action maps. -/
abbrev homObj (F G : EnrichedFunctor V D C) : V :=
  equalizer (naturalityLeft F G) (naturalityRight F G)

/-- Evaluation of a natural family at one object of the source. -/
def proj (F G : EnrichedFunctor V D C) (x : D) : homObj F G ⟶ F.obj x ⟶[V] G.obj x :=
  equalizer.ι _ _ ≫ Pi.π (fun x : D ↦ F.obj x ⟶[V] G.obj x) x

set_option linter.checkUnivs false

def HomObjType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    [EnrichedBase.{w, v, i} V], EnrichedFunctor V D C → EnrichedFunctor V D C → V

def ProjType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    [EnrichedBase.{w, v, i} V] (F G : EnrichedFunctor V D C) (x : D),
    homObj F G ⟶ F.obj x ⟶[V] G.obj x

/-- The equalizer represents natural families by its component maps. -/
def ParameterRepresentation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    [EnrichedBase.{w, v, i} V] (F G : EnrichedFunctor V D C) (Z : V)
    (a : ∀ x : D, Z ⟶ F.obj x ⟶[V] G.obj x),
    IsNatural F G a ↔ ∃! k : Z ⟶ homObj F G, ∀ x, k ≫ proj F G x = a x

/-- The enriched identities are a natural family. -/
def IdentityNaturality : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    (F : EnrichedFunctor V D C), IsNatural F F (fun x ↦ eId V (F.obj x))

/-- Composing two natural families composes the parameters by tensor product. -/
def CompositionNaturality : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    {F G H : EnrichedFunctor V D C} {Z W : V}
    (a : ∀ x : D, Z ⟶ F.obj x ⟶[V] G.obj x)
    (b : ∀ x : D, W ⟶ G.obj x ⟶[V] H.obj x),
    IsNatural F G a → IsNatural G H b →
    IsNatural F H (fun x ↦ (a x ⊗ₘ b x) ≫ eComp V (F.obj x) (G.obj x) (H.obj x))

end Equalizer

section Self

variable [EnrichedBase.{w, v, i} V]

/-- Convert a tensor-parametrized component into its internal hom transpose. -/
def transpose {Z P Q : V} (f : Z ⊗ P ⟶ Q) : Z ⟶ (ihom P).obj Q :=
  MonoidalClosed.curry ((β_ P Z).hom ≫ f)

/-- Evaluate a component with the parameter on the left. -/
def evaluate {Z P Q : V} (a : Z ⟶ (ihom P).obj Q) : Z ⊗ P ⟶ Q :=
  (β_ P Z).inv ≫ MonoidalClosed.uncurry a

/-- The tensor-family equation, using Mathlib's left tensor closed adjunction.
The input consists of F(x) tensored with the parameter and the source hom-object. -/
def IsTensorNatural {Z : V} (F G : EnrichedFunctor V D V)
    (a : ∀ x : D, Z ⊗ F.obj x ⟶ G.obj x) : Prop :=
  ∀ x y : D,
    (F.obj x ◁ (β_ Z (x ⟶[V] y)).hom) ≫ (α_ _ _ _).inv ≫
      (MonoidalClosed.uncurry (F.map x y) ▷ Z) ≫ (β_ (F.obj y) Z).hom ≫ a y =
    (α_ _ _ _).inv ≫
      (((β_ (F.obj x) Z).hom ≫ a x) ▷ (x ⟶[V] y)) ≫
        MonoidalClosed.uncurry (G.map x y)

/-- The closed action formulation is equivalent to the hom-object equation. -/
def TensorNaturality : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (F G : EnrichedFunctor V D V) (Z : V) (a : ∀ x : D, Z ⊗ F.obj x ⟶ G.obj x),
    IsTensorNatural F G a ↔ IsNatural F G (fun x ↦ transpose (a x))

/-- Every strict tensor-parametrized family arises uniquely by evaluation. -/
def TensorRepresentation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
    (F G : EnrichedFunctor V D V) (Z : V) (a : ∀ x : D, Z ⊗ F.obj x ⟶ G.obj x),
    IsTensorNatural F G a ↔
      ∃! k : Z ⟶ homObj F G, ∀ x, evaluate (k ≫ proj F G x) = a x

end Self

section Enrichment

variable [EnrichedBase.{w, v, i} V]

/-- The functor category and its ordinary strict transformations share the same objects. -/
abbrev FunctorCategory (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (D : Type i) [EnrichedCategory V D] (C : Type u) [EnrichedCategory V C] :=
  StrictEnrichedFunctor V D C

/-- Enriched presheaves are enriched functors out of the enriched opposite. -/
abbrev Presheaf (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (D : Type i) [EnrichedCategory V D] [MonoidalClosed V] :=
  FunctorCategory V Dᵒᵖ V

def FunctorCategoryType : Type _ :=
  ∀ (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (D : Type i) [EnrichedCategory V D] (C : Type u) [EnrichedCategory V C],
    Type (max i u w)

def PresheafType : Type _ :=
  ∀ (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]
    (D : Type i) [EnrichedCategory V D] [MonoidalClosed V], Type (max i v w)

/-- Operations on the prescribed hom-objects with their pointwise formulas. -/
structure PointwiseOperations where
  identity (F : FunctorCategory V D C) : 𝟙_ V ⟶ homObj F.toEnrichedFunctor F.toEnrichedFunctor
  compose (F G H : FunctorCategory V D C) :
    homObj F.toEnrichedFunctor G.toEnrichedFunctor ⊗
      homObj G.toEnrichedFunctor H.toEnrichedFunctor ⟶ homObj F.toEnrichedFunctor H.toEnrichedFunctor
  identity_proj (F : FunctorCategory V D C) (x : D) :
    identity F ≫ proj F.toEnrichedFunctor F.toEnrichedFunctor x = eId V (F.toEnrichedFunctor.obj x)
  compose_proj (F G H : FunctorCategory V D C) (x : D) :
    compose F G H ≫ proj F.toEnrichedFunctor H.toEnrichedFunctor x =
      (proj F.toEnrichedFunctor G.toEnrichedFunctor x ⊗ₘ
        proj G.toEnrichedFunctor H.toEnrichedFunctor x) ≫ eComp V _ _ _

/-- The functor-category enrichment exists with pointwise identities and composition.
The identification of underlying arrows is evaluation at the components. -/
def FunctorEnrichment : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    [EnrichedBase.{w, v, i} V],
    ∃ (ops : PointwiseOperations (V := V) (D := D) (C := C))
      (E : EnrichedOrdinaryCategory V (FunctorCategory V D C))
      (h : E.toEnrichedCategory.Hom =
        fun F G ↦ homObj F.toEnrichedFunctor G.toEnrichedFunctor),
      (∀ F, HEq (E.toEnrichedCategory.id F) (ops.identity F)) ∧
      (∀ F G H, HEq (E.toEnrichedCategory.comp F G H) (ops.compose F G H)) ∧
      ∀ (F G : FunctorCategory V D C) (f : F ⟶ G) (x : D),
        (cast (congrArg (fun O ↦ (𝟙_ V ⟶ O)) (congrFun (congrFun h F) G))
            (E.homEquiv f)) ≫ proj F.toEnrichedFunctor G.toEnrichedFunctor x = f.app x

end Enrichment

end EnrichedNaturalHomSpec
end TopicsUA

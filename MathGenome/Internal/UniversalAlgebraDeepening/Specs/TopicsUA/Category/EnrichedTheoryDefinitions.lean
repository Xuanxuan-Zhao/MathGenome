import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightClass
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedMonad
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

/-! Labelled enriched theories, their models, and concrete presentations. -/

noncomputable section

namespace TopicsUA.EnrichedTheorySpec

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed

universe w v i a k b c c₁ c₂ c₃

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

/-- A fresh copy of the arity labels can carry the theory enrichment. -/
structure Label (A : Type a) where
  arity : A

def labelEquiv (A : Type a) : A ≃ Label A :=
  ⟨Label.mk, Label.arity, fun _ ↦ rfl, fun _ ↦ rfl⟩

def opLabelEquiv (A : Type a) : Aᵒᵖ ≃ (Label A)ᵒᵖ :=
  ⟨fun x ↦ op ⟨x.unop⟩, fun y ↦ op y.unop.arity, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- An enriched extension of the fixed labelled arities. -/
structure Extension {S : Type a} [EnrichedCategory V S] {T : Type b} (labels : S ≃ T) where
  enrichment : EnrichedCategory V T
  arities : @EnrichedFunctor V _ _ S _ T enrichment
  onLabels : ∀ s, arities.obj s = labels s

namespace Extension

variable {S : Type a} [EnrichedCategory V S] {T : Type b} {labels : S ≃ T}

/-- A triangle under the arities, commuting as enriched functors. -/
@[ext]
structure Triangle (B C : Extension (V := V) labels) where
  functor : @EnrichedFunctor V _ _ T B.enrichment T C.enrichment
  commutes : @EnrichedFunctor.comp V _ _ S T T _ B.enrichment C.enrichment B.arities functor =
    C.arities

/-- A triangle preserves every label. -/
theorem Triangle.onLabels {B C : Extension (V := V) labels} (f : Triangle B C) (x : T) :
    @EnrichedFunctor.obj V _ _ T B.enrichment T C.enrichment f.functor x = x := by
  obtain ⟨s, rfl⟩ := labels.surjective x
  have h := congrArg (fun (F : @EnrichedFunctor V _ _ S _ T C.enrichment) ↦ @EnrichedFunctor.obj V _ _ S _ T C.enrichment F s) f.commutes
  change @EnrichedFunctor.obj V _ _ T B.enrichment T C.enrichment f.functor
    (@EnrichedFunctor.obj V _ _ S _ T B.enrichment B.arities s) =
    @EnrichedFunctor.obj V _ _ S _ T C.enrichment C.arities s at h
  rwa [B.onLabels, C.onLabels] at h

theorem enriched_id_comp {D : Type*} [EnrichedCategory V D]
    {E : Type*} [EnrichedCategory V E] (F : EnrichedFunctor V D E) :
    (EnrichedFunctor.id V D).comp V F = F := by
  refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
  intro x y
  change (𝟙 _ ≫ F.map x y) ≫ 𝟙 _ = F.map x y
  simp

theorem enriched_comp_id {D : Type*} [EnrichedCategory V D]
    {E : Type*} [EnrichedCategory V E] (F : EnrichedFunctor V D E) :
    F.comp V (EnrichedFunctor.id V E) = F := by
  refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
  intro x y
  change (F.map x y ≫ 𝟙 _) ≫ 𝟙 _ = F.map x y
  simp

theorem enriched_assoc {D : Type*} [EnrichedCategory V D] {E : Type*} [EnrichedCategory V E]
    {F : Type*} [EnrichedCategory V F] {G : Type*} [EnrichedCategory V G]
    (p : EnrichedFunctor V D E) (q : EnrichedFunctor V E F) (r : EnrichedFunctor V F G) :
    (p.comp V q).comp V r = p.comp V (q.comp V r) := by
  refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
  intro x y
  change ((p.map x y ≫ q.map _ _) ≫ r.map _ _) ≫ 𝟙 _ = p.map x y ≫ q.map _ _ ≫ r.map _ _
  simp [Category.assoc]

instance : Category (Extension (V := V) labels) where
  Hom := Triangle
  id B := ⟨@EnrichedFunctor.id V _ _ T B.enrichment,
    @enriched_comp_id V _ _ S _ T B.enrichment B.arities⟩
  comp {B C D} f g := ⟨@EnrichedFunctor.comp V _ _ T T T B.enrichment C.enrichment
    D.enrichment f.functor g.functor, by
      exact (@enriched_assoc V _ _ S _ T B.enrichment T C.enrichment T D.enrichment
        B.arities f.functor g.functor).symm.trans
        ((congrArg (fun h ↦ @EnrichedFunctor.comp V _ _ S T T _ C.enrichment D.enrichment
          h g.functor) f.commutes).trans g.commutes)⟩
  id_comp {B C} f := Triangle.ext (@enriched_id_comp V _ _ T B.enrichment T C.enrichment f.functor)
  comp_id {B C} f := Triangle.ext (@enriched_comp_id V _ _ T B.enrichment T C.enrichment f.functor)
  assoc {B C D E} f g h := Triangle.ext
    (@enriched_assoc V _ _ T B.enrichment T C.enrichment T D.enrichment T E.enrichment
      f.functor g.functor h.functor)

end Extension

section ConcreteEnrichment

variable {C K D : Type*} [Category C] [Category K] [Category D]
  [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V K]
  [EnrichedOrdinaryCategory V D]

/-- An enrichment of an ordinary functor, with the same action on unit-shaped arrows. -/
structure HomAction (F : C ⥤ D) where
  map : ∀ x y : C, (x ⟶[V] y) ⟶ F.obj x ⟶[V] F.obj y
  map_id : ∀ x, eId V x ≫ map x x = eId V (F.obj x)
  map_comp : ∀ x y z, eComp V x y z ≫ map x z =
    (map x y ⊗ₘ map y z) ≫ eComp V (F.obj x) (F.obj y) (F.obj z)
  map_unit : ∀ {x y : C} (f : x ⟶ y), eHomEquiv V f ≫ map x y = eHomEquiv V (F.map f)

attribute [reassoc] HomAction.map_comp

variable {F : C ⥤ D} {N : K ⥤ D}

/-- The product of the model hom-object and the carrier hom-object. -/
abbrev homProduct [HasBinaryProducts V] (X Y : Comma F N) : V :=
  (X.left ⟶[V] Y.left) ⨯ (X.right ⟶[V] Y.right)

/-- Follow a model family by the comparison of the target presentation. -/
def postComparison [HasBinaryProducts V] (f : HomAction (V := V) F) (X Y : Comma F N) :
    homProduct (V := V) X Y ⟶ F.obj X.left ⟶[V] N.obj Y.right :=
  prod.fst ≫ f.map X.left Y.left ≫ eHomWhiskerLeft V (F.obj X.left) Y.hom

/-- Precede a carrier family by the comparison of the source presentation. -/
def preComparison [HasBinaryProducts V] (n : HomAction (V := V) N) (X Y : Comma F N) :
    homProduct (V := V) X Y ⟶ F.obj X.left ⟶[V] N.obj Y.right :=
  prod.snd ≫ n.map X.right Y.right ≫ eHomWhiskerRight V X.hom (N.obj Y.right)

/-- Compatible parameterized pairs are represented by this equalizer. -/
abbrev concreteHom [HasBinaryProducts V] [HasEqualizers V]
    (f : HomAction (V := V) F) (n : HomAction (V := V) N) (X Y : Comma F N) : V :=
  equalizer (postComparison f X Y) (preComparison n X Y)

abbrev concreteModelProjection [HasBinaryProducts V] [HasEqualizers V]
    (f : HomAction (V := V) F) (n : HomAction (V := V) N) (X Y : Comma F N) :
    concreteHom f n X Y ⟶ X.left ⟶[V] Y.left :=
  equalizer.ι _ _ ≫ prod.fst

abbrev concreteCarrierProjection [HasBinaryProducts V] [HasEqualizers V]
    (f : HomAction (V := V) F) (n : HomAction (V := V) N) (X Y : Comma F N) :
    concreteHom f n X Y ⟶ X.right ⟶[V] Y.right :=
  equalizer.ι _ _ ≫ prod.snd

end ConcreteEnrichment

section Duality

variable [SymmetricCategory V]

/-- Double opposition has the original composition maps, under the canonical labels. -/
theorem doubleOpposite_comp {U : Type*} [EnrichedCategory V U] (x y z : U) :
    eComp V (op (op x)) (op (op y)) (op (op z)) = eComp V x y z := by
  simp only [eComp_op_eq]
  change (β_ (x ⟶[V] y) (y ⟶[V] z)).hom ≫ (β_ (y ⟶[V] z) (x ⟶[V] y)).hom ≫ _ = _
  rw [SymmetricCategory.symmetry_assoc]

/-- Remove double opposition from the source while retaining all object and hom labels. -/
def onOriginalSource {U T : Type*} [EnrichedCategory V U] [EnrichedCategory V T]
    (H : EnrichedFunctor V Uᵒᵖᵒᵖ T) : EnrichedFunctor V U T where
  obj x := H.obj (op (op x))
  map x y := H.map (op (op x)) (op (op y))
  map_id x := H.map_id (op (op x))
  map_comp x y z := by
    have h := H.map_comp (op (op x)) (op (op y)) (op (op z))
    rw [doubleOpposite_comp] at h
    exact h

variable {A : Type a} [EnrichedCategory V A]

/-- The same unit and hom actions in the covariant orientation. -/
def dualArity (E : Extension (V := V) (opLabelEquiv A)) :
    letI := E.enrichment
    EnrichedFunctor V A (Label A)ᵒᵖᵒᵖ :=
  letI := E.enrichment
  onOriginalSource (WeightedLimitsSpec.opposite E.arities)

end Duality

section Weighted

variable [EnrichedBase.{w,v,i} V] {A : Type a} [EnrichedCategory V A]

/-- The opposite orientation in the paper. Only limits of arity diagrams enter the test. -/
def Lawvere (Φ : WeightClassSpec.Class.{w,v,i} V) :=
  (show ObjectProperty (Extension (V := V) (opLabelEquiv A)) from
    fun E ↦ @WeightClassSpec.Continuous V _ _ _ _ _ _ E.enrichment Φ E.arities).FullSubcategory

/-- The covariant orientation consists of the labelled arity colimit preservers. -/
def Covariant (Φ : WeightClassSpec.Class.{w,v,i} V) :=
  (show ObjectProperty (Extension (V := V) (opLabelEquiv A)) from
    fun E ↦
      letI := E.enrichment
      WeightClassSpec.Cocontinuous Φ (dualArity E)).FullSubcategory

instance (Φ : WeightClassSpec.Class.{w,v,i} V) : Category (Lawvere (A := A) Φ) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

instance (Φ : WeightClassSpec.Class.{w,v,i} V) : Category (Covariant (A := A) Φ) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

variable {Φ : WeightClassSpec.Class.{w,v,i} V}

def Lawvere.L (_E : Lawvere (A := A) Φ) := (Label A)ᵒᵖ

instance lawvereEnrichment (E : Lawvere (A := A) Φ) : EnrichedCategory V E.L :=
  E.obj.enrichment

/-- The arity functor which model restriction uses. -/
abbrev Lawvere.lawvereArity (E : Lawvere (A := A) Φ) : EnrichedFunctor V Aᵒᵖ E.L :=
  E.obj.arities

def Covariant.B (_j : Covariant (A := A) Φ) := (Label A)ᵒᵖᵒᵖ

instance covariantEnrichment (j : Covariant (A := A) Φ) : EnrichedCategory V j.B :=
  letI := j.obj.enrichment
  inferInstanceAs (EnrichedCategory V ((Label A)ᵒᵖᵒᵖ))

/-- The map in a commuting triangle, regarded as a functor on the theory labels. -/
def triangleFunctor {E E' : Lawvere (A := A) Φ} (f : E ⟶ E') :
    EnrichedFunctor V E.L E'.L :=
  f.hom.functor

abbrev Covariant.covariantArity (j : Covariant (A := A) Φ) : EnrichedFunctor V A j.B :=
  dualArity j.obj

/-- The arity continuity test on presheaves in the covariant presentation. -/
def CovariantPresheafModel (B : Covariant (A := A) Φ) :=
  (show ObjectProperty (StrictEnrichedFunctor V B.Bᵒᵖ V) from
    fun M ↦ WeightClassSpec.Continuous Φ
      ((WeightedLimitsSpec.opposite B.covariantArity).comp V M.toEnrichedFunctor)).FullSubcategory

instance (B : Covariant (A := A) Φ) : Category (CovariantPresheafModel B) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

/-- Continuity is tested on the arities. Morphisms are strict transformations on all of L. -/
def Model (E : Lawvere (A := A) Φ) :=
  (show ObjectProperty (StrictEnrichedFunctor V E.L V) from
    fun M ↦ WeightClassSpec.Continuous Φ (E.lawvereArity.comp V M.toEnrichedFunctor)).FullSubcategory

instance (E : Lawvere (A := A) Φ) : Category (Model E) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

abbrev modelFunctor {E : Lawvere (A := A) Φ} (M : Model E) : EnrichedFunctor V E.L V :=
  M.obj.toEnrichedFunctor

/-- Ordinary precomposition on strict transformations works for any label universe. -/
def precompose {D : Type*} [EnrichedCategory V D] {C : Type*} [EnrichedCategory V C]
    {U : Type*} [EnrichedCategory V U] (H : EnrichedFunctor V D C) :
    StrictEnrichedFunctor V C U ⥤ StrictEnrichedFunctor V D U where
  obj M := StrictEnrichedFunctor.of (H.comp V M.toEnrichedFunctor)
  map f := EnrichedBasicsSpec.whiskerLeft H f
  map_id _ := StrictNatTrans.ext rfl
  map_comp _ _ := StrictNatTrans.ext rfl

def restriction (E : Lawvere (A := A) Φ) :
    Model E ⥤ StrictEnrichedFunctor V Aᵒᵖ V where
  obj M := (precompose E.lawvereArity).obj M.obj
  map f := (precompose E.lawvereArity).map f.hom
  map_id M := (precompose E.lawvereArity).map_id M.obj
  map_comp f g := (precompose E.lawvereArity).map_comp f.hom g.hom

/-- The enriched restricted representable, without a smallness assumption on A. -/
abbrev nerve {K : Type k} [EnrichedCategory V K] (ι : EnrichedFunctor V A K) (X : K) :
    EnrichedFunctor V Aᵒᵖ V :=
  (WeightedLimitsSpec.opposite ι).comp V (WeightedLimitsSpec.homTo X)

/-- The ordinary category of concrete presentations is the invertible-arrow
part of the comma category of restriction and the arity nerve. -/
def Concrete (E : Lawvere (A := A) Φ) {K : Type k} [EnrichedCategory V K]
    (N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Aᵒᵖ V) :=
  (show ObjectProperty (Comma (restriction E) N) from fun X ↦ IsIso X.hom).FullSubcategory

instance (E : Lawvere (A := A) Φ) {K : Type k} [EnrichedCategory V K]
    (N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Aᵒᵖ V) : Category (Concrete E N) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

/-- Accessibility is tested on the underlying enriched endofunctor. -/
def accessibleMonad {K : Type k} [EnrichedCategory V K] (Φ : WeightClassSpec.Class.{w,v,i} V) :
    EnrichedMonadSpec.MonadData V K → Prop :=
  fun P ↦ WeightClassSpec.Accessible Φ P.functor

end Weighted

section Contracts

/-- The covariant arity functor preserves the weighted colimits dual to the arity limits. -/
def DualPreservation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type a} [EnrichedCategory V A] (Φ : WeightClassSpec.Class.{w,v,i} V)
    (E : Extension (V := V) (opLabelEquiv A)),
    letI := E.enrichment
    WeightClassSpec.Continuous Φ E.arities ↔ WeightClassSpec.Cocontinuous Φ (dualArity E)

def DualPresentation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type a} [EnrichedCategory V A] (Φ : WeightClassSpec.Class.{w,v,i} V),
    ∃ e : Lawvere (A := A) Φ ≌ Covariant (A := A) Φ,
      (∀ E, (e.functor.obj E).obj = E.obj) ∧
      (∀ B : Covariant (A := A) Φ, Function.Bijective B.covariantArity.obj) ∧
      (∀ B : Covariant (A := A) Φ,
        Nonempty (Model (e.inverse.obj B) ≌ CovariantPresheafModel B))

/-- Any covariant arity functor on the fixed labels can be read in the dual presentation. -/
def CovariantRecovery : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type a} [EnrichedCategory V A] (Φ : WeightClassSpec.Class.{w,v,i} V)
    (Q : EnrichedCategory V (Label A)ᵒᵖᵒᵖ)
    (j : @EnrichedFunctor V _ _ A _ (Label A)ᵒᵖᵒᵖ Q),
    (letI := Q; ∀ a, j.obj a = op (op ⟨a⟩)) →
    @WeightClassSpec.Cocontinuous V _ _ _ A _ _ Q Φ j →
    ∃ B : Covariant (A := A) Φ, HEq (covariantEnrichment B) Q ∧ HEq B.covariantArity j

/-- The monad morphisms of the accessible subcategory are the inherited ones. -/
def AccessibleMonadCategory : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {K : Type k} [EnrichedCategory V K] (Φ : WeightClassSpec.Class.{w,v,i} V),
    ∃ cat : Category.{max k w} (EnrichedMonadSpec.MonadData V K),
      letI := cat
      let P : ObjectProperty (EnrichedMonadSpec.MonadData V K) := accessibleMonad Φ
      Nonempty P.ι.FullyFaithful ∧
        ∃ e : ∀ X Y : P.FullSubcategory, (X ⟶ Y) ≃ EnrichedMonadSpec.HomData X.obj Y.obj,
          (∀ X, (e X X (𝟙 X)).toStrictNatTrans = EnrichedBasicsSpec.id X.obj.functor) ∧
          ∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z),
            (e X Z (f ≫ g)).toStrictNatTrans =
              EnrichedBasicsSpec.comp (e X Y f).toStrictNatTrans (e Y Z g).toStrictNatTrans

def ModelReindexing : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type a} [EnrichedCategory V A] (Φ : WeightClassSpec.Class.{w,v,i} V),
    ∃ R : ∀ {E E' : Lawvere (A := A) Φ}, (E ⟶ E') → Model E' ⥤ Model E,
      (∀ E, R (𝟙 E) = 𝟭 (Model E)) ∧
      (∀ {E E' E'' : Lawvere (A := A) Φ} (f : E ⟶ E') (g : E' ⟶ E''),
        R (f ≫ g) = R g ⋙ R f) ∧
      (∀ {E E' : Lawvere (A := A) Φ} (f : E ⟶ E'), R f ⋙ restriction E = restriction E') ∧
      (∀ {E E' : Lawvere (A := A) Φ} (f : E ⟶ E') (M : Model E'),
        modelFunctor ((R f).obj M) = (triangleFunctor f).comp V (modelFunctor M)) ∧
      (∀ {E E' : Lawvere (A := A) Φ} (f : E ⟶ E') {M P : Model E'} (g : M ⟶ P) (x : E.L),
        HEq (((R f).map g).hom.app x) (g.hom.app ((triangleFunctor f).obj x)))

/-- The nerve acts on a carrier arrow by postcomposition on each arity hom-object. -/
def NerveFunctor : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type a} [EnrichedCategory V A] {K : Type k} [EnrichedCategory V K]
    (ι : EnrichedFunctor V A K),
    ∃ N : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Aᵒᵖ V,
      (∀ X, (N.obj X).toEnrichedFunctor = nerve ι (ForgetEnrichment.to V X)) ∧
      (∀ {X Y} (f : X ⟶ Y) (d : Aᵒᵖ), HEq ((N.map f).app d)
        (ForgetEnrichment.homTo V f ≫ (WeightedLimitsSpec.homFrom (V := V) (ι.obj d.unop)).map
          (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)))

/-- Small model hom-objects are the full natural homs, with the existing strict arrows. -/
def ModelEnrichment : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
    {A : Type i} [EnrichedCategory V A] (Φ : WeightClassSpec.Class.{w,v,i} V) (E : Lawvere (A := A) Φ),
    ∃ e : EnrichedOrdinaryCategory V (Model E),
      letI := e
      ∃ h : ∀ M P : Model E, (M ⟶[V] P) =
        EnrichedNaturalHomSpec.homObj (modelFunctor M) (modelFunctor P),
      ∀ (M P : Model E) (f : M ⟶ P) (x : E.L),
        eHomEquiv V f ≫ eqToHom (h M P) ≫
          EnrichedNaturalHomSpec.proj (modelFunctor M) (modelFunctor P) x = f.hom.app x

/-- The equalizer has the parameterized universal property for compatible pairs. -/
def CompatiblePairs : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasBinaryProducts V] [HasEqualizers V]
    {C : Type a} {K : Type k} {D : Type b}
    [Category.{c₁} C] [Category.{c₂} K] [Category.{c₃} D] [EnrichedOrdinaryCategory V C]
    [EnrichedOrdinaryCategory V K] [EnrichedOrdinaryCategory V D]
    {F : C ⥤ D} {N : K ⥤ D}
    (f : HomAction (V := V) F) (n : HomAction (V := V) N)
    (X Y : Comma F N) (W : V) (u : W ⟶ X.left ⟶[V] Y.left) (v : W ⟶ X.right ⟶[V] Y.right),
    u ≫ f.map X.left Y.left ≫ eHomWhiskerLeft V (F.obj X.left) Y.hom =
      v ≫ n.map X.right Y.right ≫ eHomWhiskerRight V X.hom (N.obj Y.right) ↔
      ∃! p : W ⟶ concreteHom f n X Y,
        p ≫ concreteModelProjection f n X Y = u ∧ p ≫ concreteCarrierProjection f n X Y = v

/-- The compatible-pair equalizers enrich the invertible-comparison subcategory of the comma. -/
def ConcreteEnrichment : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasBinaryProducts V] [HasEqualizers V]
    {C : Type a} {K : Type k} {D : Type b}
    [Category.{c₁} C] [Category.{c₂} K] [Category.{c₃} D] [EnrichedOrdinaryCategory V C]
    [EnrichedOrdinaryCategory V K] [EnrichedOrdinaryCategory V D]
    {F : C ⥤ D} {N : K ⥤ D} (f : HomAction (V := V) F) (n : HomAction (V := V) N),
    let P : ObjectProperty (Comma F N) := fun X ↦ IsIso X.hom
    ∃ e : EnrichedOrdinaryCategory V P.FullSubcategory,
      letI := e
      ∃ h : ∀ X Y : P.FullSubcategory, (X ⟶[V] Y) = concreteHom f n X.obj Y.obj,
        ∀ (X Y : P.FullSubcategory) (g : X ⟶ Y),
          (eHomEquiv V g ≫ eqToHom (h X Y) ≫ concreteModelProjection f n X.obj Y.obj =
            eHomEquiv V g.hom.left) ∧
          (eHomEquiv V g ≫ eqToHom (h X Y) ≫ concreteCarrierProjection f n X.obj Y.obj =
            eHomEquiv V g.hom.right)

set_option linter.checkUnivs false in
def LabelType : Type _ := type_of% (@Label.{a})

set_option linter.checkUnivs false
def LawvereType : Type _ := type_of% (@Lawvere.{w,v,i,a})
def CovariantType : Type _ := type_of% (@Covariant.{w,v,i,a})
def ModelType : Type _ := type_of% (@Model.{w,v,i,a})
def NerveType : Type _ := type_of% (@nerve.{w,v,i,a,k})
def RestrictionType : Type _ := type_of% (@restriction.{w,v,i,a})
def TriangleFunctorType : Type _ := type_of% (@triangleFunctor.{w,v,i,a})
def AccessibleMonadType : Type _ := type_of% (@accessibleMonad.{w,v,i,k})
def ConcreteType : Type _ := type_of% (@Concrete.{w,v,i,a,k})

def expectedLabel : LabelType.{a} := @Label.{a}
def expectedLawvere : LawvereType.{w,v,i,a} := @Lawvere.{w,v,i,a}
def expectedCovariant : CovariantType.{w,v,i,a} := @Covariant.{w,v,i,a}
def expectedModel : ModelType.{w,v,i,a} := @Model.{w,v,i,a}
def expectedNerve : NerveType.{w,v,i,a,k} := @nerve.{w,v,i,a,k}
def expectedAccessibleMonad : AccessibleMonadType.{w,v,i,k} := @accessibleMonad.{w,v,i,k}

def expectedConcrete : ConcreteType.{w,v,i,a,k} := @Concrete.{w,v,i,a,k}

end Contracts

end TopicsUA.EnrichedTheorySpec

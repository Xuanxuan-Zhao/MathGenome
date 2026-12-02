import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedChangeOfIndex
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedMonadRestriction

/-! The coend monad of a change of labels and its enriched algebras. -/

noncomputable section

namespace TopicsUA.EnrichedPresheafMonadSpec

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (uncurry)
open EnrichedNaturalHomSpec (Presheaf PointwiseOperations homObj proj)
open EnrichedChangeOfIndexSpec
open EnrichedMonadSpec (MonadData AlgebraData AlgebraOperations appHom)
open EnrichedMonadRestrictionSpec (fullSubtypeEnrichment)

universe w v i

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

section

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]

/-- The component in the base category of an underlying presheaf arrow. -/
def component {D : Type i} [EnrichedCategory V D]
    (ops : PointwiseOperations (V := V) (D := Dᵒᵖ) (C := V)) {W U : Presheaf V D}
    (f : letI := EnrichedPointwiseSpec.enrichment ops
         ForgetEnrichment.of V W ⟶ ForgetEnrichment.of V U) (a : D) :
    W.toEnrichedFunctor.obj (Opposite.op a) ⟶ U.toEnrichedFunctor.obj (Opposite.op a) :=
  letI := EnrichedPointwiseSpec.enrichment ops
  (ρ_ _).inv ≫ uncurry (ForgetEnrichment.homTo V f ≫
    EnrichedNaturalHomSpec.proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a))

variable (opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V))
  (opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V))
  (j : EnrichedFunctor V A B)

local notation "eP" => EnrichedPointwiseSpec.enrichment

/-- A restriction functor together with its object and enriched hom-object formulas. -/
structure RestrictionData where
  functor : letI := eP opsB; letI := eP opsA; EnrichedFunctor V (Presheaf V B) (Presheaf V A)
  obj_eq (M : Presheaf V B) : letI := eP opsA; letI := eP opsB;
     (functor.obj M).toEnrichedFunctor = restrict j M.toEnrichedFunctor
  map_proj (M N : Presheaf V B) (a : A) : letI := eP opsA; letI := eP opsB;
    HEq (functor.map M N ≫ EnrichedNaturalHomSpec.proj (functor.obj M).toEnrichedFunctor
      (functor.obj N).toEnrichedFunctor (Opposite.op a))
      (EnrichedNaturalHomSpec.proj M.toEnrichedFunctor N.toEnrichedFunctor (Opposite.op (j.obj a)))

/-- A presentation by the pointwise adjunction, with its induced monad. -/
structure Presentation where
  left : letI := eP opsA; letI := eP opsB; EnrichedFunctor V (Presheaf V A) (Presheaf V B)
  right : RestrictionData opsA opsB j
  formula (W : Presheaf V A) : letI := eP opsA; letI := eP opsB;
    PointwiseFormula j W.toEnrichedFunctor (left.obj W).toEnrichedFunctor
  left_map (W U : Presheaf V A) (b : B) (a : A) :
    letI := eP opsA
    letI := eP opsB
    (formula W).inclusion b a ▷ homObj W.toEnrichedFunctor U.toEnrichedFunctor ≫
      uncurry (left.map W U ≫ proj (left.obj W).toEnrichedFunctor (left.obj U).toEnrichedFunctor
        (Opposite.op b)) =
    (α_ _ _ _).hom ≫ W.toEnrichedFunctor.obj (Opposite.op a) ◁
        (β_ (b ⟶[V] j.obj a) (homObj W.toEnrichedFunctor U.toEnrichedFunctor)).hom ≫
      (α_ _ _ _).inv ≫ uncurry (proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ▷
        (b ⟶[V] j.obj a) ≫ (formula U).inclusion b a
  adjunction : letI := eP opsA; letI := eP opsB; EnrichedAdjunctionSpec.HomIsoData left right.functor
  unitCounit : letI := eP opsA; letI := eP opsB; EnrichedAdjunctionSpec.UnitCounitData left right.functor
  adj_unit (W : Presheaf V A) : letI := eP opsA; letI := eP opsB;
    unitCounit.unit.app W = eId V (left.obj W) ≫ (adjunction.homIso W (left.obj W)).hom
  adj_counit (M : Presheaf V B) : letI := eP opsA; letI := eP opsB;
    unitCounit.counit.app M = eId V (right.functor.obj M) ≫
      (adjunction.homIso (right.functor.obj M) M).inv
  monad : letI := eP opsA; MonadData V (Presheaf V A)
  functor_eq : letI := eP opsA; letI := eP opsB; monad.functor = left.comp V right.functor
  unit_eq : letI := eP opsA; letI := eP opsB; HEq monad.η unitCounit.unit
  mul_eq (W : Presheaf V A) : letI := eP opsA; letI := eP opsB;
    HEq (monad.μ.app W) (unitCounit.counit.app (left.obj W) ≫ right.functor.map _ _)

namespace Presentation

variable {opsA opsB j} (P : Presentation opsA opsB j)

/-- Pointwise equality of the monad with the domain coend. -/
theorem obj_eq (W : Presheaf V A) (a : A) : letI := eP opsA;
    (P.monad.functor.obj W).toEnrichedFunctor.obj (Opposite.op a) =
      EnrichedTensorCoendSpec.coend W.toEnrichedFunctor (kernel j (j.obj a)) := by
  letI := eP opsA
  letI := eP opsB
  rw [P.functor_eq]
  change (P.right.functor.obj (P.left.obj W)).toEnrichedFunctor.obj (Opposite.op a) = _
  rw [P.right.obj_eq]
  exact (P.formula W).obj_eq (j.obj a)

/-- The summand of the coend at the pair of labels. -/
def inclusion (W : Presheaf V A) (a b : A) : letI := eP opsA;
    W.toEnrichedFunctor.obj (Opposite.op b) ⊗ (j.obj a ⟶[V] j.obj b) ⟶
      (P.monad.functor.obj W).toEnrichedFunctor.obj (Opposite.op a) :=
  EnrichedTensorCoendSpec.ι W.toEnrichedFunctor (kernel j (j.obj a)) b ≫
    eqToHom (P.obj_eq W a).symm

/-- Inserting an identity and composing hom factors give the unit and multiplication. -/
structure MonadFormulas : Prop where
  unit (W : Presheaf V A) (a : A) : letI := eP opsA;
    component opsA (appHom P.monad.η W) a =
      (ρ_ _).inv ≫ W.toEnrichedFunctor.obj (Opposite.op a) ◁ eId V (j.obj a) ≫ P.inclusion W a a
  mul (W : Presheaf V A) (a b c : A) : letI := eP opsA;
    P.inclusion W b c ▷ (j.obj a ⟶[V] j.obj b) ≫ P.inclusion (P.monad.functor.obj W) a b ≫
      component opsA (appHom P.monad.μ W) a =
      (α_ _ _ _).hom ≫ W.toEnrichedFunctor.obj (Opposite.op c) ◁
        ((β_ _ _).hom ≫ eComp V (j.obj a) (j.obj b) (j.obj c)) ≫ P.inclusion W a c

/-- The canonical comparison sends a presheaf action to the action of the monad.
On hom-objects the compatibility equalizer includes into the restriction map. -/
structure Comparison (ops : letI := eP opsA; AlgebraOperations P.monad) where
  equivalence : letI := eP opsA; letI := eP opsB; letI := ops.enrichment
    EnrichedEquivalence V (Presheaf V B) (AlgebraData P.monad)
  carrier_eq (M : Presheaf V B) : letI := eP opsA; letI := eP opsB; letI := ops.enrichment;
    (equivalence.functor.obj M).carrier = P.right.functor.obj M
  action_summand (M : Presheaf V B) (a b : A) : letI := eP opsA; letI := eP opsB; letI := ops.enrichment;
    HEq (P.inclusion (equivalence.functor.obj M).carrier a b ≫
      component opsA (equivalence.functor.obj M).action a)
      (uncurry (M.toEnrichedFunctor.map (Opposite.op (j.obj b)) (Opposite.op (j.obj a))))
  map_proj (M N : Presheaf V B) : letI := eP opsA; letI := eP opsB; letI := ops.enrichment;
    equivalence.functor.map M N ≫
      EnrichedMonadSpec.proj (equivalence.functor.obj M) (equivalence.functor.obj N) ≫
      eqToHom (by rw [carrier_eq, carrier_eq]) = P.right.functor.map M N

end Presentation

/-- The full subcategory of presheaves whose restrictions satisfy an object property. -/
abbrev Models (R : RestrictionData opsA opsB j) (q : Presheaf V A → Prop) :=
  letI := eP opsA
  letI := eP opsB
  {M : Presheaf V B // q (R.functor.obj M)}

/-- A replete predicate on the objects of an enriched category. -/
def Replete {C : Type*} [EnrichedCategory V C] (q : C → Prop) : Prop :=
  ∀ {X Y : C}, q X → Nonempty (ForgetEnrichment.of V X ≅ ForgetEnrichment.of V Y) → q Y

/-- The inclusion of a full subcategory. -/
def includeFull {C : Type*} [EnrichedCategory V C] (q : C → Prop) :
    letI := fullSubtypeEnrichment (V := V) q
    EnrichedFunctor V (Subtype q) C := by
  letI := fullSubtypeEnrichment (V := V) q
  exact {
    obj X := X.val
    map _ _ := 𝟙 _
    map_id _ := Category.comp_id _
    map_comp X Y Z := by
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
      rfl }

variable {opsA opsB j}

/-- The canonical restriction into the full subcategory. -/
def restrictModels (R : RestrictionData opsA opsB j) (q : Presheaf V A → Prop) :
    letI := eP opsA
    letI := eP opsB
    letI := fullSubtypeEnrichment (V := V) q
    letI := fullSubtypeEnrichment (V := V) (fun M : Presheaf V B ↦ q (R.functor.obj M))
    EnrichedFunctor V (Models opsA opsB j R q) (Subtype q) := by
  letI := eP opsA
  letI := eP opsB
  letI := fullSubtypeEnrichment (V := V) q
  letI := fullSubtypeEnrichment (V := V) (fun M : Presheaf V B ↦ q (R.functor.obj M))
  exact {
    obj M := ⟨R.functor.obj M.val, M.property⟩
    map M N := R.functor.map M.val N.val
    map_id M := R.functor.map_id M.val
    map_comp M N K := R.functor.map_comp M.val N.val K.val }

/-- The restricted enriched comparison lies over restriction and acts on carrier
hom-objects by its canonical map. -/
def RestrictedComparison (P : Presentation opsA opsB j) (q : Presheaf V A → Prop) : Prop :=
  letI := eP opsA
  letI := eP opsB
  letI := fullSubtypeEnrichment (V := V) q
  letI := fullSubtypeEnrichment (V := V) (fun M : Presheaf V B ↦ q (P.right.functor.obj M))
  ∃ (L : EnrichedMonadRestrictionSpec.Lift (includeFull (V := V) q) P.monad)
    (ops : AlgebraOperations L.monad),
    letI := ops.enrichment
    ∃ e : EnrichedEquivalence V (Models opsA opsB j P.right q) (AlgebraData L.monad),
      ∃ carrier_eq : ∀ M, (e.functor.obj M).carrier = (restrictModels P.right q).obj M,
        (∀ M a b, HEq (P.inclusion (e.functor.obj M).carrier.val a b ≫
          component opsA (appHom L.comparison.inv (e.functor.obj M).carrier ≫
            (includeFull (V := V) q).forget.map (e.functor.obj M).action) a)
          (uncurry (M.val.toEnrichedFunctor.map (Opposite.op (j.obj b)) (Opposite.op (j.obj a))))) ∧
        ∀ M N, e.functor.map M N ≫ EnrichedMonadSpec.proj (e.functor.obj M) (e.functor.obj N) ≫
          eqToHom (by rw [carrier_eq, carrier_eq]) = (restrictModels P.right q).map M N

end

/-- The induced monad has the specified unit and multiplication on coend summands. -/
def Construction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
    (opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V))
    (opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V))
    (j : EnrichedFunctor V A B),
    ∃ P : Presentation opsA opsB j, P.MonadFormulas

/-- The canonical comparison with presheaves on B is an enriched equivalence. -/
def AlgebraIdentification : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
    {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
    {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
    {j : EnrichedFunctor V A B}, Function.Bijective j.obj →
    ∀ (P : Presentation opsA opsB j), P.MonadFormulas →
      letI := EnrichedPointwiseSpec.enrichment opsA
      ∃ ops : AlgebraOperations P.monad, Nonempty (P.Comparison ops)

/-- On every invariant full replete subcategory, the restricted monad has the
enriched category of presheaves whose restrictions lie in the subcategory. -/
def RestrictedIdentification : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
    {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
    {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
    {j : EnrichedFunctor V A B}, Function.Bijective j.obj →
    ∀ (P : Presentation opsA opsB j), P.MonadFormulas →
    ∀ q : Presheaf V A → Prop, (letI := EnrichedPointwiseSpec.enrichment opsA; Replete (V := V) q) →
      (letI := EnrichedPointwiseSpec.enrichment opsA; ∀ W, q W → q (P.monad.functor.obj W)) →
      RestrictedComparison P q

end TopicsUA.EnrichedPresheafMonadSpec

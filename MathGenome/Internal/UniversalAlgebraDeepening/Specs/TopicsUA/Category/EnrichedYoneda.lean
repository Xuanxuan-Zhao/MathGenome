import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedPointwise

/-! Enriched Yoneda, the tensor coend evaluation, and the canonical weighted density cocone. -/

noncomputable section

namespace TopicsUA.EnrichedYonedaSpec

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry)
open EnrichedNaturalHomSpec WeightedLimitsSpec EnrichedTensorCoendSpec

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A : Type i} [EnrichedCategory V A]

/-- Evaluation at the unit in the representable. -/
def evaluateAt (a : A) (W : EnrichedFunctor V Aᵒᵖ V) : homObj (homTo a) W ⟶
    W.obj (Opposite.op a) :=
  (λ_ _).inv ≫ eId V a ▷ _ ≫ uncurry (proj (homTo a) W (Opposite.op a))

/-- The inverse is determined by the presheaf action at each object. -/
def EvaluationIso : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] (a : A) (W : EnrichedFunctor V Aᵒᵖ V),
    ∃ e : homObj (homTo a) W ≅ W.obj (Opposite.op a),
      e.hom = evaluateAt a W ∧
      ∀ b : A, e.inv ≫ proj (homTo a) W (Opposite.op b) =
        curry ((β_ (b ⟶[V] a) (W.obj (Opposite.op a))).hom ≫
          uncurry (W.map (Opposite.op a) (Opposite.op b)))

/-- Enriched naturality in the presheaf and in the represented object.
The two actions on natural hom-objects are composition on the indicated side. -/
def EvaluationNaturality : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A]
    (ops : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)),
    (∀ (a : A) (W U : Presheaf V A),
      ops.compose (.of (homTo a)) W U ≫ evaluateAt a U.toEnrichedFunctor =
        (evaluateAt a W.toEnrichedFunctor ⊗ₘ
          proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ≫ uncurry (𝟙 _)) ∧
    (∀ (a b : A) (W : Presheaf V A) (p : (a ⟶[V] b) ⟶ homObj (homTo a) (homTo b)),
      (∀ c : A, p ≫ proj (homTo a) (homTo b) (Opposite.op c) = curry (eComp V c a b)) →
      (β_ (homObj (homTo b) W.toEnrichedFunctor) (a ⟶[V] b)).hom ≫
        (p ⊗ₘ 𝟙 _) ≫ ops.compose (.of (homTo a)) (.of (homTo b)) W ≫
          evaluateAt a W.toEnrichedFunctor =
        evaluateAt b W.toEnrichedFunctor ▷ (a ⟶[V] b) ≫
          uncurry (W.toEnrichedFunctor.map (Opposite.op b) (Opposite.op a)))

/-- The action is the coend comparison. Its inverse inserts the identity. -/
def CoendEvaluation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] (W : EnrichedFunctor V Aᵒᵖ V) (b : A),
    ∃ e : coend W (homFrom b) ≅ W.obj (Opposite.op b),
      (∀ a : A, ι W (homFrom b) a ≫ e.hom =
        uncurry (W.map (Opposite.op a) (Opposite.op b))) ∧
      e.inv = (ρ_ _).inv ≫ W.obj (Opposite.op b) ◁ eId V b ≫ ι W (homFrom b) b

/-- The coend comparison commutes with the full hom-object actions in the variable
of evaluation and in the presheaf variable. The arrows on coends have the stated
actions on every summand. -/
def CoendNaturality : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A] (W U : EnrichedFunctor V Aᵒᵖ V) (b c : A)
    (eWb : coend W (homFrom b) ≅ W.obj (Opposite.op b))
    (eWc : coend W (homFrom c) ≅ W.obj (Opposite.op c))
    (eUb : coend U (homFrom b) ≅ U.obj (Opposite.op b)),
    (∀ a : A, ι W (homFrom b) a ≫ eWb.hom = uncurry (W.map (Opposite.op a) (Opposite.op b))) →
    (∀ a : A, ι W (homFrom c) a ≫ eWc.hom = uncurry (W.map (Opposite.op a) (Opposite.op c))) →
    (∀ a : A, ι U (homFrom b) a ≫ eUb.hom = uncurry (U.map (Opposite.op a) (Opposite.op b))) →
    (∃ f : coend W (homFrom b) ⊗ (c ⟶[V] b) ⟶ coend W (homFrom c),
      (∀ a : A, ι W (homFrom b) a ▷ (c ⟶[V] b) ≫ f =
        (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁
          ((β_ (b ⟶[V] a) (c ⟶[V] b)).hom ≫ eComp V c b a) ≫ ι W (homFrom c) a) ∧
      f ≫ eWc.hom = eWb.hom ▷ (c ⟶[V] b) ≫ uncurry (W.map (Opposite.op b) (Opposite.op c))) ∧
    (∃ f : coend W (homFrom b) ⊗ homObj W U ⟶ coend U (homFrom b),
      (∀ a : A, ι W (homFrom b) a ▷ homObj W U ≫ f =
        (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁ (β_ (b ⟶[V] a) (homObj W U)).hom ≫
          (α_ _ _ _).inv ≫ uncurry (proj W U (Opposite.op a)) ▷ (b ⟶[V] a) ≫
            ι U (homFrom b) a) ∧
      f ≫ eUb.hom = eWb.hom ▷ homObj W U ≫ uncurry (proj W U (Opposite.op b)))

/-- The enriched Yoneda functor has the usual hom-object maps and is fully
faithful. Its canonical cocone at each presheaf exhibits weighted density. -/
def EmbeddingAndDensity : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
    {A : Type i} [EnrichedCategory V A]
    (ops : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)),
    letI := EnrichedPointwiseSpec.enrichment ops
    ∃ J : EnrichedFunctor V A (Presheaf V A),
      (∀ a, (J.obj a).toEnrichedFunctor = homTo a) ∧
      (∀ a b c : A, HEq (J.map a b ≫ proj (J.obj a).toEnrichedFunctor
          (J.obj b).toEnrichedFunctor (Opposite.op c)) (curry (eComp V c a b))) ∧
      (∀ a b : A, IsIso (J.map a b)) ∧
      ∀ W : Presheaf V A, ∃ c : Cocone W.toEnrichedFunctor J W, IsColimit c ∧
        ∀ a : A, ∃ e : homObj (homTo a) W.toEnrichedFunctor ≅ W.toEnrichedFunctor.obj (Opposite.op a),
          e.hom = evaluateAt a W.toEnrichedFunctor ∧ HEq (leg c (Opposite.op a)) e.inv

end TopicsUA.EnrichedYonedaSpec

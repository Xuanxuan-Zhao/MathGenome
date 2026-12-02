import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedBasics
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedYoneda
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Enriched Yoneda and weighted density for small enriched presheaves. -/

noncomputable section

namespace TopicsUA.EnrichedYoneda

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry)
open EnrichedNaturalHomSpec (IsNatural)
open WeightedLimitsSpec

open private swapLast naturality_uncurry from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend
open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

set_option backward.isDefEq.respectTransparency false

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {K A : Type i} [EnrichedCategory V K] [EnrichedCategory V A]

private abbrev action (F : EnrichedFunctor V K V) (x y : K) :
    F.obj x ⊗ (x ⟶[V] y) ⟶ F.obj y := uncurry (F.map x y)

@[reassoc]
private theorem action_id (F : EnrichedFunctor V K V) (x : K) :
    F.obj x ◁ eId V x ≫ action F x x = (ρ_ _).hom := by
  rw [← MonoidalClosed.uncurry_natural_left, F.map_id]
  exact MonoidalClosed.uncurry_curry _

@[reassoc]
private theorem action_comp (F : EnrichedFunctor V K V) (x y z : K) :
    F.obj x ◁ eComp V x y z ≫ action F x z =
      (α_ _ _ _).inv ≫ action F x y ▷ (y ⟶[V] z) ≫ action F y z := by
  rw [← MonoidalClosed.uncurry_natural_left, F.map_comp, uncurry_enriched_comp]

/-- A presheaf's covariant form on the opposite, with arbitrary base parameter. -/
private theorem extension_natural (F : EnrichedFunctor V K V) (k : K) :
    IsNatural (homFrom k) F
      (fun x ↦ curry ((β_ (k ⟶[V] x) (F.obj k)).hom ≫ action F k x)) := by
  intro x y
  rw [naturality_uncurry]
  simp only [homFrom, MonoidalClosed.uncurry_curry, comp_whiskerRight, Category.assoc]
  rw [braiding_naturality_left_assoc, action_comp]
  simp only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [braiding_tensor_left_hom_assoc, Iso.hom_inv_id_assoc]

private def unitInput {P Z : V} (u : 𝟙_ V ⟶ P) : Z ⟶ P ⊗ Z :=
  (λ_ Z).inv ≫ u ▷ Z

private theorem unitInput_swap {P B Z : V} (u : 𝟙_ V ⟶ P) :
    unitInput (Z := B) u ▷ Z ≫ (swapLast P B Z).hom =
      (β_ B Z).hom ≫ unitInput (Z := Z) u ▷ B := by
  simp only [unitInput, comp_whiskerRight, swapLast, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]
  have h : (λ_ B).inv ▷ Z ≫ (α_ (𝟙_ V) B Z).hom = (λ_ (B ⊗ Z)).inv := by monoidal
  rw [reassoc_of% h, ← leftUnitor_inv_naturality_assoc]
  congr 1
  monoidal

/-- Evaluation at the identity determines a natural family with any parameter. -/
private theorem family_eval (F : EnrichedFunctor V K V) (k x : K) {Z : V}
    (q : ∀ x, Z ⟶ (ihom (k ⟶[V] x)).obj (F.obj x))
    (hq : IsNatural (homFrom k) F q) :
    uncurry (q x) = (β_ (k ⟶[V] x) Z).hom ≫
      ((unitInput (eId V k) ≫ uncurry (q k)) ▷ (k ⟶[V] x)) ≫ action F k x := by
  have h := hq k x
  rw [naturality_uncurry] at h
  simp only [homFrom, MonoidalClosed.uncurry_curry] at h
  let u : (k ⟶[V] x) ⟶ (k ⟶[V] k) ⊗ (k ⟶[V] x) := unitInput (eId V k)
  have hid : u ≫ eComp V k k x = 𝟙 _ := by
    simpa only [u, unitInput, Category.assoc] using e_id_comp V k x
  calc
    uncurry (q x) = ((u ≫ eComp V k k x) ▷ Z) ≫ uncurry (q x) := by
      rw [hid, id_whiskerRight, Category.id_comp]
    _ = _ := by
      rw [comp_whiskerRight, Category.assoc, h, ← Category.assoc (u ▷ Z), unitInput_swap]
      simp only [Category.assoc, comp_whiskerRight]

private theorem unitInput_action (F : EnrichedFunctor V K V) (k : K) :
    unitInput (Z := F.obj k) (eId V k) ≫ (β_ (k ⟶[V] k) (F.obj k)).hom ≫ action F k k =
      𝟙 (F.obj k) := by
  rw [unitInput, Category.assoc, braiding_naturality_left_assoc, braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc, action_id, Iso.inv_hom_id]

/-- The inverse to Yoneda evaluation is the transpose of the presheaf action. -/
def extension (a : A) (W : EnrichedFunctor V Aᵒᵖ V) :
    W.obj (Opposite.op a) ⟶ NaturalHom.obj (homTo a) W :=
  NaturalHom.lift _ (extension_natural W (Opposite.op a))

@[reassoc (attr := simp)]
theorem extension_π (a b : A) (W : EnrichedFunctor V Aᵒᵖ V) :
    extension a W ≫ NaturalHom.π (homTo a) W (Opposite.op b) =
      curry ((β_ (b ⟶[V] a) (W.obj (Opposite.op a))).hom ≫
        uncurry (W.map (Opposite.op a) (Opposite.op b))) :=
  NaturalHom.lift_π _ (extension_natural W (Opposite.op a)) _

abbrev evaluateAt (a : A) (W : EnrichedFunctor V Aᵒᵖ V) :=
  EnrichedYonedaSpec.evaluateAt a W

/-- The canonical enriched Yoneda isomorphism. -/
def evaluation (a : A) (W : EnrichedFunctor V Aᵒᵖ V) :
    NaturalHom.obj (homTo a) W ≅ W.obj (Opposite.op a) where
  hom := evaluateAt a W
  inv := extension a W
  hom_inv_id := by
    apply NaturalHom.hom_ext
    rintro ⟨x⟩
    simp only [Category.assoc, extension_π, Category.id_comp]
    rw [← MonoidalClosed.uncurry_injective.eq_iff, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    change (x ⟶[V] a) ◁ evaluateAt a W ≫ _ = _
    rw [braiding_naturality_right_assoc]
    simpa only [unitInput, Category.assoc, evaluateAt, EnrichedYonedaSpec.evaluateAt,
      NaturalHom.π, EnrichedNaturalHomSpec.proj] using!
      (family_eval W (Opposite.op a) (Opposite.op x) _ (NaturalHom.naturality (homTo a) W)).symm
  inv_hom_id := by
    unfold evaluateAt EnrichedYonedaSpec.evaluateAt
    rw [← Category.assoc ((λ_ _).inv)]
    change extension a W ≫ unitInput (eId V a) ≫
      uncurry (NaturalHom.π (homTo a) W (Opposite.op a)) = 𝟙 _
    rw [unitInput, ← Category.assoc (extension a W), leftUnitor_inv_naturality_assoc,
      Category.assoc, Category.assoc, whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_natural_left, extension_π, MonoidalClosed.uncurry_curry]
    simpa only [unitInput, Category.assoc] using! unitInput_action W (Opposite.op a)

theorem evaluationIso : EnrichedYonedaSpec.EvaluationIso.{w, v, i} := by
  intro V _ _ _ A _ a W
  exact ⟨evaluation a W, rfl, fun b ↦ extension_π a b W⟩

section Coend

open EnrichedTensorCoend
open EnrichedTensorCoendSpec (presentation)

/-- Associativity for a presheaf action, with the arrows written in the original category. -/
@[reassoc]
private theorem presheaf_assoc (W : EnrichedFunctor V Aᵒᵖ V) (a b c : A) :
    action W (Opposite.op a) (Opposite.op b) ▷ (c ⟶[V] b) ≫
      action W (Opposite.op b) (Opposite.op c) =
    (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁
      ((β_ (b ⟶[V] a) (c ⟶[V] b)).hom ≫ eComp V c b a) ≫
        action W (Opposite.op a) (Opposite.op c) := by
  rw [← eComp_op_eq V (Opposite.op c) (Opposite.op b) (Opposite.op a),
    action_comp]
  exact (Iso.hom_inv_id_assoc (α_ (W.obj (Opposite.op a))
    (b ⟶[V] a) (c ⟶[V] b)) _).symm

/-- The canonical action map from the tensor coend. -/
def coendAction (W : EnrichedFunctor V Aᵒᵖ V) (b : A) :
    coend W (homFrom b) ⟶ W.obj (Opposite.op b) :=
  desc (fun a ↦ action W (Opposite.op a) (Opposite.op b)) (by
    rintro ⟨c, a⟩
    simp only [presentation, Category.assoc]
    change action W (Opposite.op a) (Opposite.op c) ▷ (b ⟶[V] c) ≫
        action W (Opposite.op c) (Opposite.op b) =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁
        ((β_ (c ⟶[V] a) (b ⟶[V] c)).hom ≫ uncurry ((homFrom b).map c a)) ≫
          action W (Opposite.op a) (Opposite.op b)
    simp only [homFrom, MonoidalClosed.uncurry_curry]
    exact presheaf_assoc W a c b)

@[reassoc (attr := simp)]
theorem ι_coendAction (W : EnrichedFunctor V Aᵒᵖ V) (b a : A) :
    ι W (homFrom b) a ≫ coendAction W b = uncurry (W.map (Opposite.op a) (Opposite.op b)) :=
  ι_desc _ _ a

/-- Insert the unit at the evaluation object into its coend summand. -/
def coendInsert (W : EnrichedFunctor V Aᵒᵖ V) (b : A) :
    W.obj (Opposite.op b) ⟶ coend W (homFrom b) :=
  (ρ_ _).inv ≫ W.obj (Opposite.op b) ◁ eId V b ≫ ι W (homFrom b) b

private theorem coendAction_insert (W : EnrichedFunctor V Aᵒᵖ V) (b : A) :
    coendInsert W b ≫ coendAction W b = 𝟙 _ := by
  unfold coendInsert
  simp only [Category.assoc, ι_coendAction]
  change (ρ_ _).inv ≫ W.obj (Opposite.op b) ◁ eId V (Opposite.op b) ≫ _ = _
  rw [action_id, Iso.inv_hom_id]

private theorem coendInsert_action (W : EnrichedFunctor V Aᵒᵖ V) (b : A) :
    coendAction W b ≫ coendInsert W b = 𝟙 _ := by
  apply EnrichedTensorCoend.hom_ext
  intro a
  simp only [ι_coendAction_assoc, Category.comp_id, coendInsert]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  have h := condition W (homFrom b) (b, a)
  simp only [presentation, Category.assoc] at h
  change action W (Opposite.op a) (Opposite.op b) ▷ (b ⟶[V] b) ≫ ι W (homFrom b) b =
    (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁
      ((β_ (b ⟶[V] a) (b ⟶[V] b)).hom ≫ uncurry ((homFrom b).map b a)) ≫
        ι W (homFrom b) a at h
  rw [h]
  simp only [presentation, homFrom, MonoidalClosed.uncurry_curry]
  rw [associator_naturality_right_assoc]
  have hid : (b ⟶[V] a) ◁ eId V b ≫ (β_ (b ⟶[V] a) (b ⟶[V] b)).hom ≫
      eComp V b b a = (ρ_ (b ⟶[V] a)).hom := by
    rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc, e_id_comp,
      Category.comp_id]
  rw [← whiskerLeft_comp_assoc, hid]
  monoidal

/-- The coend comparison and unit insertion are inverse. -/
def coendIso (W : EnrichedFunctor V Aᵒᵖ V) (b : A) :
    coend W (homFrom b) ≅ W.obj (Opposite.op b) where
  hom := coendAction W b
  inv := coendInsert W b
  hom_inv_id := coendInsert_action W b
  inv_hom_id := coendAction_insert W b

theorem coendEvaluation : EnrichedYonedaSpec.CoendEvaluation.{w, v, i} := by
  intro V _ _ _ A _ W b
  exact ⟨coendIso W b, ι_coendAction W b, rfl⟩

theorem coendNaturality : EnrichedYonedaSpec.CoendNaturality.{w, v, i} := by
  intro V _ _ _ A _ W U b c eWb eWc eUb hWb hWc hUb
  constructor
  · refine ⟨eWb.hom ▷ (c ⟶[V] b) ≫ action W (Opposite.op b) (Opposite.op c) ≫ eWc.inv, ?_, by simp⟩
    intro a
    apply (cancel_mono eWc.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hWc,
      ← comp_whiskerRight_assoc, hWb]
    exact presheaf_assoc W a b c
  · refine ⟨eWb.hom ▷ NaturalHom.obj W U ≫
      uncurry (NaturalHom.π W U (Opposite.op b)) ≫ eUb.inv, ?_, by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl⟩
    intro a
    apply (cancel_mono eUb.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hUb,
      ← comp_whiskerRight_assoc, hWb]
    have h := (naturality_uncurry (W.map (Opposite.op a) (Opposite.op b))
      (U.map (Opposite.op a) (Opposite.op b))
      (NaturalHom.π W U (Opposite.op a)) (NaturalHom.π W U (Opposite.op b))).mp
        (NaturalHom.naturality W U (Opposite.op a) (Opposite.op b))
    simpa only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc] using! h

end Coend

section Embedding

open EnrichedPointwise (eId_π eComp_π)

/-- The representable presheaf, with its action given by precomposition. -/
abbrev representable (a : A) : EnrichedPresheaf V A := StrictEnrichedFunctor.of (homTo a)

@[reassoc (attr := simp)]
private theorem representable_extension_π (a b c : A) :
    extension (V := V) a (homTo b) ≫ NaturalHom.π (homTo a) (homTo b) (Opposite.op c) =
      (homFrom (V := V) c).map a b := by
  rw [extension_π]
  change curry ((β_ (c ⟶[V] a) (a ⟶[V] b)).hom ≫
    uncurry (curry ((β_ (a ⟶[V] b) (c ⟶[V] a)).hom ≫ eComp V c a b))) =
      curry (eComp V c a b)
  rw [MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- The Yoneda embedding into the canonical equalizer enrichment. -/
def embedding : EnrichedFunctor V A (EnrichedPresheaf V A) where
  obj := representable
  map a b := extension a (homTo b)
  map_id a := by
    apply NaturalHom.hom_ext
    rintro ⟨c⟩
    simp only [Category.assoc, eId_π, representable_extension_π]
    exact (homFrom (V := V) c).map_id a
  map_comp a b c := by
    apply NaturalHom.hom_ext
    rintro ⟨d⟩
    simp only [Category.assoc, eComp_π, tensorHom_comp_tensorHom_assoc, representable_extension_π]
    exact (homFrom (V := V) d).map_comp a b c

@[reassoc (attr := simp)]
theorem embedding_map_π (a b c : A) :
    (embedding (V := V)).map a b ≫ NaturalHom.π (homTo a) (homTo b) (Opposite.op c) =
      curry (eComp V c a b) :=
  representable_extension_π a b c

theorem fullyFaithful : EnrichedFullyFaithful (embedding (V := V) (A := A)) := by
  intro a b
  exact (evaluation a (homTo b)).isIso_inv

private theorem evaluate_composition {P X Y Z T : V} (u : 𝟙_ V ⟶ P)
    (q : Z ⟶ (ihom P).obj X) (p : T ⟶ (ihom X).obj Y) :
    (λ_ (Z ⊗ T)).inv ≫ u ▷ (Z ⊗ T) ≫ uncurry ((q ⊗ₘ p) ≫ eComp V P X Y) =
      (((λ_ Z).inv ≫ u ▷ Z ≫ uncurry q) ⊗ₘ p) ≫ uncurry (𝟙 ((ihom X).obj Y)) := by
  rw [uncurry_enriched_comp q p, tensorHom_def, Category.assoc,
    MonoidalClosed.uncurry_id_eq_ev, ← MonoidalClosed.uncurry_eq]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_left_assoc]
  have h : (λ_ (Z ⊗ T)).inv ≫ (α_ (𝟙_ V) Z T).inv = (λ_ Z).inv ▷ T := by monoidal
  rw [reassoc_of% h]

private theorem evaluate_postcompose (a : A) (W U : EnrichedPresheaf V A) :
    eComp V (representable a) W U ≫ evaluateAt a U.toEnrichedFunctor =
      (evaluateAt a W.toEnrichedFunctor ⊗ₘ
        NaturalHom.π W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ≫ uncurry (𝟙 _) := by
  let x := Opposite.op a
  let q := NaturalHom.π (homTo a) W.toEnrichedFunctor x
  let p := NaturalHom.π W.toEnrichedFunctor U.toEnrichedFunctor x
  change eComp V (representable a) W U ≫ (λ_ _).inv ≫ eId V a ▷ _ ≫
      uncurry (NaturalHom.π (homTo a) U.toEnrichedFunctor x) =
    (evaluateAt a W.toEnrichedFunctor ⊗ₘ p) ≫ uncurry (𝟙 _)
  rw [leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left, eComp_π]
  change (λ_ _).inv ≫ eId V a ▷ _ ≫ uncurry
    ((q ⊗ₘ p) ≫ eComp V (a ⟶[V] a) (W.toEnrichedFunctor.obj x) (U.toEnrichedFunctor.obj x)) = _
  exact evaluate_composition (eId V a) q p

private theorem evaluate_precompose (a b : A) (W : EnrichedPresheaf V A) :
    (β_ (NaturalHom.obj (homTo b) W.toEnrichedFunctor) (a ⟶[V] b)).hom ≫
      ((embedding (V := V)).map a b ⊗ₘ 𝟙 _) ≫ eComp V (representable a) (representable b) W ≫
        evaluateAt a W.toEnrichedFunctor =
    evaluateAt b W.toEnrichedFunctor ▷ (a ⟶[V] b) ≫
      action W.toEnrichedFunctor (Opposite.op b) (Opposite.op a) := by
  rw [evaluate_postcompose, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have h : (embedding (V := V)).map a b ≫ evaluateAt a (homTo b) = 𝟙 _ :=
    (evaluation a (homTo b)).inv_hom_id
  change _ ≫ ((_ ≫ evaluateAt a (homTo b)) ⊗ₘ _) ≫ _ = _
  rw [h, id_tensorHom]
  change (β_ _ (a ⟶[V] b)).hom ≫ (a ⟶[V] b) ◁
    NaturalHom.π (homTo b) W.toEnrichedFunctor (Opposite.op a) ≫
      uncurry (𝟙 ((ihom (a ⟶[V] b)).obj (W.toEnrichedFunctor.obj (Opposite.op a)))) = _
  rw [MonoidalClosed.uncurry_id_eq_ev, ← MonoidalClosed.uncurry_eq]
  have hh := family_eval W.toEnrichedFunctor (Opposite.op b) (Opposite.op a)
    (NaturalHom.π (homTo b) W.toEnrichedFunctor) (NaturalHom.naturality _ _)
  have hh' : uncurry (NaturalHom.π (homTo b) W.toEnrichedFunctor (Opposite.op a)) =
    (β_ (a ⟶[V] b) (NaturalHom.obj (homTo b) W.toEnrichedFunctor)).hom ≫
      evaluateAt b W.toEnrichedFunctor ▷ (a ⟶[V] b) ≫
        action W.toEnrichedFunctor (Opposite.op b) (Opposite.op a) := by
    simpa only [unitInput, Category.assoc, evaluateAt, EnrichedYonedaSpec.evaluateAt,
      NaturalHom.π, EnrichedNaturalHomSpec.proj] using! hh
  rw [hh', SymmetricCategory.symmetry_assoc]

theorem evaluationNaturality : EnrichedYonedaSpec.EvaluationNaturality.{w, v, i} := by
  intro V _ _ _ A _ ops
  have hops := ops_unique ops
  subst ops
  constructor
  · intro a W U
    exact evaluate_postcompose a W U
  · intro a b W p hp
    have he : p = (embedding (V := V)).map a b := by
      apply NaturalHom.hom_ext
      rintro ⟨c⟩
      exact (hp c).trans (embedding_map_π a b c).symm
    rw [he]
    exact evaluate_precompose a b W

end Embedding

section Density

open WeightedLimits
open EnrichedTensorCoend
open EnrichedPointwise (column isColimit_of_evaluation)

/-- The inverse Yoneda evaluations are the legs of the density cocone. -/
private theorem density_natural (W : EnrichedPresheaf V A) :
    IsLegFamily W.toEnrichedFunctor (opposite embedding) W
      (fun a ↦ extension a.unop W.toEnrichedFunctor) := by
  rintro ⟨b⟩ ⟨a⟩
  apply (cancel_mono (evaluation a W.toEnrichedFunctor).hom).mp
  simp only [Category.assoc]
  change action W.toEnrichedFunctor (Opposite.op b) (Opposite.op a) ≫
      (evaluation a W.toEnrichedFunctor).inv ≫ (evaluation a W.toEnrichedFunctor).hom =
    extension b W.toEnrichedFunctor ▷ (a ⟶[V] b) ≫
      uncurry (embedding.map a b ≫
        curry ((β_ (representable b ⟶[V] W) (representable a ⟶[V] representable b)).hom ≫
          eComp V (representable a) (representable b) W)) ≫ evaluateAt a W.toEnrichedFunctor
  rw [Iso.inv_hom_id, Category.comp_id, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  let P := NaturalHom.obj (homTo b) W.toEnrichedFunctor
  let Q := NaturalHom.obj (homTo a) (homTo b : EnrichedFunctor V Aᵒᵖ V)
  let p : (a ⟶[V] b) ⟶ Q := embedding.map a b
  change _ = extension b W.toEnrichedFunctor ▷ (a ⟶[V] b) ≫
    (P ◁ p ≫ (β_ P Q).hom ≫ eComp V (representable a) (representable b) W) ≫
      evaluateAt a W.toEnrichedFunctor
  simp only [Category.assoc]
  rw [braiding_naturality_right_assoc]
  have hp : (β_ P (a ⟶[V] b)).hom ≫ p ▷ P ≫ eComp V (representable a) (representable b) W ≫
      evaluateAt a W.toEnrichedFunctor =
    evaluateAt b W.toEnrichedFunctor ▷ (a ⟶[V] b) ≫
      action W.toEnrichedFunctor (Opposite.op b) (Opposite.op a) := by
    rw [← tensorHom_id p]
    exact evaluate_precompose a b W
  rw [hp, ← comp_whiskerRight_assoc]
  change _ = ((evaluation b W.toEnrichedFunctor).inv ≫
    (evaluation b W.toEnrichedFunctor).hom) ▷ (a ⟶[V] b) ≫ _
  rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The canonical cocone exhibiting a presheaf as its self-weighted colimit. -/
def densityCocone (W : EnrichedPresheaf V A) : Cocone W.toEnrichedFunctor embedding W :=
  ofLegs (density_natural W)

@[simp]
theorem densityCocone_leg (W : EnrichedPresheaf V A) (a : A) :
    leg (densityCocone W) (Opposite.op a) = extension a W.toEnrichedFunctor :=
  ofLegs_leg _ _

private theorem functor_ext {F G : EnrichedFunctor V K V}
    (ho : F.obj = G.obj) (hm : HEq F.map G.map) : F = G := by
  cases F
  cases G
  cases ho
  cases hm
  rfl

/-- At b the Yoneda diagram, evaluated pointwise, is the covariant representable A(b,-). -/
theorem column_embedding (b : A) :
    column (embedding (V := V)) (Opposite.op b) = homFrom b := by
  refine functor_ext (F := column embedding (Opposite.op b)) (G := homFrom b) rfl ?_
  apply heq_of_eq
  funext a a'
  exact embedding_map_π a a' b

private theorem isColimit_of_coendIso {W : EnrichedFunctor V Aᵒᵖ V} {H : EnrichedFunctor V A V}
    {L : V} (c : Cocone W H L) (e : coend W H ≅ L)
    (h : ∀ d : Aᵒᵖ, uncurry (leg c d) =
      (β_ (H.obj d.unop) (W.obj d)).hom ≫ ι W H d.unop ≫ e.hom) : IsColimit c := by
  let e' := (ForgetEnrichment.equivInverse V V).mapIso e
  have hc := isUniversal_changeVertex (EnrichedTensorCoend.cocone W H) e'
    (EnrichedTensorCoend.isColimit_cocone W H)
  suffices hh : c = changeVertex (EnrichedTensorCoend.cocone W H) e'.hom by rw [hh]; exact hc
  apply family_ext
  intro d
  change leg c d = leg (changeVertex (EnrichedTensorCoend.cocone W H) e'.hom) d
  rw [changeVertex_leg, EnrichedTensorCoend.cocone_leg]
  have hleft : eHomWhiskerLeft V (ForgetEnrichment.of V (H.obj d.unop)) e'.hom =
      (ihom (H.obj d.unop)).map e.hom := by
    change (ρ_ ((ihom (H.obj d.unop)).obj (coend W H))).inv ≫ _ ◁
        (MonoidalClosed.curry' e.hom) ≫ eComp V (H.obj d.unop) (coend W H) L = _
    have hi := MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft V
      (H.obj d.unop) e.hom
    exact hi
  change leg c d = curry ((β_ (H.obj d.unop) (W.obj d)).hom ≫ ι W H d.unop) ≫
    eHomWhiskerLeft V (ForgetEnrichment.of V (H.obj d.unop)) e'.hom
  rw [hleft]
  apply MonoidalClosed.uncurry_injective
  have he := MonoidalClosed.uncurry_natural_right
    (curry ((β_ (H.obj d.unop) (W.obj d)).hom ≫ ι W H d.unop)) e.hom
  simp only [MonoidalClosed.uncurry_curry, Category.assoc] at he
  exact (h d).trans he.symm

theorem isColimit_densityCocone (W : EnrichedPresheaf V A) : IsColimit (densityCocone W) := by
  apply isColimit_of_evaluation
  rintro ⟨b⟩
  let c : Cocone W.toEnrichedFunctor (column embedding (Opposite.op b))
      (W.toEnrichedFunctor.obj (Opposite.op b)) :=
    mapCocone (NaturalHom.evaluation (Opposite.op b)) (densityCocone W)
  change IsColimit c
  have h (a : Aᵒᵖ) : uncurry (leg c a) =
    (β_ ((column embedding (Opposite.op b)).obj a.unop) (W.toEnrichedFunctor.obj a)).hom ≫
      action W.toEnrichedFunctor a (Opposite.op b) := by
    rcases a with ⟨a⟩
    dsimp only [c]
    rw [mapCocone_leg, densityCocone_leg]
    change uncurry (extension a W.toEnrichedFunctor ≫
      NaturalHom.π (homTo a) W.toEnrichedFunctor (Opposite.op b)) = _
    rw [extension_π, MonoidalClosed.uncurry_curry]
    rfl
  have universal (H : EnrichedFunctor V A V)
      (d : Cocone W.toEnrichedFunctor H (W.toEnrichedFunctor.obj (Opposite.op b)))
      (hH : H = homFrom b)
      (hd : ∀ a : Aᵒᵖ, HEq (uncurry (leg d a))
        ((β_ (b ⟶[V] a.unop) (W.toEnrichedFunctor.obj a)).hom ≫
          action W.toEnrichedFunctor a (Opposite.op b))) : IsColimit d := by
    subst H
    refine isColimit_of_coendIso d (coendIso W.toEnrichedFunctor b) ?_
    intro a
    have ha := eq_of_heq (hd a)
    refine ha.trans ?_
    exact congrArg ((β_ (b ⟶[V] a.unop) (W.toEnrichedFunctor.obj a)).hom ≫ ·)
      (ι_coendAction W.toEnrichedFunctor b a.unop).symm
  exact universal _ c (column_embedding b) (fun a ↦ heq_of_eq (h a))

theorem embeddingAndDensity : EnrichedYonedaSpec.EmbeddingAndDensity.{w, v, i} := by
  intro V _ _ _ A _ ops
  have he := ops_unique ops
  subst ops
  refine ⟨embedding, fun _ ↦ rfl, ?_, fullyFaithful, ?_⟩
  · intro a b c
    exact heq_of_eq (embedding_map_π a b c)
  · intro W
    refine ⟨densityCocone W, isColimit_densityCocone W, fun a ↦ ?_⟩
    exact ⟨evaluation a W.toEnrichedFunctor, rfl, heq_of_eq (densityCocone_leg W a)⟩

end Density

end TopicsUA.EnrichedYoneda

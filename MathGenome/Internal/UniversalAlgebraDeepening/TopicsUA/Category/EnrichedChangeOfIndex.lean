import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedChangeOfIndex
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedYoneda
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Change of index for enriched presheaves. -/

noncomputable section

namespace TopicsUA.EnrichedChangeOfIndex

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry)
open EnrichedNaturalHomSpec WeightedLimitsSpec EnrichedTensorCoendSpec
open EnrichedChangeOfIndexSpec

theorem weightedYoneda.{w, v, i} : WeightedYoneda.{w, v, i} :=
  ⟨EnrichedYoneda.coendEvaluation, EnrichedYoneda.coendNaturality,
    EnrichedYoneda.embeddingAndDensity, EnrichedYoneda.evaluationIso,
    EnrichedYoneda.evaluationNaturality⟩

universe w v i u

set_option backward.isDefEq.respectTransparency false

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A : Type i} [EnrichedCategory V A] {B : Type u} [EnrichedCategory V B]

open private naturality_uncurry swapLast from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend

section Actions

variable {D : Type*} [EnrichedCategory V D]

@[reassoc]
private theorem action_id (F : EnrichedFunctor V D V) (d : D) :
    F.obj d ◁ eId V d ≫ uncurry (F.map d d) = (ρ_ (F.obj d)).hom := by
  have h := congrArg uncurry (F.map_id d)
  rw [MonoidalClosed.uncurry_natural_left] at h
  exact h.trans (MonoidalClosed.uncurry_curry _)

@[reassoc]
private theorem action_comp (F : EnrichedFunctor V D V) (d e f : D) :
    F.obj d ◁ eComp V d e f ≫ uncurry (F.map d f) =
      (α_ _ _ _).inv ≫ uncurry (F.map d e) ▷ (e ⟶[V] f) ≫ uncurry (F.map e f) := by
  have h := congrArg uncurry (F.map_comp d e f)
  rw [MonoidalClosed.uncurry_natural_left] at h
  exact h.trans (uncurry_enriched_comp _ _)

end Actions

section Extension

variable (j : EnrichedFunctor V A B) (W : EnrichedFunctor V Aᵒᵖ V)

private abbrev columnAction (b c : B) (a : A) :
    (c ⟶[V] b) ⟶ (ihom (b ⟶[V] j.obj a)).obj (c ⟶[V] j.obj a) :=
  (homTo (V := V) (j.obj a)).map (Opposite.op b) (Opposite.op c)

private theorem columnAction_natural (b c : B) :
    IsNatural (kernel j b) (kernel j c) (columnAction j b c) := by
  intro a a'
  apply (naturality_uncurry _ _ _ _).mpr
  let H := c ⟶[V] b
  let X := b ⟶[V] j.obj a
  let m := j.map a a'
  change uncurry (m ≫ curry (eComp V b (j.obj a) (j.obj a'))) ▷ H ≫ uncurry
      (curry (eComp V (Opposite.op (j.obj a')) (Opposite.op b) (Opposite.op c))) =
    (swapLast X (a ⟶[V] a') H).hom ≫ uncurry
      (curry (eComp V (Opposite.op (j.obj a)) (Opposite.op b) (Opposite.op c))) ▷
        (a ⟶[V] a') ≫ uncurry (m ≫ curry (eComp V c (j.obj a) (j.obj a')))
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, eComp_op_eq,
    comp_whiskerRight_assoc]
  change ((X ◁ m) ▷ H) ≫ (eComp V b (j.obj a) (j.obj a') ▷ H) ≫
      (β_ (b ⟶[V] j.obj a') H).hom ≫ eComp V c b (j.obj a') =
    (swapLast X (a ⟶[V] a') H).hom ≫ ((β_ X H).hom ▷ (a ⟶[V] a')) ≫
      (eComp V c b (j.obj a) ▷ (a ⟶[V] a')) ≫ (c ⟶[V] j.obj a) ◁ m ≫
      eComp V c (j.obj a) (j.obj a')
  rw [braiding_naturality_left_assoc, ← e_assoc]
  rw [← whisker_exchange_assoc (eComp V c b (j.obj a)) m]
  have hs : (swapLast X (a ⟶[V] a') H).hom ≫ ((β_ X H).hom ▷ (a ⟶[V] a')) =
      (β_ (X ⊗ (a ⟶[V] a')) H).hom ≫ (α_ H X (a ⟶[V] a')).inv := by
    simp only [swapLast, braiding_tensor_left_hom, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hs, ← associator_inv_naturality_right_assoc, braiding_naturality_left_assoc]

private abbrev extensionObj (b : Bᵒᵖ) := coend W (kernel j b.unop)

private def extensionAction (b c : Bᵒᵖ) : extensionObj j W b ⊗ (b ⟶[V] c) ⟶ extensionObj j W c :=
  EnrichedPointwise.coendTensorMap W (columnAction j b.unop c.unop)
    (columnAction_natural j b.unop c.unop)

@[reassoc (attr := simp)]
private theorem ι_extensionAction (b c : Bᵒᵖ) (a : A) :
    ι W (kernel j b.unop) a ▷ (b ⟶[V] c) ≫ extensionAction j W b c =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁
        uncurry (columnAction j b.unop c.unop a) ≫ ι W (kernel j c.unop) a :=
  EnrichedPointwise.ι_coendTensorMap W _ _ a

private theorem extensionAction_id (b : Bᵒᵖ) :
    extensionObj j W b ◁ eId V b ≫ extensionAction j W b b = (ρ_ _).hom := by
  apply EnrichedTensorCoend.tensor_hom_ext (W := W) (H := kernel j b.unop)
  intro a
  let P := W.obj (Opposite.op a)
  let X := (kernel j b.unop).obj a
  let q := ι W (kernel j b.unop) a
  change q ▷ (𝟙_ V) ≫ extensionObj j W b ◁ eId V b ≫ _ = q ▷ (𝟙_ V) ≫ (ρ_ _).hom
  rw [← whisker_exchange_assoc, ι_extensionAction]
  change (P ⊗ X) ◁ eId V b ≫ (α_ _ _ _).hom ≫
    P ◁ uncurry (columnAction j b.unop b.unop a) ≫ q = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  rw [show X ◁ eId V b ≫ uncurry (columnAction j b.unop b.unop a) = (ρ_ X).hom from
    action_id (homTo (j.obj a)) b]
  rw [rightUnitor_naturality]
  monoidal

private theorem extensionAction_comp (b c d : Bᵒᵖ) :
    extensionObj j W b ◁ eComp V b c d ≫ extensionAction j W b d =
      (α_ _ _ _).inv ≫ extensionAction j W b c ▷ (c ⟶[V] d) ≫ extensionAction j W c d := by
  apply EnrichedTensorCoend.tensor_hom_ext (W := W) (H := kernel j b.unop)
  intro a
  let P := W.obj (Opposite.op a)
  let X := (kernel j b.unop).obj a
  let q := ι W (kernel j b.unop) a
  change (q ▷ ((b ⟶[V] c) ⊗ (c ⟶[V] d))) ≫ _ = (q ▷ _) ≫ _
  rw [← whisker_exchange_assoc, ι_extensionAction]
  change (P ⊗ X) ◁ eComp V b c d ≫ (α_ _ _ _).hom ≫
    P ◁ uncurry (columnAction j b.unop d.unop a) ≫ _ = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  rw [show X ◁ eComp V b c d ≫ uncurry (columnAction j b.unop d.unop a) =
      (α_ _ _ _).inv ≫ uncurry (columnAction j b.unop c.unop a) ▷ (c ⟶[V] d) ≫
        uncurry (columnAction j c.unop d.unop a) from action_comp (homTo (j.obj a)) b c d]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
  rw [ι_extensionAction, comp_whiskerRight_assoc, comp_whiskerRight_assoc, ι_extensionAction]
  monoidal

/-- The coends with action induced by precomposition on the target hom-objects. -/
def extension : EnrichedFunctor V Bᵒᵖ V where
  obj := extensionObj j W
  map b c := curry (extensionAction j W b c)
  map_id b := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact (extensionAction_id j W b).trans (MonoidalClosed.uncurry_curry _).symm
  map_comp b c d := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_enriched_comp, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    exact extensionAction_comp j W b c d

/-- The enriched presheaf action is the target action on each coend summand. -/
theorem extensionFormula : PointwiseFormula j W (extension j W) where
  obj_eq _ := rfl
  action b c a := by
    simp only [eqToHom_refl, Category.comp_id]
    change ι W (kernel j b) a ▷ (Opposite.op b ⟶[V] Opposite.op c) ≫
        uncurry (curry (extensionAction j W (Opposite.op b) (Opposite.op c))) =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁ uncurry (columnAction j b c a) ≫
        ι W (kernel j c) a
    rw [MonoidalClosed.uncurry_curry]
    exact ι_extensionAction j W (Opposite.op b) (Opposite.op c) a

end Extension

section TensorCalculations

variable {P P' X X' Z Z' : V}

@[reassoc]
private theorem swapLast_first (f : P ⟶ P') :
    (f ▷ X) ▷ Z ≫ (swapLast P' X Z).hom =
      (swapLast P X Z).hom ≫ (f ▷ Z) ▷ X := by
  simp only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

@[reassoc]
private theorem swapLast_middle (f : X ⟶ X') :
    (P ◁ f) ▷ Z ≫ (swapLast P X' Z).hom =
      (swapLast P X Z).hom ≫ (P ⊗ Z) ◁ f := by
  simp only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    braiding_naturality_left, whiskerLeft_comp_assoc, associator_inv_naturality_right]
  simp only [Category.assoc]

@[reassoc]
private theorem swapLast_parameter (f : Z ⟶ Z') :
    (P ⊗ X) ◁ f ≫ (swapLast P X Z').hom =
      (swapLast P X Z).hom ≫ (P ◁ f) ▷ X := by
  simp only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    braiding_naturality_right, whiskerLeft_comp_assoc, associator_inv_naturality_middle]
  simp only [Category.assoc]

/-- Moving a parameter past a pair agrees with moving it past each factor. -/
private theorem swapLast_pair (P X H Z : V) :
    (α_ P X H).hom ▷ Z ≫ (swapLast P (X ⊗ H) Z).hom =
      (swapLast (P ⊗ X) H Z).hom ≫ ((swapLast P X Z).hom ▷ H) ≫
        (α_ (P ⊗ Z) X H).hom := by
  simp only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc, braiding_tensor_left_hom,
    whiskerLeft_comp, comp_whiskerRight]
  monoidal

/-- Exchange a parameter with a pair on which the two actions compose. -/
private theorem extend_composite {P X H Y Z Q T R : V}
    (h : X ⊗ H ⟶ Y) (s : P ⊗ Z ⟶ Q) (m : Q ⊗ Y ⟶ T)
    (g : Q ⊗ X ⟶ R) (n : R ⊗ H ⟶ T)
    (hc : Q ◁ h ≫ m = (α_ Q X H).inv ≫ g ▷ H ≫ n) :
    ((α_ P X H).hom ≫ P ◁ h) ▷ Z ≫ (swapLast P Y Z).hom ≫ s ▷ Y ≫ m =
      (swapLast (P ⊗ X) H Z).hom ≫
        ((swapLast P X Z).hom ≫ s ▷ X ≫ g) ▷ H ≫ n := by
  rw [comp_whiskerRight_assoc, swapLast_middle_assoc, whisker_exchange_assoc, hc,
    associator_inv_naturality_left_assoc]
  have hs : (α_ P X H).hom ▷ Z ≫ (swapLast P (X ⊗ H) Z).hom ≫
      (α_ (P ⊗ Z) X H).inv =
      (swapLast (P ⊗ X) H Z).hom ≫ (swapLast P X Z).hom ▷ H := by
    rw [reassoc_of% swapLast_pair, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hs]
  simp only [comp_whiskerRight, Category.assoc]

end TensorCalculations

section UniversalProperty

variable (j : EnrichedFunctor V A B) (W : EnrichedFunctor V Aᵒᵖ V)
  (M : EnrichedFunctor V Bᵒᵖ V) {Z : V}

private abbrev act {D : Type*} [EnrichedCategory V D] (F : EnrichedFunctor V D V) (x y : D) :=
  uncurry (F.map x y)

private theorem extendSummand_eq (b : B) (a : A)
    (s : Z ⟶ (ihom (W.obj (Opposite.op a))).obj (M.obj (Opposite.op (j.obj a)))) :
    extendSummand (j := j) (W := W) M b a s =
      (swapLast (W.obj (Opposite.op a)) (b ⟶[V] j.obj a) Z).hom ≫
        uncurry s ▷ (b ⟶[V] j.obj a) ≫ act M (Opposite.op (j.obj a)) (Opposite.op b) := by
  simp only [extendSummand, swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]

private theorem extend_balanced (t : NaturalFamily W (restrict j M) Z) (b : B) :
    Balanced W (kernel j b) (fun a ↦ extendSummand (j := j) (W := W) M b a (t.val (Opposite.op a))) := by
  intro a c
  let A₀ := a ⟶[V] c
  let X := b ⟶[V] j.obj a
  let Y := b ⟶[V] j.obj c
  let P := W.obj (Opposite.op c)
  let P' := W.obj (Opposite.op a)
  let Q := M.obj (Opposite.op (j.obj c))
  let f := act W (Opposite.op c) (Opposite.op a)
  let g := act (restrict j M) (Opposite.op c) (Opposite.op a)
  let s := uncurry (t.val (Opposite.op c))
  let s' := uncurry (t.val (Opposite.op a))
  let m := act M (Opposite.op (j.obj c)) (Opposite.op b)
  let n := act M (Opposite.op (j.obj a)) (Opposite.op b)
  let h := (β_ A₀ X).hom ≫ act (kernel j b) a c
  have ht : f ▷ Z ≫ s' = (swapLast P A₀ Z).hom ≫ s ▷ A₀ ≫ g :=
    (naturality_uncurry _ _ _ _).mp (t.property (Opposite.op c) (Opposite.op a))
  have hh : h = (j.map a c ▷ X) ≫ eComp V (Opposite.op (j.obj c))
      (Opposite.op (j.obj a)) (Opposite.op b) := by
    change (β_ A₀ X).hom ≫ uncurry (j.map a c ≫ curry (eComp V b (j.obj a) (j.obj c))) = _
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      ← braiding_naturality_left_assoc]
    rfl
  have hc : Q ◁ h ≫ m = (α_ Q A₀ X).inv ≫ g ▷ X ≫ n := by
    rw [hh, whiskerLeft_comp_assoc, action_comp]
    change Q ◁ (j.map a c ▷ X) ≫ (α_ Q (j.obj a ⟶[V] j.obj c) X).inv ≫ _ =
      (α_ Q A₀ X).inv ≫ _ ≫ n
    rw [associator_inv_naturality_middle_assoc]
    change _ ≫ ((Q ◁ j.map a c) ▷ X) ≫
      (act M (Opposite.op (j.obj c)) (Opposite.op (j.obj a)) ▷ X) ≫ n = _
    rw [← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_natural_left]
    rfl
  simp only [extendSummand_eq]
  change (f ▷ X) ▷ Z ≫ (swapLast P' X Z).hom ≫ s' ▷ X ≫ n =
    ((α_ P A₀ X).hom ≫ P ◁ h) ▷ Z ≫ (swapLast P Y Z).hom ≫ s ▷ Y ≫ m
  rw [swapLast_first_assoc, ← comp_whiskerRight_assoc, ht]
  exact (extend_composite (P := P) (X := A₀) (H := X) (Y := Y) h s m g n hc).symm

private def extendComponent (t : NaturalFamily W (restrict j M) Z) (b : Bᵒᵖ) :
    (extension j W).obj b ⊗ Z ⟶ M.obj b :=
  EnrichedTensorCoend.tensorDesc (fun a ↦ extendSummand (j := j) (W := W) M b.unop a
    (t.val (Opposite.op a))) (extend_balanced j W M t b.unop)

@[reassoc (attr := simp)]
private theorem ι_extendComponent (t : NaturalFamily W (restrict j M) Z) (b : Bᵒᵖ) (a : A) :
    ι W (kernel j b.unop) a ▷ Z ≫ extendComponent j W M t b =
      extendSummand (j := j) (W := W) M b.unop a (t.val (Opposite.op a)) :=
  EnrichedTensorCoend.ι_tensorDesc _ _ a

private theorem extend_natural (t : NaturalFamily W (restrict j M) Z) :
    IsNatural (extension j W) M (fun b ↦ curry (extendComponent j W M t b)) := by
  intro b c
  apply (naturality_uncurry _ _ _ _).mpr
  simp only [MonoidalClosed.uncurry_curry, extension]
  apply (cancel_epi (α_ (extensionObj j W b) (b ⟶[V] c) Z).inv).mp
  apply EnrichedTensorCoend.tensor_hom_ext (W := W) (H := kernel j b.unop)
    (Z := (b ⟶[V] c) ⊗ Z)
  intro a
  simp only [associator_inv_naturality_left_assoc]
  apply (cancel_epi (α_ _ _ _).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  let P := W.obj (Opposite.op a)
  let X := b.unop ⟶[V] j.obj a
  let Y := c.unop ⟶[V] j.obj a
  let H := b ⟶[V] c
  let k := Opposite.op (j.obj a)
  let s := uncurry (t.val (Opposite.op a))
  let h := eComp V k b c
  let Q := M.obj k
  let q := ι W (kernel j b.unop) a
  change (q ▷ H) ▷ Z ≫ extensionAction j W b c ▷ Z ≫ extendComponent j W M t c =
    (q ▷ H) ▷ Z ≫ (swapLast (extensionObj j W b) H Z).hom ≫
      extendComponent j W M t b ▷ H ≫ act M b c
  rw [← comp_whiskerRight_assoc, ι_extensionAction, swapLast_first_assoc,
    ← comp_whiskerRight_assoc, ι_extendComponent, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, ι_extendComponent]
  simp only [extendSummand_eq]
  have hc : Q ◁ h ≫ act M k c =
      (α_ Q X H).inv ≫ act M k b ▷ H ≫ act M b c :=
    action_comp M k b c
  change ((α_ P X H).hom ▷ Z) ≫ (P ◁ uncurry (curry h)) ▷ Z ≫
      (swapLast P Y Z).hom ≫ s ▷ Y ≫ act M k c =
    (swapLast (P ⊗ X) H Z).hom ≫
      ((swapLast P X Z).hom ≫ s ▷ X ≫ act M k b) ▷ H ≫ act M b c
  rw [MonoidalClosed.uncurry_curry, ← comp_whiskerRight_assoc]
  exact extend_composite h s (act M k c) (act M k b) (act M b c) hc

private def extendFamily (t : NaturalFamily W (restrict j M) Z) :
    NaturalFamily (extension j W) M Z :=
  ⟨fun b ↦ curry (extendComponent j W M t b), extend_natural j W M t⟩

end UniversalProperty

section Unit

variable (j : EnrichedFunctor V A B) (W : EnrichedFunctor V Aᵒᵖ V)

private abbrev inclusion (b : B) (a : A) := ι W (kernel j b) a

private abbrev unitAt (a : A) := insertUnit (extensionFormula j W) a

private theorem unitAt_eq (a : A) :
    unitAt j W a = (ρ_ _).inv ≫ W.obj (Opposite.op a) ◁ eId V (j.obj a) ≫
      inclusion j W (j.obj a) a := by
  simp only [unitAt, insertUnit, PointwiseFormula.inclusion, eqToHom_refl,
    Category.comp_id, inclusion]

@[reassoc]
private theorem unitAt_act (a : A) (b : B) :
    unitAt j W a ▷ (b ⟶[V] j.obj a) ≫
      act (extension j W) (Opposite.op (j.obj a)) (Opposite.op b) = inclusion j W b a := by
  let P := W.obj (Opposite.op a)
  let X := b ⟶[V] j.obj a
  let K := j.obj a ⟶[V] j.obj a
  let h := eId V (j.obj a)
  let m := eComp V (Opposite.op (j.obj a)) (Opposite.op (j.obj a)) (Opposite.op b)
  rw [unitAt_eq, comp_whiskerRight_assoc, comp_whiskerRight_assoc]
  change (ρ_ P).inv ▷ X ≫ (P ◁ h) ▷ X ≫
      inclusion j W (j.obj a) a ▷ X ≫ uncurry
        (curry (extensionAction j W (Opposite.op (j.obj a)) (Opposite.op b))) = _
  rw [MonoidalClosed.uncurry_curry]
  erw [ι_extensionAction j W (Opposite.op (j.obj a)) (Opposite.op b) a]
  change (ρ_ P).inv ▷ X ≫ (P ◁ h) ▷ X ≫ (α_ P K X).hom ≫
    P ◁ uncurry (curry m) ≫ inclusion j W b a = _
  rw [MonoidalClosed.uncurry_curry, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc]
  have hu : (ρ_ P).inv ▷ X ≫ (α_ P (𝟙_ V) X).hom = P ◁ (λ_ X).inv := by monoidal
  rw [reassoc_of% hu, ← whiskerLeft_comp_assoc]
  change P ◁ ((λ_ X).inv ≫ h ▷ X ≫ m) ≫ inclusion j W b a = _
  rw [show (λ_ X).inv ≫ h ▷ X ≫ m = 𝟙 X from e_id_comp V (Opposite.op (j.obj a)) (Opposite.op b),
    whiskerLeft_id, Category.id_comp]

@[reassoc]
private theorem unitAt_natural (a c : A) :
    act W (Opposite.op c) (Opposite.op a) ≫ unitAt j W a =
      unitAt j W c ▷ (a ⟶[V] c) ≫ act (restrict j (extension j W)) (Opposite.op c) (Opposite.op a) := by
  let P := W.obj (Opposite.op c)
  let X := j.obj a ⟶[V] j.obj a
  let H := a ⟶[V] c
  let f := act W (Opposite.op c) (Opposite.op a)
  let h := eId V (j.obj a)
  change f ≫ unitAt j W a = unitAt j W c ▷ H ≫
    uncurry (j.map a c ≫ (extension j W).map (Opposite.op (j.obj c)) (Opposite.op (j.obj a)))
  rw [MonoidalClosed.uncurry_natural_left, ← whisker_exchange_assoc, unitAt_act, unitAt_eq,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  let k := (presentation W (kernel j (j.obj a))).fst (a, c)
  change (ρ_ (P ⊗ H)).inv ≫ (P ⊗ H) ◁ h ≫ k ≫ inclusion j W (j.obj a) a =
    P ◁ j.map a c ≫ inclusion j W (j.obj a) c
  erw [EnrichedTensorCoend.condition W (kernel j (j.obj a)) (a, c)]
  simp only [presentation, Category.assoc]
  change (ρ_ (P ⊗ H)).inv ≫ (P ⊗ H) ◁ h ≫ (α_ P H X).hom ≫
      P ◁ ((β_ H X).hom ≫ uncurry (j.map a c ≫ curry (eComp V (j.obj a) (j.obj a) (j.obj c)))) ≫
      inclusion j W (j.obj a) c = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, braiding_naturality_right_assoc,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have he : (λ_ H).inv ≫ h ▷ H ≫ X ◁ j.map a c ≫ eComp V (j.obj a) (j.obj a) (j.obj c) =
      j.map a c := by
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  have hbraid : (ρ_ (P ⊗ H)).inv ≫ (α_ P H (𝟙_ V)).hom ≫ P ◁ (β_ H (𝟙_ V)).hom =
      P ◁ (λ_ H).inv := by
    rw [braiding_tensorUnit_right, whiskerLeft_comp]
    monoidal
  -- The inserted unit passes the index hom-object before it composes with its image.
  erw [whiskerLeft_comp_assoc, reassoc_of% hbraid, ← whiskerLeft_comp_assoc, he]

end Unit

section Transposition

variable (j : EnrichedFunctor V A B) (W : EnrichedFunctor V Aᵒᵖ V)
  (M : EnrichedFunctor V Bᵒᵖ V) {Z : V}

private theorem restrict_natural (s : NaturalFamily (extension j W) M Z) :
    IsNatural W (restrict j M)
      (fun a ↦ curry (unitAt j W a.unop ▷ Z ≫ uncurry (s.val ((opposite j).obj a)))) := by
  intro c a
  apply (naturality_uncurry _ _ _ _).mpr
  simp only [MonoidalClosed.uncurry_curry]
  rw [← comp_whiskerRight_assoc, unitAt_natural, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc]
  have hr : IsNatural (restrict j (extension j W)) (restrict j M)
      (fun d ↦ s.val ((opposite j).obj d)) := by
    intro d e
    have hh := congrArg (fun k ↦ (Z ◁ (opposite j).map d e) ≫ k)
      (s.property ((opposite j).obj d) ((opposite j).obj e))
    simpa only [Category.assoc, braiding_naturality_right_assoc,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj] using! hh
  have hs := (naturality_uncurry _ _ _ _).mp (hr c a)
  rw [hs]
  erw [swapLast_first_assoc, comp_whiskerRight_assoc]
  rfl

private def restrictFamily (s : NaturalFamily (extension j W) M Z) :
    NaturalFamily W (restrict j M) Z :=
  ⟨_, restrict_natural j W M s⟩

@[simp]
private theorem uncurry_restrictFamily (s : NaturalFamily (extension j W) M Z) (a : Aᵒᵖ) :
    uncurry ((restrictFamily j W M s).val a) =
      unitAt j W a.unop ▷ Z ≫ uncurry (s.val ((opposite j).obj a)) :=
  MonoidalClosed.uncurry_curry _

@[simp]
private theorem uncurry_extendFamily (t : NaturalFamily W (restrict j M) Z) (b : Bᵒᵖ) :
    uncurry ((extendFamily j W M t).val b) = extendComponent j W M t b :=
  MonoidalClosed.uncurry_curry _

private theorem restrict_extend (t : NaturalFamily W (restrict j M) Z) :
    restrictFamily j W M (extendFamily j W M t) = t := by
  apply Subtype.ext
  funext a
  apply MonoidalClosed.uncurry_injective
  simp only [uncurry_restrictFamily, uncurry_extendFamily]
  let P := W.obj a
  let X := j.obj a.unop ⟶[V] j.obj a.unop
  let h := eId V (j.obj a.unop)
  let s := uncurry (t.val a)
  let k := Opposite.op (j.obj a.unop)
  change unitAt j W a.unop ▷ Z ≫ extendComponent j W M t k = s
  rw [unitAt_eq, comp_whiskerRight_assoc, comp_whiskerRight_assoc, ι_extendComponent,
    extendSummand_eq, swapLast_middle_assoc]
  have hu : ((ρ_ P).inv ▷ Z) ≫ (swapLast P (𝟙_ V) Z).hom = (ρ_ (P ⊗ Z)).inv := by
    simp only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      braiding_tensorUnit_left, whiskerLeft_comp, Category.assoc]
    monoidal
  change (ρ_ P).inv ▷ Z ≫ (swapLast P (𝟙_ V) Z).hom ≫
    (P ⊗ Z) ◁ h ≫ s ▷ X ≫ act M k k = s
  rw [reassoc_of% hu, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  change s ≫ (ρ_ (M.obj k)).inv ≫ M.obj k ◁ eId V k ≫ act M k k = s
  rw [action_id, Iso.inv_hom_id, Category.comp_id]

private theorem extend_restrict (s : NaturalFamily (extension j W) M Z) :
    extendFamily j W M (restrictFamily j W M s) = s := by
  apply Subtype.ext
  funext b
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_extendFamily]
  apply EnrichedTensorCoend.tensor_hom_ext (W := W) (H := kernel j b.unop) (Z := Z)
  intro a
  let k := Opposite.op (j.obj a)
  let X := b.unop ⟶[V] j.obj a
  have hs := (naturality_uncurry _ _ _ _).mp (s.property k b)
  rw [ι_extendComponent, extendSummand_eq, uncurry_restrictFamily, comp_whiskerRight_assoc,
     ← swapLast_first_assoc]
  change ((unitAt j W a ▷ X) ▷ Z) ≫
    ((swapLast ((extension j W).obj k) X Z).hom ≫ uncurry (s.val k) ▷ X ≫ act M k b) = _
  erw [← hs, ← comp_whiskerRight_assoc]
  erw [unitAt_act j W a b.unop]

/-- The canonical transposition, valid for any tensor parameter and target size. -/
private def familyAdjunction (Z : V) :
    NaturalFamily (extension j W) M Z ≃ NaturalFamily W (restrict j M) Z where
  toFun := restrictFamily j W M
  invFun := extendFamily j W M
  left_inv := extend_restrict j W M
  right_inv := restrict_extend j W M

theorem presheafExtension : PresheafExtension.{w, v, i, u} := by
  intro V _ _ _ A _ B _ j W
  refine ⟨extension j W, extensionFormula j W, ?_⟩
  intro M Z
  refine ⟨familyAdjunction j W M Z, ?_, ?_⟩
  · intro s a
    exact uncurry_restrictFamily j W M s (Opposite.op a)
  · intro t b a
    change (extensionFormula j W).inclusion b a ▷ Z ≫
      uncurry ((extendFamily j W M t).val (Opposite.op b)) = _
    rw [uncurry_extendFamily]
    simpa only [PointwiseFormula.inclusion, extensionFormula, eqToHom_refl, Category.comp_id]
      using ι_extendComponent j W M t (Opposite.op b) a

end Transposition

section Covariant

variable {D : Type*} [EnrichedCategory V D]

private def fromOppositePresheaf (F : EnrichedFunctor V Dᵒᵖᵒᵖ V) : EnrichedFunctor V D V where
  obj d := F.obj (Opposite.op (Opposite.op d))
  map d e := F.map (Opposite.op (Opposite.op d)) (Opposite.op (Opposite.op e))
  map_id d := F.map_id (Opposite.op (Opposite.op d))
  map_comp d e f := by
    rw [← F.map_comp]
    congr 1
    simp only [eComp_op_eq]
    change _ = (β_ (d ⟶[V] e) (e ⟶[V] f)).hom ≫ (β_ (e ⟶[V] f) (d ⟶[V] e)).hom ≫
      eComp V d e f
    rw [SymmetricCategory.symmetry_assoc]

private theorem asOppositePresheaf_from (F : EnrichedFunctor V Dᵒᵖᵒᵖ V) :
    asOppositePresheaf (fromOppositePresheaf F) = F := by
  have h : (fun d : Dᵒᵖᵒᵖ ↦ Opposite.op (Opposite.op d.unop.unop)) = id := by
    funext d
    cases d with
    | op d => cases d; rfl
  cases F
  cases h
  rfl

end Covariant

private theorem covariantOfPresheaf (h : PresheafExtension.{w, v, i, u}) :
    CovariantKanExtension.{w, v, i, u} := by
  intro V _ _ _ A _ B _ j H
  obtain ⟨F, p, hp⟩ := h (opposite j) (asOppositePresheaf H)
  refine ⟨fromOppositePresheaf F, ?_⟩
  rw [asOppositePresheaf_from]
  exact ⟨p, hp⟩

theorem covariantKanExtension : CovariantKanExtension.{w, v, i, u} :=
  covariantOfPresheaf presheafExtension

section RepresentedAdjunction

variable {C : Type*} [EnrichedCategory V C] {D : Type*} [EnrichedCategory V D]

open private comp_precomp whisker_middle from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
open private whisker_eId_left from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction

variable (R : EnrichedFunctor V D C) (L₀ : C → D)
  (T : ∀ x y, (L₀ x ⟶[V] y) ≅ (x ⟶[V] R.obj y))
  (η : ∀ x, 𝟙_ V ⟶ x ⟶[V] R.obj (L₀ x))

omit [EnrichedBase V] in
@[reassoc]
private theorem transpose_naturality_right
    (hT : ∀ x y, (T x y).hom = R.map (L₀ x) y ≫ enrichedPrecomp (η x) (R.obj y))
    (x : C) (y y' : D) :
    eComp V (L₀ x) y y' ≫ (T x y').hom =
      ((T x y).hom ⊗ₘ R.map y y') ≫ eComp V x (R.obj y) (R.obj y') := by
  rw [hT, hT, R.map_comp_assoc, comp_precomp, tensorHom_comp_whiskerRight_assoc]

private def leftMap (x x' : C) : (x ⟶[V] x') ⟶ (L₀ x ⟶[V] L₀ x') :=
  enrichedPostcomp x (η x') ≫ (T x (L₀ x')).inv

omit [EnrichedBase V] in
@[reassoc (attr := simp)]
private theorem leftMap_transpose (x x' : C) :
    leftMap R L₀ T η x x' ≫ (T x (L₀ x')).hom = enrichedPostcomp x (η x') := by
  simp only [leftMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable (hT : ∀ x y, (T x y).hom = R.map (L₀ x) y ≫ enrichedPrecomp (η x) (R.obj y))

private def leftFunctor (hη : ∀ x, η x = eId V (L₀ x) ≫ (T x (L₀ x)).hom) :
    EnrichedFunctor V C D where
  obj := L₀
  map := leftMap R L₀ T η
  map_id x := by
    apply (cancel_mono (T x (L₀ x)).hom).mp
    rw [Category.assoc, leftMap_transpose, whisker_eId_left, hη]
  map_comp x x' x'' := by
    apply (cancel_mono (T x (L₀ x'')).hom).mp
    rw [Category.assoc, leftMap_transpose, Category.assoc, transpose_naturality_right R L₀ T η hT,
      tensorHom_comp_tensorHom_assoc, leftMap_transpose, tensorHom_def'_assoc,
      whisker_middle, ← whiskerLeft_comp_assoc, Category.assoc,
      ← hT x' (L₀ x''), leftMap_transpose]
    exact eComp_eHomWhiskerLeft V (ForgetEnrichment.of V x) (ForgetEnrichment.of V x')
      (ForgetEnrichment.homOf V (η x''))

private def representedAdjunction (hη : ∀ x, η x = eId V (L₀ x) ≫ (T x (L₀ x)).hom) :
    EnrichedAdjunction (leftFunctor R L₀ T η hT hη) R where
  homIso := T
  naturality_right := transpose_naturality_right R L₀ T η hT
  naturality_left x x' y := by
    change (leftMap R L₀ T η x x' ▷ _) ≫ eComp V (L₀ x) (L₀ x') y ≫ (T x y).hom = _
    rw [hT x y, hT x' y, R.map_comp_assoc, comp_precomp, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_def'_assoc, ← comp_whiskerRight_assoc]
    simp only [Category.assoc, Category.id_comp]
    rw [← hT x (L₀ x'), leftMap_transpose, whisker_middle, ← whiskerLeft_comp_assoc]

end RepresentedAdjunction

section SmallTarget

variable {B : Type i} [EnrichedCategory V B] (j : EnrichedFunctor V A B)

private abbrev extended (W : Presheaf V A) : Presheaf V B :=
  StrictEnrichedFunctor.of (extension j W.toEnrichedFunctor)

/-- Restriction of small presheaves acts by precomposition with the enriched opposite. -/
abbrev restrictionFunctor : EnrichedFunctor V (Presheaf V B) (Presheaf V A) :=
  EnrichedPointwise.restriction (opposite j)

variable (W : EnrichedFunctor V Aᵒᵖ V) (M : EnrichedFunctor V Bᵒᵖ V)

open private proj_eq_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

private abbrev familyOfHom {D : Type i} [EnrichedCategory V D] {F G : EnrichedFunctor V D V}
    {Z : V} (f : Z ⟶ homObj F G) : NaturalFamily F G Z :=
  ⟨fun d ↦ f ≫ proj F G d, NaturalHom.naturality_of_hom f⟩

private theorem familyOfHom_injective {D : Type i} [EnrichedCategory V D]
    {F G : EnrichedFunctor V D V} {Z : V} :
    Function.Injective (familyOfHom (F := F) (G := G) (Z := Z)) := by
  intro f g h
  apply NaturalHom.hom_ext
  intro d
  exact congrArg (fun s : NaturalFamily F G Z ↦ s.val d) h

private def transposeHom : homObj (extension j W) M ⟶ homObj W (restrict j M) :=
  let s := familyOfHom (F := extension j W) (G := M) (𝟙 _)
  let t := restrictFamily j W M s
  NaturalHom.lift t.val t.property

private def untransposeHom : homObj W (restrict j M) ⟶ homObj (extension j W) M :=
  let t := familyOfHom (F := W) (G := restrict j M) (𝟙 _)
  let s := extendFamily j W M t
  NaturalHom.lift s.val s.property

private theorem uncurry_transposeHom_proj (a : Aᵒᵖ) :
    uncurry (transposeHom j W M ≫ proj W (restrict j M) a) =
      unitAt j W a.unop ▷ homObj (extension j W) M ≫
        uncurry (proj (extension j W) M ((opposite j).obj a)) := by
  rw [transposeHom, proj_eq_π, NaturalHom.lift_π, uncurry_restrictFamily]
  simp only [Category.id_comp]

private theorem transposeHom_family {Z : V} (f : Z ⟶ homObj (extension j W) M) :
    familyOfHom (F := W) (G := restrict j M) (f ≫ transposeHom j W M) =
      restrictFamily j W M (familyOfHom (F := extension j W) (G := M) f) := by
  apply Subtype.ext
  funext a
  apply MonoidalClosed.uncurry_injective
  simp only [familyOfHom, Category.assoc, uncurry_restrictFamily]
  change uncurry (f ≫ transposeHom j W M ≫ proj W (restrict j M) a) =
    unitAt j W a.unop ▷ Z ≫ uncurry (f ≫ proj (extension j W) M ((opposite j).obj a))
  rw [MonoidalClosed.uncurry_natural_left, uncurry_transposeHom_proj,
    MonoidalClosed.uncurry_natural_left, whisker_exchange_assoc]

private theorem untransposeHom_family :
    familyOfHom (F := extension j W) (G := M) (untransposeHom j W M) =
      extendFamily j W M (familyOfHom (F := W) (G := restrict j M) (𝟙 _)) := by
  apply Subtype.ext
  funext b
  simp only [familyOfHom, untransposeHom, proj_eq_π, NaturalHom.lift_π]

private def extensionHomIso : homObj (extension j W) M ≅ homObj W (restrict j M) where
  hom := transposeHom j W M
  inv := untransposeHom j W M
  inv_hom_id := by
    apply familyOfHom_injective (F := W) (G := restrict j M)
    rw [transposeHom_family, untransposeHom_family, restrict_extend]
  hom_inv_id := by
    apply familyOfHom_injective (F := extension j W) (G := M)
    apply (familyAdjunction j W M _).injective
    change restrictFamily j W M (familyOfHom (F := extension j W) (G := M)
      (transposeHom j W M ≫ untransposeHom j W M)) =
      restrictFamily j W M (familyOfHom (F := extension j W) (G := M) (𝟙 _))
    rw [← transposeHom_family, ← transposeHom_family, Category.assoc]
    have h := (show untransposeHom j W M ≫ transposeHom j W M = 𝟙 _ from by
      apply familyOfHom_injective (F := W) (G := restrict j M)
      rw [transposeHom_family, untransposeHom_family, restrict_extend])
    rw [h, Category.comp_id, Category.id_comp]

private theorem untransposeHom_summand (b : B) (a : A) :
    inclusion j W b a ▷ homObj W (restrict j M) ≫
      uncurry (untransposeHom j W M ≫ proj (extension j W) M (Opposite.op b)) =
        extendSummand (j := j) (W := W) M b a (proj W (restrict j M) (Opposite.op a)) := by
  have h := congrArg (fun t : NaturalFamily (extension j W) M (homObj W (restrict j M)) ↦
    t.val (Opposite.op b)) (untransposeHom_family j W M)
  change (untransposeHom j W M ≫ proj (extension j W) M (Opposite.op b)) = _ at h
  rw [h, uncurry_extendFamily, ι_extendComponent]
  simp only [Category.id_comp]

end SmallTarget

section SelfWhiskering

variable {P Q S Z : V}

private theorem uncurry_precomp (f : 𝟙_ V ⟶ (ihom P).obj Q) (p : Z ⟶ (ihom Q).obj S) :
    uncurry (p ≫ enrichedPrecomp f S) = MonoidalClosed.uncurry' f ▷ Z ≫ uncurry p := by
  have h : enrichedPrecomp f S = (MonoidalClosed.pre (MonoidalClosed.uncurry' f)).app S := by
    rw [← MonoidalClosed.curry'_uncurry' f]
    simp only [MonoidalClosed.uncurry'_curry']
    exact MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight (C := V)
      (MonoidalClosed.uncurry' f) S
  rw [h, MonoidalClosed.uncurry_pre_app]

private theorem uncurry_postcomp (f : 𝟙_ V ⟶ (ihom Q).obj S) (p : Z ⟶ (ihom P).obj Q) :
    uncurry (p ≫ enrichedPostcomp P f) = uncurry p ≫ MonoidalClosed.uncurry' f := by
  have h : enrichedPostcomp P f = (ihom P).map (MonoidalClosed.uncurry' f) := by
    rw [← MonoidalClosed.curry'_uncurry' f]
    simp only [MonoidalClosed.uncurry'_curry']
    exact MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft (C := V)
      P (MonoidalClosed.uncurry' f)
  rw [h, MonoidalClosed.uncurry_natural_right]

end SelfWhiskering

section SmallAdjunction

variable {B : Type i} [EnrichedCategory V B] (j : EnrichedFunctor V A B)

open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private proj_eq_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

private abbrev presheafHomIso (W : Presheaf V A) (M : Presheaf V B) :
    (extended j W ⟶[V] M) ≅ (W ⟶[V] (restrictionFunctor j).obj M) :=
  extensionHomIso j W.toEnrichedFunctor M.toEnrichedFunctor

private abbrev presheafUnit (W : Presheaf V A) :
    𝟙_ V ⟶ W ⟶[V] (restrictionFunctor j).obj (extended j W) :=
  eId V (extended j W) ≫ (presheafHomIso j W (extended j W)).hom

private theorem unit_proj (W : Presheaf V A) (a : Aᵒᵖ) :
    MonoidalClosed.uncurry' (presheafUnit j W ≫
      proj W.toEnrichedFunctor (restrict j (extension j W.toEnrichedFunctor)) a) =
      unitAt j W.toEnrichedFunctor a.unop := by
  let F := extension j W.toEnrichedFunctor
  let b := (opposite j).obj a
  unfold MonoidalClosed.uncurry'
  change (ρ_ _).inv ≫ uncurry ((eId V (extended j W) ≫
    transposeHom j W.toEnrichedFunctor F) ≫ proj W.toEnrichedFunctor (restrict j F) a) = _
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, uncurry_transposeHom_proj]
  erw [whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left]
  have h : eId V (extended j W) ≫ proj F F b = eId V (F.obj b) :=
    EnrichedPointwise.eId_π (extended j W) b
  rw [h]
  change (ρ_ _).inv ≫ unitAt j W.toEnrichedFunctor a.unop ▷ (𝟙_ V) ≫
    uncurry (MonoidalClosed.id (F.obj b)) = _
  rw [← MonoidalClosed.curry'_id (F.obj b)]
  change (ρ_ _).inv ≫ (unitAt j W.toEnrichedFunctor a.unop ▷ (𝟙_ V)) ≫
    uncurry (curry ((ρ_ (F.obj b)).hom ≫ 𝟙 _)) = _
  rw [MonoidalClosed.uncurry_curry, Category.comp_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]

private theorem presheafHomIso_hom (W : Presheaf V A) (M : Presheaf V B) :
    (presheafHomIso j W M).hom =
      (restrictionFunctor j).map (extended j W) M ≫
        enrichedPrecomp (presheafUnit j W) ((restrictionFunctor j).obj M) := by
  apply NaturalHom.hom_ext
  intro a
  apply MonoidalClosed.uncurry_injective
  rw [Category.assoc]
  let F := extension j W.toEnrichedFunctor
  let G := M.toEnrichedFunctor
  let η := presheafUnit j W
  let R := restrictionFunctor j
  let p := enrichedPrecomp (η ≫ proj W.toEnrichedFunctor (restrict j F) a)
    (G.obj ((opposite j).obj a))
  have h : enrichedPrecomp η (R.obj M) ≫ proj W.toEnrichedFunctor (restrict j G) a =
      NaturalHom.π (restrict j F) (restrict j G) a ≫ p :=
    map_precomp (NaturalHom.evaluation a) η (R.obj M)
  change uncurry (transposeHom j W.toEnrichedFunctor G ≫ proj W.toEnrichedFunctor (restrict j G) a) =
    uncurry (R.map (extended j W) M ≫ enrichedPrecomp η (R.obj M) ≫
      proj W.toEnrichedFunctor (restrict j G) a)
  rw [uncurry_transposeHom_proj, h,
    ← Category.assoc (R.map (extended j W) M) (NaturalHom.π (restrict j F) (restrict j G) a) p]
  erw [EnrichedPointwise.restriction_map_π (opposite j) (extended j W) M a]
  change _ = uncurry (NaturalHom.π F G ((opposite j).obj a) ≫ p)
  rw [uncurry_precomp, unit_proj]
  rfl

/-- Enriched left Kan extension of presheaves along the enriched opposite of the index functor. -/
abbrev extensionFunctor : EnrichedFunctor V (Presheaf V A) (Presheaf V B) :=
  leftFunctor (restrictionFunctor j) (extended j) (presheafHomIso j) (presheafUnit j)
    (presheafHomIso_hom j) (fun _ ↦ rfl)

private theorem extensionFunctor_summand (W U : Presheaf V A) (b : B) (a : A) :
    inclusion j W.toEnrichedFunctor b a ▷ homObj W.toEnrichedFunctor U.toEnrichedFunctor ≫
      uncurry ((extensionFunctor j).map W U ≫ proj (extended j W).toEnrichedFunctor
          (extended j U).toEnrichedFunctor (Opposite.op b)) =
      (swapLast (W.toEnrichedFunctor.obj (Opposite.op a)) (b ⟶[V] j.obj a)
        (homObj W.toEnrichedFunctor U.toEnrichedFunctor)).hom ≫
        uncurry (proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ▷
          (b ⟶[V] j.obj a) ≫ inclusion j U.toEnrichedFunctor b a := by
  let Z := homObj W.toEnrichedFunctor U.toEnrichedFunctor
  let M := (extended j U).toEnrichedFunctor
  let f := enrichedPostcomp W (presheafUnit j U)
  let q := inclusion j W.toEnrichedFunctor b a
  let k := Opposite.op a
  change q ▷ Z ≫ uncurry ((f ≫ untransposeHom j W.toEnrichedFunctor M) ≫
    proj (extension j W.toEnrichedFunctor) M (Opposite.op b)) = _
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ← whisker_exchange_assoc]
  erw [untransposeHom_summand]
  rw [extendSummand_eq]
  erw [swapLast_parameter_assoc,
    ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_natural_left]
  let E := NaturalHom.evaluation (V := V) (D := Aᵒᵖ) (C := V) k
  have h := map_postcomp E W (presheafUnit j U)
  change f ≫ proj W.toEnrichedFunctor (restrict j M) k =
    proj W.toEnrichedFunctor U.toEnrichedFunctor k ≫ enrichedPostcomp (W.toEnrichedFunctor.obj k)
      (presheafUnit j U ≫ proj U.toEnrichedFunctor (restrict j M) k) at h
  rw [h, uncurry_postcomp, unit_proj, comp_whiskerRight_assoc]
  erw [unitAt_act j U.toEnrichedFunctor a b]
  rfl

/-- The enriched adjunction between the coend extension and restriction. -/
def extensionAdjunction : EnrichedAdjunction (extensionFunctor j) (restrictionFunctor j) :=
  representedAdjunction (restrictionFunctor j) (extended j) (presheafHomIso j) (presheafUnit j)
    (presheafHomIso_hom j) (fun _ ↦ rfl)

/-- The coend extension on small presheaf categories is enriched left adjoint to restriction. -/
theorem presheafAdjunction : PresheafAdjunction.{w, v, i} := by
  intro V _ _ _ A B _ _ opsA opsB
  have hA := ops_unique opsA
  have hB := ops_unique opsB
  subst opsA
  subst opsB
  intro j
  let L := extensionFunctor j
  let R := restrictionFunctor j
  let adj := extensionAdjunction j
  refine ⟨L, R, fun W ↦ extensionFormula j W.toEnrichedFunctor, fun _ ↦ rfl, adj, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N a
    exact heq_of_eq (EnrichedPointwise.restriction_map_π (opposite j) M N (Opposite.op a))
  · intro W U b a
    simp only [PointwiseFormula.inclusion, eqToHom_refl, Category.comp_id]
    have h := extensionFunctor_summand j W U b a
    simp only [swapLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc] at h
    exact h
  · intro W M a
    simp only [eqToHom_refl, Category.id_comp]
    exact uncurry_transposeHom_proj j W.toEnrichedFunctor M.toEnrichedFunctor (Opposite.op a)
  · intro W M b a
    simp only [PointwiseFormula.inclusion, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact untransposeHom_summand j W.toEnrichedFunctor M.toEnrichedFunctor b a

end SmallAdjunction

end TopicsUA.EnrichedChangeOfIndex

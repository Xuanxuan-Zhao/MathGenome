import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedTensorCoend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Weighted (co)limits in the enriching base. -/

noncomputable section

namespace TopicsUA.EnrichedTensorCoend

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open WeightedLimitsSpec
open MonoidalClosed (curry uncurry)
open EnrichedNaturalHomSpec (transpose evaluate)

set_option backward.isDefEq.respectTransparency false

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]

open EnrichedTensorCoendSpec hiding coend ι limitObj Balanced

local notation "BalancedFamily" => EnrichedTensorCoendSpec.Balanced

abbrev coend : CoendType.{w, v, i} := @EnrichedTensorCoendSpec.coend

abbrev ι : InjectionType.{w, v, i} := @EnrichedTensorCoendSpec.ι

abbrev limitObj : LimitType.{w, v, i} := @EnrichedTensorCoendSpec.limitObj

section Coend

variable {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]

variable {W : EnrichedFunctor V Dᵒᵖ V} {H : EnrichedFunctor V D V}

@[reassoc]
theorem condition (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) (p : D × D) :
    (presentation W H).fst p ≫ ι W H p.1 = (presentation W H).snd p ≫ ι W H p.2 := by
  let I := presentation W H
  change I.fst p ≫ Sigma.ι I.right ((shape D).fst p) ≫ coequalizer.π I.fstSigmaMap I.sndSigmaMap =
    I.snd p ≫ Sigma.ι I.right ((shape D).snd p) ≫ coequalizer.π I.fstSigmaMap I.sndSigmaMap
  rw [← I.ι_fstSigmaMap_assoc, ← I.ι_sndSigmaMap_assoc, coequalizer.condition]

/-- Descend an ordinary balanced family. -/
def desc {Y : V} (b : ∀ d, (presentation W H).right d ⟶ Y)
    (hb : ∀ p : D × D, (presentation W H).fst p ≫ b p.1 = (presentation W H).snd p ≫ b p.2) :
    coend W H ⟶ Y := by
  let I := presentation W H
  refine coequalizer.desc (Sigma.desc b) ?_
  apply Sigma.hom_ext
  intro p
  rw [I.ι_fstSigmaMap_assoc, I.ι_sndSigmaMap_assoc,
    Sigma.ι_comp_desc, Sigma.ι_comp_desc]
  exact hb p

@[reassoc (attr := simp)]
theorem ι_desc {Y : V} (b : ∀ d, (presentation W H).right d ⟶ Y)
    (hb : ∀ p : D × D, (presentation W H).fst p ≫ b p.1 = (presentation W H).snd p ≫ b p.2)
    (d : D) : ι W H d ≫ desc b hb = b d := by
  simp only [ι, EnrichedTensorCoendSpec.ι, Category.assoc, desc, coequalizer.π_desc, Sigma.ι_comp_desc]

@[ext]
theorem hom_ext {Y : V} {f g : coend W H ⟶ Y}
    (h : ∀ d, ι W H d ≫ f = ι W H d ≫ g) : f = g := by
  apply coequalizer.hom_ext
  apply Sigma.hom_ext
  intro d
  simpa only [ι, EnrichedTensorCoendSpec.ι, Category.assoc] using h d

private theorem rightCurry_natural {X X' Z Y : V} (a : X ⟶ X') (f : X' ⊗ Z ⟶ Y) :
    transpose ((a ▷ Z) ≫ f) = a ≫ transpose f := by
  unfold transpose
  rw [← braiding_naturality_right_assoc, MonoidalClosed.curry_natural_left]

private theorem rightUncurry_natural {X X' Z Y : V} (a : X ⟶ X') (f : X' ⟶ (ihom Z).obj Y) :
    evaluate (a ≫ f) = (a ▷ Z) ≫ evaluate f := by
  unfold evaluate
  rw [MonoidalClosed.uncurry_natural_left, braiding_inv_naturality_left_assoc]

/-- A map out of a tensor of the coend is determined on the tensored summands. -/
theorem tensor_hom_ext {Z Y : V} {f g : coend W H ⊗ Z ⟶ Y}
    (h : ∀ d, (ι W H d ▷ Z) ≫ f = (ι W H d ▷ Z) ≫ g) : f = g := by
  have hc : transpose f = transpose g := hom_ext fun d ↦ by
    rw [← rightCurry_natural, h, rightCurry_natural]
  simpa only [NaturalHom.evaluate_transpose] using congrArg evaluate hc

/-- Descend a balanced family with a right tensor parameter. -/
def tensorDesc {Z Y : V} (b : ∀ d, (presentation W H).right d ⊗ Z ⟶ Y)
    (h : BalancedFamily W H b) : coend W H ⊗ Z ⟶ Y :=
  evaluate (desc (fun d ↦ transpose (b d)) fun p ↦ by
    simp only [← rightCurry_natural, h p.1 p.2])

@[reassoc (attr := simp)]
theorem ι_tensorDesc {Z Y : V} (b : ∀ d, (presentation W H).right d ⊗ Z ⟶ Y)
    (h : BalancedFamily W H b) (d : D) : (ι W H d ▷ Z) ≫ tensorDesc b h = b d := by
  rw [tensorDesc, ← rightUncurry_natural, ι_desc, NaturalHom.evaluate_transpose]

theorem tensorRepresentation : TensorRepresentation.{w, v, i} := by
  intro V _ _ D _ _ W H Z Y b
  refine ⟨fun h ↦ ⟨tensorDesc b h, ι_tensorDesc b h, ?_⟩, ?_⟩
  · intro f hf
    exact tensor_hom_ext fun d ↦ (hf d).trans (ι_tensorDesc b h d).symm
  · rintro ⟨f, hf, _⟩ c d
    rw [← hf c, ← hf d, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, condition]

/-- The coproduct coequalizer is the colimit of the diagram of all summands and relations.
This identifies each tensor coend with the single-direction colimit used for Fubini. -/
def multispanIso (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) :
    colimit (presentation W H).multispan ≅ coend W H :=
  Multicoequalizer.isoCoequalizer (presentation W H)

@[reassoc (attr := simp)]
theorem multispanIso_ι (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) (d : D) :
    colimit.ι (presentation W H).multispan (WalkingMultispan.right d) ≫
      (multispanIso W H).hom = ι W H d := by
  apply (cancel_mono (multispanIso W H).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [ι, EnrichedTensorCoendSpec.ι, multispanIso, Multicoequalizer.sigmaπ, Category.assoc] using
    (Multicoequalizer.ι_sigmaπ (presentation W H) d).symm

end Coend

section DoubleCoend

variable [EnrichedBase.{w, v, i} V]

/-- Right tensoring preserves the colimits used to form either stage of a coend. -/
theorem tensorRight_preservesColimits (Z : V) :
    PreservesColimitsOfSize.{i, i} (tensorRight Z) :=
  preservesColimits_of_natIso (tensorLeftIsoTensorRight Z)

private def balancedCocone {J : MultispanShape.{i, i}} (F : WalkingMultispan J ⥤ V) {Y : V}
    (b : ∀ x : J.R, F.obj (.right x) ⟶ Y)
    (h : ∀ p : J.L, F.map (.fst p) ≫ b (J.fst p) = F.map (.snd p) ≫ b (J.snd p)) :
    Cocone F where
  pt := Y
  ι :=
    { app := fun x ↦ match x with
        | .left p => F.map (.fst p) ≫ b (J.fst p)
        | .right d => b d
      naturality := by
        rintro (_ | _) (_ | _) (_ | _ | _)
        · change F.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
          rw [F.map_id, Category.id_comp, Category.comp_id]
        · change _ = _ ≫ 𝟙 _
          rw [Category.comp_id]
        · change _ = _ ≫ 𝟙 _
          rw [Category.comp_id]
          exact (h _).symm
        · change F.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
          rw [F.map_id, Category.id_comp, Category.comp_id] }

private theorem multispan_hom_ext {J : MultispanShape.{i, i}} (F : WalkingMultispan J ⥤ V)
    {Y : V} {f g : colimit F ⟶ Y}
    (h : ∀ x : J.R, colimit.ι F (.right x) ≫ f = colimit.ι F (.right x) ≫ g) : f = g := by
  apply colimit.hom_ext
  rintro (p | d)
  · rw [← colimit.w F (WalkingMultispan.Hom.fst p), Category.assoc, Category.assoc, h]
  · exact h d

/-- Equality on double summands suffices for equality out of an iterated coend. -/
theorem firstCoend_hom_ext {D E : Type i} (F : BalanceDiagram V D E) {Y : V}
    {f g : firstCoend F ⟶ Y} (h : ∀ d e, firstι F d e ≫ f = firstι F d e ≫ g) : f = g := by
  refine multispan_hom_ext (F ⋙ colim) fun d ↦ multispan_hom_ext (F.obj (.right d)) fun e ↦ ?_
  simpa only [firstι, Category.assoc] using h d e

private theorem firstι_balanced {D E : Type i} (F : BalanceDiagram V D E) {Y : V}
    (f : firstCoend F ⟶ Y) : DoubleBalanced F (fun d e ↦ firstι F d e ≫ f) := by
  constructor
  · intro p e
    simp only [firstι, Category.assoc]
    rw [← ι_colimMap_assoc, ← ι_colimMap_assoc]
    have fst := colimit.w_assoc (F ⋙ colim) (WalkingMultispan.Hom.fst p) f
    have snd := colimit.w_assoc (F ⋙ colim) (WalkingMultispan.Hom.snd p) f
    change colimMap (F.map (.fst p)) ≫ colimit.ι (F ⋙ colim) (.right p.1) ≫ f =
      colimit.ι (F ⋙ colim) (.left p) ≫ f at fst
    change colimMap (F.map (.snd p)) ≫ colimit.ι (F ⋙ colim) (.right p.2) ≫ f =
      colimit.ι (F ⋙ colim) (.left p) ≫ f at snd
    rw [fst, snd]
  · intro d q
    simp only [firstι, Category.assoc, colimit.w_assoc]

theorem doubleRepresentation : DoubleRepresentation.{w, v, i} := by
  intro V _ _ _ D E F Y b
  constructor
  · rintro ⟨h₁, h₂⟩
    let inner (d : D) := balancedCocone (F.obj (.right d)) (b d) (h₂ d)
    let k (d : D) : colimit (F.obj (.right d)) ⟶ Y := colimit.desc (F.obj (.right d)) (inner d)
    have hk (d : D) (e : E) : colimit.ι (F.obj (.right d)) (.right e) ≫ k d = b d e :=
      colimit.ι_desc _ _
    let outer := balancedCocone (F ⋙ colim) k (by
      intro p
      apply multispan_hom_ext (F.obj (.left p))
      intro e
      change colimit.ι (F.obj (.left p)) (.right e) ≫ colimMap (F.map (.fst p)) ≫ k p.1 =
        colimit.ι (F.obj (.left p)) (.right e) ≫ colimMap (F.map (.snd p)) ≫ k p.2
      rw [ι_colimMap_assoc, ι_colimMap_assoc, hk, hk]
      exact h₁ p e)
    let f := colimit.desc (F ⋙ colim) outer
    have hf (d : D) (e : E) : firstι F d e ≫ f = b d e := by
      dsimp only [firstι, f]
      rw [Category.assoc, colimit.ι_desc]
      exact hk d e
    exact ⟨f, hf, fun g hg ↦ firstCoend_hom_ext F fun d e ↦ (hg d e).trans (hf d e).symm⟩
  · rintro ⟨f, hf, _⟩
    rw [show b = fun d e ↦ firstι F d e ≫ f from funext fun d ↦ funext fun e ↦ (hf d e).symm]
    exact firstι_balanced F f

end DoubleCoend

theorem fubini : Fubini.{w, v, i} := by
  intro V _ _ _ D E F
  refine ⟨(colimitFlipCompColimIsoColimitCompColim F).symm, ?_⟩
  intro d e
  unfold firstι secondι
  rw [Category.assoc]
  apply colimitFlipCompColimIsoColimitCompColim_ι_ι_inv

section ClosedCalculations

variable [SymmetricCategory V] [MonoidalClosed V]

private def swapLast (P A Z : V) : (P ⊗ A) ⊗ Z ≅ (P ⊗ Z) ⊗ A :=
  α_ P A Z ≪≫ whiskerLeftIso P (β_ A Z) ≪≫ (α_ P Z A).symm

private theorem naturality_uncurry {P Q R S A Z : V}
    (f : A ⟶ (ihom P).obj Q) (g : A ⟶ (ihom R).obj S)
    (a : Z ⟶ (ihom P).obj R) (b : Z ⟶ (ihom Q).obj S) :
    (β_ Z A).hom ≫ (f ⊗ₘ b) ≫ eComp V P Q S =
      (a ⊗ₘ g) ≫ eComp V P R S ↔
    uncurry f ▷ Z ≫ uncurry b =
      (swapLast P A Z).hom ≫ uncurry a ▷ A ≫ uncurry g := by
  rw [← MonoidalClosed.uncurry_injective.eq_iff, MonoidalClosed.uncurry_natural_left,
    uncurry_enriched_comp, uncurry_enriched_comp]
  rw [← cancel_epi ((α_ P A Z).hom ≫ P ◁ (β_ A Z).hom)]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
    whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, swapLast,
    Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]

private theorem uncurry_preAction {X T A B Y : V}
    (g : A ⟶ (ihom X).obj T) (a : B ⟶ (ihom T).obj Y) :
    uncurry ((a ▷ A) ≫ (β_ ((ihom T).obj Y) A).hom ≫
      (g ▷ (ihom T).obj Y) ≫ eComp V X T Y) =
      X ◁ (β_ B A).hom ≫ (α_ X A B).inv ≫ uncurry g ▷ B ≫ uncurry a := by
  rw [braiding_naturality_left_assoc, ← tensorHom_def'_assoc,
    MonoidalClosed.uncurry_natural_left, uncurry_enriched_comp]

-- Rotate the two arguments past one another before evaluating two closed transposes.
private def rotate (P X Z : V) : (P ⊗ X) ⊗ Z ≅ X ⊗ (P ⊗ Z) :=
  whiskerRightIso (β_ P X) Z ≪≫ α_ X P Z

omit [MonoidalClosed V] in
@[reassoc]
private theorem rotate_actLeft {P A X Z Q : V} (f : P ⊗ A ⟶ Q) :
    (f ▷ X) ▷ Z ≫ (rotate Q X Z).hom =
      (rotate (P ⊗ A) X Z).hom ≫ X ◁ (f ▷ Z) := by
  simp only [rotate, Iso.trans_hom, whiskerRightIso_hom, ← comp_whiskerRight_assoc,
    braiding_naturality_left]
  monoidal

omit [MonoidalClosed V] in
private theorem swapLast_braid (P A Z : V) :
    (swapLast P A Z).hom ≫ (β_ (P ⊗ Z) A).hom =
      (β_ P A).hom ▷ Z ≫ (α_ A P Z).hom := by
  simp only [swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    braiding_tensor_left_hom, Category.assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc]

omit [MonoidalClosed V] in
@[reassoc]
private theorem rotate_actRight {P A X Z T : V} (g : X ⊗ A ⟶ T) :
    (((α_ P A X).hom ≫ P ◁ ((β_ A X).hom ≫ g)) ▷ Z) ≫ (rotate P T Z).hom =
      (rotate (P ⊗ A) X Z).hom ≫ X ◁ (swapLast P A Z).hom ≫
        X ◁ (β_ (P ⊗ Z) A).hom ≫ (α_ X A (P ⊗ Z)).inv ≫ g ▷ (P ⊗ Z) := by
  rw [← whiskerLeft_comp_assoc, swapLast_braid]
  simp only [rotate, Iso.trans_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (P ◁ g), braiding_naturality_right, comp_whiskerRight]
  simp only [braiding_tensor_left_hom, braiding_tensor_right_hom, comp_whiskerRight,
    Category.assoc]
  monoidal

end ClosedCalculations

private theorem uncurry_unit [MonoidalClosed V] {K : Type*} [EnrichedCategory V K]
    {P : V} {x y : K} (p : P ⟶ x ⟶[V] y) :
    MonoidalClosed.uncurry' (eId V y ≫ curry (p ▷ (y ⟶[V] y) ≫ eComp V x y y)) = p := by
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whisker_exchange_assoc p (eId V y), ← rightUnitor_inv_naturality_assoc]
  simp only [e_comp_id V x y, Category.comp_id]

section Colimit

variable {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
  {W : EnrichedFunctor V Dᵒᵖ V} {H : EnrichedFunctor V D V} {Z Y : V}

private def evaluateColimit (a : ∀ d : Dᵒᵖ, Z ⟶ (ihom (W.obj d)).obj ((ihom (H.obj d.unop)).obj Y))
    (d : D) : (presentation W H).right d ⊗ Z ⟶ Y :=
  (rotate (W.obj (Opposite.op d)) (H.obj d) Z).hom ≫ uncurry (uncurry (a (Opposite.op d)))

private theorem evaluateColimit_injective
    (a b : ∀ d : Dᵒᵖ, Z ⟶ (ihom (W.obj d)).obj ((ihom (H.obj d.unop)).obj Y))
    (h : ∀ d, evaluateColimit a d = evaluateColimit b d) : a = b := by
  funext d
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  exact (cancel_epi (rotate (W.obj d) (H.obj d.unop) Z).hom).mp (h d.unop)

private theorem colimit_natural_iff
    (a : ∀ d : Dᵒᵖ, Z ⟶ (ihom (W.obj d)).obj ((ihom (H.obj d.unop)).obj Y)) :
    EnrichedNaturalHomSpec.IsNatural W (sections (opposite H) Y) a ↔
      BalancedFamily W H (evaluateColimit a) := by
  have pair (c d : D) :
      ((β_ Z (c ⟶[V] d)).hom ≫ (W.map (Opposite.op d) (Opposite.op c) ⊗ₘ a (Opposite.op c)) ≫
          eComp V (W.obj (Opposite.op d)) (W.obj (Opposite.op c)) ((ihom (H.obj c)).obj Y) =
        (a (Opposite.op d) ⊗ₘ (sections (opposite H) Y).map (Opposite.op d) (Opposite.op c)) ≫
          eComp V (W.obj (Opposite.op d)) ((ihom (H.obj d)).obj Y) ((ihom (H.obj c)).obj Y)) ↔
      ((presentation W H).fst (c, d) ▷ Z) ≫ evaluateColimit a c =
        ((presentation W H).snd (c, d) ▷ Z) ≫ evaluateColimit a d := by
    rw [naturality_uncurry, ← MonoidalClosed.uncurry_injective.eq_iff]
    let P := W.obj (Opposite.op d)
    let Q := W.obj (Opposite.op c)
    let X := H.obj c
    let T := H.obj d
    let A := c ⟶[V] d
    let f : A ⟶ (ihom P).obj Q := W.map (Opposite.op d) (Opposite.op c)
    let g : A ⟶ (ihom X).obj T := H.map c d
    let a₁ : P ⊗ Z ⟶ (ihom T).obj Y := uncurry (a (Opposite.op d))
    let a₂ : Q ⊗ Z ⟶ (ihom X).obj Y := uncurry (a (Opposite.op c))
    change uncurry (uncurry f ▷ Z ≫ a₂) =
      uncurry ((swapLast P A Z).hom ≫ a₁ ▷ A ≫
        uncurry (g ≫ curry ((β_ ((ihom T).obj Y) ((ihom X).obj T)).hom ≫ eComp V X T Y))) ↔
      (uncurry f ▷ X) ▷ Z ≫ (rotate Q X Z).hom ≫ uncurry a₂ =
        ((α_ P A X).hom ≫ P ◁ ((β_ A X).hom ≫ uncurry g)) ▷ Z ≫
          (rotate P T Z).hom ≫ uncurry a₁
    simp only [MonoidalClosed.uncurry_natural_left g, MonoidalClosed.uncurry_curry,
      braiding_naturality_right_assoc]
    -- Keep the whiskered component next to the two action maps before uncurrying it.
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
    have ha : uncurry (a₁ ▷ A ≫ (β_ ((ihom T).obj Y) A).hom ≫
          g ▷ (ihom T).obj Y ≫ eComp V X T Y) =
        X ◁ (β_ (P ⊗ Z) A).hom ≫ (α_ X A (P ⊗ Z)).inv ≫
          uncurry g ▷ (P ⊗ Z) ≫ uncurry a₁ := uncurry_preAction g a₁
    rw [ha, rotate_actLeft_assoc, rotate_actRight_assoc, ← cancel_epi (rotate (P ⊗ A) X Z).hom]
  constructor
  · intro h c d
    exact (pair c d).mp (h (Opposite.op d) (Opposite.op c))
  · intro h d c
    exact (pair c.unop d.unop).mpr (h c.unop d.unop)

private theorem evaluateColimit_component {d : D} {l : V} (q : (presentation W H).right d ⟶ l)
    (h : Z ⟶ (ihom l).obj Y) :
    (rotate (W.obj (Opposite.op d)) (H.obj d) Z).hom ≫
        uncurry (uncurry (h ≫ curry
          (curry ((β_ (H.obj d) (W.obj (Opposite.op d))).hom ≫ q) ▷ (ihom l).obj Y ≫
            eComp V (H.obj d) l Y))) =
      q ▷ Z ≫ uncurry h := by
  rw [MonoidalClosed.uncurry_natural_left h, MonoidalClosed.uncurry_curry,
    ← tensorHom_def'_assoc, uncurry_enriched_comp, MonoidalClosed.uncurry_curry]
  simp only [rotate, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    comp_whiskerRight]
  rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]

private theorem ι_balanced (f : coend W H ⊗ Z ⟶ Y) :
    BalancedFamily W H (fun d ↦ ι W H d ▷ Z ≫ f) := by
  intro c d
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, condition]

/-- The canonical weighted cocone obtained by transposing the coend injections. -/
def cocone (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) :
    WeightedLimitsSpec.Cocone W H (coend W H) := by
  let a (d : Dᵒᵖ) := eId V (coend W H) ≫ curry
    (curry ((β_ (H.obj d.unop) (W.obj d)).hom ≫ ι W H d.unop) ▷ (ihom (coend W H)).obj (coend W H) ≫
      eComp V (H.obj d.unop) (coend W H) (coend W H))
  refine (StrictNatTrans.equivGraded W (sections (opposite H) (coend W H))).symm
    ⟨a, (colimit_natural_iff (W := W) (H := H) a).mpr ?_⟩
  have he (d : D) : evaluateColimit a d = ι W H d ▷ (𝟙_ V) ≫ (ρ_ (coend W H)).hom := by
    dsimp only [evaluateColimit, a]
    rw [evaluateColimit_component, MonoidalClosed.enrichedCategorySelf_id,
      MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry]
  rw [funext he]
  exact ι_balanced (ρ_ (coend W H)).hom

@[simp]
theorem cocone_leg (d : Dᵒᵖ) :
    leg (cocone W H) d =
      curry ((β_ (H.obj d.unop) (W.obj d)).hom ≫ ι W H d.unop) := by
  change MonoidalClosed.uncurry'
    (eId V (coend W H) ≫ curry
      (curry ((β_ (H.obj d.unop) (W.obj d)).hom ≫ ι W H d.unop) ▷ _ ≫
        eComp V (H.obj d.unop) (coend W H) (coend W H))) = _
  rw [uncurry_unit]

theorem isColimit_cocone (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D V) :
    WeightedLimitsSpec.IsColimit (cocone W H) := by
  apply (WeightedLimits.isWeightedColimit_iff _).mpr
  intro Y
  let k := WeightedLimits.colimitComparison (cocone W H) Y
  apply isIso_of_yoneda_map_bijective k
  intro Z
  have eval_k (f : Z ⟶ (ihom (coend W H)).obj Y) (d : D) :
      evaluateColimit (fun x ↦ (f ≫ k) ≫ NaturalHom.π W (sections (opposite H) Y) x) d =
        ι W H d ▷ Z ≫ uncurry f := by
    dsimp only [evaluateColimit, k]
    rw [Category.assoc, WeightedLimits.colimitComparison_π, cocone_leg]
    exact evaluateColimit_component (ι W H d) f
  constructor
  · intro f g h
    apply MonoidalClosed.uncurry_injective
    apply tensor_hom_ext
    intro d
    change f ≫ k = g ≫ k at h
    rw [← eval_k f d, ← eval_k g d, h]
  · intro g
    let a (d : Dᵒᵖ) := g ≫ NaturalHom.π W (sections (opposite H) Y) d
    let f := tensorDesc (evaluateColimit a) ((colimit_natural_iff (W := W) (H := H) a).mp (NaturalHom.naturality_of_hom g))
    refine ⟨curry f, NaturalHom.hom_ext ?_⟩
    have he := evaluateColimit_injective
      (fun d ↦ (curry f ≫ k) ≫ NaturalHom.π W (sections (opposite H) Y) d) a
      (fun d ↦ by rw [eval_k, MonoidalClosed.uncurry_curry, ι_tensorDesc])
    exact congrFun he

theorem coendColimit : CoendColimit.{w, v, i} := by
  intro V _ _ D _ _ W H
  exact ⟨cocone W H, isColimit_cocone W H, cocone_leg⟩

end Colimit

section LimitCalculations

variable [SymmetricCategory V]

private def swapFirst (P Y Z : V) : P ⊗ (Y ⊗ Z) ≅ Y ⊗ (P ⊗ Z) :=
  (α_ P Y Z).symm ≪≫ rotate P Y Z

private theorem swapFirst_act {P A Q Y Z : V} (f : P ⊗ A ⟶ Q) :
    f ▷ (Y ⊗ Z) ≫ (swapFirst Q Y Z).hom =
      (α_ (P ⊗ A) Y Z).inv ≫ (rotate (P ⊗ A) Y Z).hom ≫ Y ◁ (f ▷ Z) := by
  simp only [swapFirst, Iso.trans_hom, Iso.symm_hom,
    associator_inv_naturality_left_assoc, rotate_actLeft]

private theorem swapFirst_swapLast (P A Y Z : V) :
    (swapLast P A (Y ⊗ Z)).hom ≫ (swapFirst P Y Z).hom ▷ A =
      (α_ (P ⊗ A) Y Z).inv ≫ (rotate (P ⊗ A) Y Z).hom ≫
        Y ◁ (swapLast P A Z).hom ≫ (α_ Y (P ⊗ Z) A).inv := by
  let start : (P ⊗ A) ⊗ (Y ⊗ Z) ⟶ (P ⊗ Y) ⊗ (A ⊗ Z) :=
    (α_ P A (Y ⊗ Z)).hom ≫ P ◁ (α_ A Y Z).inv ≫ P ◁ ((β_ A Y).hom ▷ Z) ≫
      P ◁ (α_ Y A Z).hom ≫ (α_ P Y (A ⊗ Z)).inv
  let finish : (Y ⊗ P) ⊗ (Z ⊗ A) ⟶ (Y ⊗ (P ⊗ Z)) ⊗ A :=
    (α_ Y P (Z ⊗ A)).hom ≫ Y ◁ (α_ P Z A).inv ≫ (α_ Y (P ⊗ Z) A).inv
  calc
    _ = start ≫ (P ⊗ Y) ◁ (β_ A Z).hom ≫ (β_ P Y).hom ▷ (Z ⊗ A) ≫ finish := by
      dsimp only [start, finish]
      simp only [swapFirst, swapLast, rotate, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, braiding_tensor_right_hom, comp_whiskerRight,
        whiskerLeft_comp, Category.assoc]
      monoidal
    _ = start ≫ (β_ P Y).hom ▷ (A ⊗ Z) ≫ (Y ⊗ P) ◁ (β_ A Z).hom ≫ finish := by
      rw [whisker_exchange_assoc]
    _ = _ := by
      dsimp only [start, finish]
      simp only [swapLast, rotate, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, braiding_tensor_left_hom, comp_whiskerRight,
        whiskerLeft_comp, Category.assoc]
      monoidal

@[reassoc]
private theorem swapFirst_braid (P Y Z : V) :
    (swapFirst P Y Z).hom ≫ Y ◁ (β_ P Z).hom ≫ (α_ Y Z P).inv =
      (β_ P (Y ⊗ Z)).hom := by
  simp only [swapFirst, rotate, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensor_right_hom, Category.assoc]

end LimitCalculations

section WeightedLimitProof

variable {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]
  {U H : EnrichedFunctor V D V} {Z Y : V}

private abbrev limitSections (H : EnrichedFunctor V D V) (Y : V) : EnrichedFunctor V D V :=
  sections (doubleOpposite H) (Opposite.op Y)

private theorem limitSections_map (H : EnrichedFunctor V D V) (Y : V) (c d : D) :
    (limitSections H Y).map c d =
      H.map c d ≫ curry (eComp V Y (H.obj c) (H.obj d)) := by
  change H.map c d ≫ curry ((β_ ((ihom Y).obj (H.obj c)) ((ihom (H.obj c)).obj (H.obj d))).hom ≫
    (β_ ((ihom (H.obj c)).obj (H.obj d)) ((ihom Y).obj (H.obj c))).hom ≫
      eComp V Y (H.obj c) (H.obj d)) = _
  rw [SymmetricCategory.symmetry_assoc]

private def evaluateLimit (a : ∀ d : D, Z ⟶ (ihom (U.obj d)).obj ((ihom Y).obj (H.obj d)))
    (d : D) : Y ⊗ Z ⟶ (ihom (U.obj d)).obj (H.obj d) :=
  curry ((swapFirst (U.obj d) Y Z).hom ≫ uncurry (uncurry (a d)))

private theorem evaluateLimit_injective
    (a b : ∀ d : D, Z ⟶ (ihom (U.obj d)).obj ((ihom Y).obj (H.obj d)))
    (h : ∀ d, evaluateLimit a d = evaluateLimit b d) : a = b := by
  funext d
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  apply (cancel_epi (swapFirst (U.obj d) Y Z).hom).mp
  exact MonoidalClosed.curry_injective (h d)

private theorem limit_natural_iff
    (a : ∀ d : D, Z ⟶ (ihom (U.obj d)).obj ((ihom Y).obj (H.obj d))) :
    EnrichedNaturalHomSpec.IsNatural U (limitSections H Y) a ↔
      EnrichedNaturalHomSpec.IsNatural U H (evaluateLimit a) := by
  unfold EnrichedNaturalHomSpec.IsNatural
  refine forall_congr' fun c ↦ forall_congr' fun d ↦ ?_
  rw [naturality_uncurry (U.map c d) (H.map c d) (evaluateLimit a c) (evaluateLimit a d),
    naturality_uncurry (U.map c d) ((limitSections H Y).map c d) (a c) (a d),
    ← MonoidalClosed.uncurry_injective.eq_iff]
  rw [limitSections_map, MonoidalClosed.uncurry_natural_left (H.map c d),
    MonoidalClosed.uncurry_curry]
  let P := U.obj c
  let Q := U.obj d
  let T := H.obj c
  let R := H.obj d
  let A := c ⟶[V] d
  let f : A ⟶ (ihom P).obj Q := U.map c d
  let g : A ⟶ (ihom T).obj R := H.map c d
  let a₁ : P ⊗ Z ⟶ (ihom Y).obj T := uncurry (a c)
  let a₂ : Q ⊗ Z ⟶ (ihom Y).obj R := uncurry (a d)
  change uncurry (uncurry f ▷ Z ≫ a₂) =
    uncurry ((swapLast P A Z).hom ≫ a₁ ▷ A ≫ (ihom Y).obj T ◁ g ≫ eComp V Y T R) ↔
    uncurry f ▷ (Y ⊗ Z) ≫ uncurry (curry ((swapFirst Q Y Z).hom ≫ uncurry a₂)) =
      (swapLast P A (Y ⊗ Z)).hom ≫
        uncurry (curry ((swapFirst P Y Z).hom ≫ uncurry a₁)) ▷ A ≫ uncurry g
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    ← tensorHom_def_assoc, uncurry_enriched_comp]
  simp only [MonoidalClosed.uncurry_curry, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (uncurry f ▷ (Y ⊗ Z)), swapFirst_act,
    ← Category.assoc (swapLast P A (Y ⊗ Z)).hom, swapFirst_swapLast]
  simp only [Category.assoc, cancel_epi]

private theorem evaluateLimit_component {P l T : V} (p : l ⟶ (ihom P).obj T)
    (h : Z ⟶ (ihom Y).obj l) :
    curry ((swapFirst P Y Z).hom ≫
        uncurry (uncurry (h ≫ curry
          (curry ((β_ l P).hom ≫ uncurry p) ▷ (ihom Y).obj l ≫
            (β_ ((ihom l).obj T) ((ihom Y).obj l)).hom ≫ eComp V Y l T)))) =
      uncurry h ≫ p := by
  rw [MonoidalClosed.uncurry_natural_left h, MonoidalClosed.uncurry_curry,
    ← tensorHom_def'_assoc, braiding_naturality_assoc, MonoidalClosed.uncurry_natural_left,
    uncurry_enriched_comp, MonoidalClosed.uncurry_curry, braiding_naturality_left_assoc,
    swapFirst_braid_assoc, SymmetricCategory.symmetry_assoc,
    MonoidalClosed.curry_natural_left, MonoidalClosed.curry_uncurry]

/-- The weighted cone given by the evaluations of the natural hom equalizer. -/
def cone (U H : EnrichedFunctor V D V) :
    WeightedLimitsSpec.Cone U H (limitObj U H) := by
  let l := limitObj U H
  let a (d : D) := eId V l ≫ curry
    (curry ((β_ l (U.obj d)).hom ≫ uncurry (NaturalHom.π U H d)) ▷ (ihom l).obj l ≫
      (β_ ((ihom l).obj (H.obj d)) ((ihom l).obj l)).hom ≫ eComp V l l (H.obj d))
  refine (StrictNatTrans.equivGraded U (limitSections H l)).symm ⟨a, (limit_natural_iff a).mpr ?_⟩
  have he (d : D) : evaluateLimit a d = uncurry (eId V l) ≫ NaturalHom.π U H d :=
    evaluateLimit_component (NaturalHom.π U H d) (eId V l)
  rw [funext he]
  exact NaturalHom.naturality_of_hom (uncurry (eId V l))

@[simp]
theorem cone_leg (d : D) :
    leg (cone U H) d =
      curry ((β_ (limitObj U H) (U.obj d)).hom ≫ uncurry (NaturalHom.π U H d)) := by
  let l := limitObj U H
  let p := curry ((β_ l (U.obj d)).hom ≫ uncurry (NaturalHom.π U H d))
  change MonoidalClosed.uncurry' (eId V l ≫ curry
    (p ▷ (ihom l).obj l ≫ eComp V (Opposite.op (H.obj d)) (Opposite.op l) (Opposite.op l))) = p
  exact uncurry_unit (K := Vᵒᵖ) (x := Opposite.op (H.obj d)) (y := Opposite.op l) p

theorem isLimit_cone (U H : EnrichedFunctor V D V) : WeightedLimitsSpec.IsLimit (cone U H) := by
  apply (WeightedLimits.isWeightedLimit_iff _).mpr
  intro Y
  let k := WeightedLimits.limitComparison (cone U H) Y
  apply isIso_of_yoneda_map_bijective k
  intro Z
  have eval_k (f : Z ⟶ (ihom Y).obj (limitObj U H)) (d : D) :
      evaluateLimit (fun x ↦ (f ≫ k) ≫ NaturalHom.π U (limitSections H Y) x) d =
        uncurry f ≫ NaturalHom.π U H d := by
    dsimp only [evaluateLimit, k]
    rw [Category.assoc, WeightedLimits.limitComparison_π, cone_leg]
    exact evaluateLimit_component (NaturalHom.π U H d) f
  constructor
  · intro f g h
    apply MonoidalClosed.uncurry_injective
    apply NaturalHom.hom_ext
    intro d
    change f ≫ k = g ≫ k at h
    rw [← eval_k f d, ← eval_k g d, h]
  · intro g
    let a (d : D) := g ≫ NaturalHom.π U (limitSections H Y) d
    let f := NaturalHom.lift (F := U) (G := H) (evaluateLimit a)
      ((limit_natural_iff a).mp (NaturalHom.naturality_of_hom g))
    refine ⟨curry f, NaturalHom.hom_ext ?_⟩
    have he := evaluateLimit_injective
      (fun d ↦ (curry f ≫ k) ≫ NaturalHom.π U (limitSections H Y) d) a
      (fun d ↦ by rw [eval_k, MonoidalClosed.uncurry_curry, NaturalHom.lift_π])
    exact congrFun he

theorem weightedLimit : WeightedLimit.{w, v, i} := by
  intro V _ _ D _ _ U H
  exact ⟨cone U H, isLimit_cone U H, cone_leg⟩

end WeightedLimitProof

end TopicsUA.EnrichedTensorCoend

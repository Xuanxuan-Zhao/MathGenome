import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityExistence
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.ContinuousFunctorReflection
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.ContinuousFunctorReflection
/-! The small representable arities of a B1 presentation. -/

noncomputable section

namespace TopicsUA.WeightedArityExistence

open CategoryTheory Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry curry' uncurry')
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightedLimits
open EnrichedPointwise

universe w v i u u'

set_option backward.isDefEq.respectTransparency false

open private isUniversal_of_diagram_eq mapFamily_isUniversal_of_reference from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

open private isoOfComponents mapSections postcomp_π family_ext naturality_iff
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {J D : Type i} [EnrichedCategory V J] [EnrichedCategory V D]
  {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]

section FullyFaithful

variable (F : EnrichedFunctor V K L) (hF : ∀ x y, IsIso (F.map x y))
  {W : EnrichedFunctor V J V} {T : EnrichedFunctor V J Kᵒᵖ} {x : K}
  (c : SectionCone W T x)

include hF

private def sectionsMapIso (y : K) :
    StrictEnrichedFunctor.of (sections T y) ≅
      StrictEnrichedFunctor.of (sections (T.comp V (opposite F)) (F.obj y)) :=
  (isoOfComponents (fun j ↦ F.map (T.obj j).unop y) (mapSections F T y).naturality
    (fun _ ↦ hF _ _)).toIso

private theorem comparison_map (y : K) :
    comparison c y ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of W)
        (sectionsMapIso F hF (T := T) y).hom =
      F.map x y ≫ comparison (mapFamily F c) (F.obj y) := by
  apply NaturalHom.hom_ext
  intro j
  simp only [Category.assoc, postcomp_π]
  have h : uncurry' ((sectionsMapIso F hF (T := T) y).hom.app j) =
      F.map (T.obj j).unop y := MonoidalClosed.uncurry'_curry' _
  have hl : comparison c y ≫ NaturalHom.π W (sections T y) j = component c y j :=
    comparison_spec c y j
  have hr : comparison (mapFamily F c) (F.obj y) ≫
      NaturalHom.π W (sections (T.comp V (opposite F)) (F.obj y)) j =
      component (mapFamily F c) (F.obj y) j := comparison_spec _ _ _
  rw [h, ← Category.assoc, hl, hr, component, component,
    ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right,
    mapFamily_leg, comp_whiskerRight_assoc]
  congr 1
  rw [Category.assoc, F.map_comp, ← tensorHom_def'_assoc, whiskerRight_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc]
  rfl

private theorem universal_map_at_image (y : K) :
    IsIso (comparison c y) ↔ IsIso (comparison (mapFamily F c) (F.obj y)) := by
  let e := sectionsMapIso F hF (T := T) y
  let f := eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e.hom
  have : IsIso f := by
    change IsIso (((eHomFunctor V (EnrichedFunctorCategory V J V)).obj
      (Opposite.op (StrictEnrichedFunctor.of W))).map e.hom)
    infer_instance
  have := hF x y
  have h := comparison_map F hF c y
  change comparison c y ≫ f = _ at h
  constructor
  · intro hc
    have : IsIso (F.map x y ≫ comparison (mapFamily F c) (F.obj y)) := h ▸ inferInstanceAs (IsIso (_ ≫ f))
    exact IsIso.of_isIso_comp_left (F.map x y) _
  · intro hc
    have : IsIso (comparison c y ≫ f) := h.symm ▸ inferInstanceAs (IsIso (F.map x y ≫ _))
    exact IsIso.of_isIso_comp_right _ f

private theorem reflectsUniversal (h : IsUniversal (mapFamily F c)) :
    IsUniversal c :=
  (isUniversal_iff c).2 fun y ↦ (universal_map_at_image F hF c y).2
    ((isUniversal_iff _).1 h (F.obj y))

omit hF in
private theorem isIso_comparison_of_targetIso {U : Type*} [EnrichedCategory V U]
    {P : EnrichedFunctor V J Uᵒᵖ} {s y z : U} (b : SectionCone W P s)
    (e : ForgetEnrichment.of V y ≅ ForgetEnrichment.of V z)
    (hy : IsIso (comparison b y)) : IsIso (comparison b z) := by
  let R := representation W P
  let k := (ForgetEnrichment.equiv (V := V) (D := V)).functor
  let g : R.obj y ⟶ R.obj z := (R.forget ⋙ k).map e.hom
  let f : 𝟙_ V ⟶ y ⟶[V] z := ForgetEnrichment.homTo V e.hom
  have hg : g = (ρ_ _).inv ≫ _ ◁ f ≫ uncurry (R.map y z) := by
    change uncurry' (ForgetEnrichment.homTo V
      (ForgetEnrichment.homOf V (f ≫ R.map y z))) = _
    rw [ForgetEnrichment.homTo_homOf, MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left]
    rfl
  let a (x : U) : (s ⟶[V] x) ⟶ R.obj x := comparison b x
  have hn := (naturality_iff (F := homFrom s) (G := R) a).1
    (comparisonNat b).naturality y z
  have hf := congrArg (fun m ↦ (ρ_ (s ⟶[V] y)).inv ≫ _ ◁ f ≫ m) hn
  have hh : eHomWhiskerLeft V (ForgetEnrichment.of V s) e.hom ≫ comparison b z =
      comparison b y ≫ g := by
    rw [hg]
    change ((ρ_ _).inv ≫ _ ◁ f ≫ eComp V s y z) ≫ a z =
      a y ≫ (ρ_ _).inv ≫ _ ◁ f ≫ uncurry (R.map y z)
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    simpa only [homFrom, MonoidalClosed.uncurry_curry, Category.assoc] using! hf
  have hleft : IsIso (eHomWhiskerLeft V (ForgetEnrichment.of V s) e.hom) := by
    change IsIso (((eHomFunctor V (ForgetEnrichment V U)).obj (Opposite.op (ForgetEnrichment.of V s))).map e.hom)
    infer_instance
  have hright : IsIso g := Functor.map_isIso (R.forget ⋙ k) e.hom
  have hcomp : IsIso (eHomWhiskerLeft V (ForgetEnrichment.of V s) e.hom ≫ comparison b z) := by
    rw [hh]
    infer_instance
  exact IsIso.of_isIso_comp_left (eHomWhiskerLeft V (ForgetEnrichment.of V s) e.hom) _

private theorem preservesUniversal
    (ess : ∀ z : L, ∃ y : K, Nonempty (ForgetEnrichment.of V (F.obj y) ≅ ForgetEnrichment.of V z))
    (hc : IsUniversal c) : IsUniversal (mapFamily F c) := by
  apply (isUniversal_iff _).2
  intro z
  obtain ⟨y, ⟨e⟩⟩ := ess z
  exact isIso_comparison_of_targetIso _ e ((universal_map_at_image F hF c y).1
    ((isUniversal_iff c).1 hc y))

end FullyFaithful

section Composition

omit [EnrichedBase V] in
private theorem comp_assoc {M : Type*} [EnrichedCategory V M]
    {N : Type*} [EnrichedCategory V N]
    (F : EnrichedFunctor V K L) (G : EnrichedFunctor V L M) (H : EnrichedFunctor V M N) :
    (F.comp V G).comp V H = F.comp V (G.comp V H) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, Category.assoc]
  rfl

private theorem cocontinuous_comp {M : Type*} [EnrichedCategory V M]
    {Φ : WeightClass.{w,v,i} V} {F : EnrichedFunctor V K L} {G : EnrichedFunctor V L M}
    (hF : WeightClass.Cocontinuous Φ F) (hG : WeightClass.Cocontinuous Φ G) :
    WeightClass.Cocontinuous Φ (F.comp V G) := by
  intro A _ U hU T x c hc
  obtain ⟨c', hc', h'⟩ := hF U hU T x c hc
  obtain ⟨c'', hc'', h''⟩ := hG U hU (T.comp V (opposite F)) (F.obj x) c' hc'
  let p := mapFamily (F.comp V G) c
  have he (j : A) : leg c'' j = leg p j := by
    rw [h'' j, h' j, mapFamily_leg, Category.assoc]
    rfl
  exact ⟨p, isUniversal_of_diagram_eq (comp_assoc T (opposite F) (opposite G)) c'' p
    (fun j ↦ heq_of_eq (he j)) hc'', mapFamily_leg _ c⟩

private theorem continuous_comp {M : Type*} [EnrichedCategory V M]
    {Φ : WeightClass.{w,v,i} V} {F : EnrichedFunctor V K L} {G : EnrichedFunctor V L M}
    (hF : WeightClass.Continuous Φ F) (hG : WeightClass.Continuous Φ G) :
    WeightClass.Continuous Φ (F.comp V G) := by
  intro A _ U hU T x c hc
  obtain ⟨c', hc', h'⟩ := hF U hU T x c hc
  obtain ⟨c'', hc'', h''⟩ := hG U hU (T.comp V F) (F.obj x) c' hc'
  let p := mapCone (F.comp V G) c
  have he (j : A) : leg c'' j = leg p j := by
    rw [h'' j, h' j, mapCone_leg, Category.assoc]
    rfl
  exact ⟨p, isUniversal_of_diagram_eq (congrArg doubleOpposite (comp_assoc T F G)) c'' p
    (fun j ↦ heq_of_eq (he j)) hc'', mapCone_leg _ c⟩

end Composition

section FlatColimits

open private ι_colimitAction from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private colimitAction_ι from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

variable {Φ : WeightClass.{w,v,i} V}
  (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))

private theorem continuous_transpose
    (hH : ∀ j, WeightClass.Continuous Φ (H.obj j).toEnrichedFunctor) :
    WeightClass.Continuous Φ (transpose H) := by
  intro A _ U hU T x c hc
  let c' := mapCone (transpose H) c
  refine ⟨c', (isLimit_iff_evaluation c').2 ?_, mapCone_leg _ c⟩
  intro j
  obtain ⟨p, hp, he⟩ := hH j U hU T x c hc
  have ht : (transpose H).comp V (NaturalHom.evaluation j) = (H.obj j).toEnrichedFunctor := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro a b
    simp only [eqToHom_refl, Category.comp_id]
    exact transpose_map_π H a b j
  have hh : (T.comp V (transpose H)).comp V (NaturalHom.evaluation j) =
      T.comp V (H.obj j).toEnrichedFunctor := by rw [comp_assoc, ht]
  refine isUniversal_of_diagram_eq (congrArg doubleOpposite hh.symm) p
    (mapCone (NaturalHom.evaluation j) c') (fun a ↦ heq_of_eq ?_) hp
  change leg p a = leg (mapCone (NaturalHom.evaluation j) (mapCone (transpose H) c)) a
  rw [he a, mapCone_leg, mapCone_leg, Category.assoc]
  change _ = _ ≫ ((transpose H).map x (T.obj a) ≫
    NaturalHom.π (column H x) (column H (T.obj a)) j)
  rw [transpose_map_π]

private theorem colimitFunctor_eq (W : EnrichedFunctor V Jᵒᵖ V) :
    colimitFunctor W H = (transpose H).comp V (WeightClass.colimitOperation W) := by
  refine EnrichedFunctor.ext V (F := colimitFunctor W H)
    (G := (transpose H).comp V (WeightClass.colimitOperation W)) (fun _ ↦ rfl) ?_
  intro d e
  simp only [eqToHom_refl, Category.comp_id]
  apply MonoidalClosed.uncurry_injective
  apply EnrichedTensorCoend.tensor_hom_ext
  intro j
  change _ ≫ uncurry (curry _) = _ ≫
    uncurry ((transpose H).map d e ≫ (WeightClass.colimitOperation W).map _ _)
  rw [MonoidalClosed.uncurry_curry, ι_colimitAction, MonoidalClosed.uncurry_natural_left]
  change _ = (EnrichedTensorCoend.ι W (column H d) j ▷ (d ⟶[V] e)) ≫
    EnrichedTensorCoend.coend W (column H d) ◁ (transpose H).map d e ≫ _
  rw [← whisker_exchange_assoc]
  change _ = _ ≫ (EnrichedTensorCoend.ι W (column H d) j ▷
    (((transpose H).obj d) ⟶[V] ((transpose H).obj e))) ≫ uncurry (curry _)
  rw [MonoidalClosed.uncurry_curry]
  have h := colimitAction_ι W ((transpose H).obj d) ((transpose H).obj e) j
  change (EnrichedTensorCoend.ι W (column H d) j ▷ _) ≫ _ =
    (α_ _ _ _).hom ≫ W.obj (Opposite.op j) ◁
      uncurry (NaturalHom.π (column H d) (column H e) j) ≫
      EnrichedTensorCoend.ι W (column H e) j at h
  change _ = (EnrichedTensorCoendSpec.presentation W (column H d)).right j ◁ (transpose H).map d e ≫
    (EnrichedTensorCoend.ι W (column H d) j ▷ NaturalHom.obj (column H d) (column H e)) ≫ _
  rw [h]
  change _ = (W.obj (Opposite.op j) ⊗ (column H d).obj j) ◁ (transpose H).map d e ≫ _
  let Z := NaturalHom.obj (column H d) (column H e)
  let m : (d ⟶[V] e) ⟶ Z := (transpose H).map d e
  change _ = (W.obj (Opposite.op j) ⊗ (column H d).obj j) ◁ m ≫
    (α_ _ _ Z).hom ≫ _ ≫ _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  have hm : m ≫ NaturalHom.π (column H d) (column H e) j =
      (H.obj j).toEnrichedFunctor.map d e := transpose_map_π H d e j
  rw [hm]
  rfl

private theorem continuous_colimitFunctor (W : EnrichedFunctor V Jᵒᵖ V)
    (hW : WeightClass.Flat Φ W)
    (hH : ∀ j, WeightClass.Continuous Φ (H.obj j).toEnrichedFunctor) :
    WeightClass.Continuous Φ (colimitFunctor W H) := by
  rw [colimitFunctor_eq]
  exact continuous_comp (continuous_transpose H hH) ((WeightClass.presheafFlat_iff W Φ).1 hW)

end FlatColimits


section Equivalences

omit [EnrichedBase V] in
private theorem strictIso_map_iff {F G : EnrichedFunctor V K L}
    (e : StrictNatIso F G) (x y : K) : IsIso (F.map x y) ↔ IsIso (G.map x y) := by
  let X := ForgetEnrichment.of V (F.obj x)
  let Y := ForgetEnrichment.of V (G.obj y)
  let ex := e.forget.app (ForgetEnrichment.of V x)
  let ey := e.forget.app (ForgetEnrichment.of V y)
  let p := eHomWhiskerLeft V X ey.hom
  let q := eHomWhiskerRight V ex.hom Y
  have hp : IsIso p := by
    change IsIso (((eHomFunctor V (ForgetEnrichment V L)).obj (Opposite.op X)).map ey.hom)
    infer_instance
  have hq : IsIso q := by
    change IsIso (((eHomFunctor V (ForgetEnrichment V L)).flip.obj Y).map ex.hom.op)
    infer_instance
  have h : F.map x y ≫ p = G.map x y ≫ q := e.hom.naturality x y
  constructor
  · intro hF
    have : IsIso (G.map x y ≫ q) := h ▸ inferInstanceAs (IsIso (F.map x y ≫ p))
    exact IsIso.of_isIso_comp_right _ q
  · intro hG
    have : IsIso (F.map x y ≫ p) := h.symm ▸ inferInstanceAs (IsIso (G.map x y ≫ q))
    exact IsIso.of_isIso_comp_right _ p

omit [MonoidalCategory V] [EnrichedBase V] in
private theorem isIso_of_two_composites {X Y Z S : V}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ S)
    [IsIso (f ≫ g)] [IsIso (g ≫ h)] : IsIso f := by
  have hg : Mono g := mono_of_mono g h
  refine ⟨⟨g ≫ inv (f ≫ g), ?_, ?_⟩⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · apply (cancel_mono g).1
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem equivalence_functor_map_iso (e : EnrichedEquivalence V K L) (x y : K) :
    IsIso (e.functor.map x y) := by
  have hu : ∀ x y, IsIso ((e.functor.comp V e.inverse).map x y) :=
    fun x y ↦ (strictIso_map_iff e.unitIso x y).1 (inferInstanceAs (IsIso (𝟙 _)))
  have hc : ∀ x y, IsIso ((e.inverse.comp V e.functor).map x y) :=
    fun x y ↦ (strictIso_map_iff e.counitIso x y).2 (inferInstanceAs (IsIso (𝟙 _)))
  have h₁ : IsIso (e.functor.map x y ≫ e.inverse.map (e.functor.obj x) (e.functor.obj y)) :=
    hu x y
  have h₂ : IsIso (e.inverse.map (e.functor.obj x) (e.functor.obj y) ≫
    e.functor.map (e.inverse.obj (e.functor.obj x)) (e.inverse.obj (e.functor.obj y))) :=
    hc _ _
  exact isIso_of_two_composites (e.functor.map x y)
    (e.inverse.map (e.functor.obj x) (e.functor.obj y))
    (e.functor.map (e.inverse.obj (e.functor.obj x)) (e.inverse.obj (e.functor.obj y)))

private def reverseEquivalence (e : EnrichedEquivalence V K L) : EnrichedEquivalence V L K where
  functor := e.inverse
  inverse := e.functor
  unitIso := ⟨e.counitIso.inv, e.counitIso.hom, e.counitIso.inv_hom_id, e.counitIso.hom_inv_id⟩
  counitIso := ⟨e.unitIso.inv, e.unitIso.hom, e.unitIso.inv_hom_id, e.unitIso.hom_inv_id⟩

private theorem equivalence_preserves (e : EnrichedEquivalence V K L)
    {W : EnrichedFunctor V J V} {T : EnrichedFunctor V J Kᵒᵖ} {x : K}
    {c : SectionCone W T x} (hc : IsUniversal c) : IsUniversal (mapFamily e.functor c) :=
  preservesUniversal e.functor (equivalence_functor_map_iso e) c
    (fun z ↦ ⟨e.inverse.obj z, ⟨e.counitIso.forget.app (ForgetEnrichment.of V z)⟩⟩) hc

private def oppositeTransformation {F G : EnrichedFunctor V K L} (a : StrictNatTrans F G) :
    StrictNatTrans (opposite G) (opposite F) where
  app x := a.app x.unop
  naturality := by
    apply (StrictNatTrans.naturality_formula _ _ _).2
    intro x y
    have hn := (StrictNatTrans.naturality_formula _ _ _).1 a.naturality y.unop x.unop
    change (λ_ _).inv ≫ (a.app x.unop ⊗ₘ F.map y.unop x.unop) ≫
        eComp V (Opposite.op (G.obj x.unop)) (Opposite.op (F.obj x.unop)) (Opposite.op (F.obj y.unop)) =
      (ρ_ _).inv ≫ (G.map y.unop x.unop ⊗ₘ a.app y.unop) ≫
        eComp V (Opposite.op (G.obj x.unop)) (Opposite.op (G.obj y.unop)) (Opposite.op (F.obj y.unop))
    simp only [tensorHom_eComp_op_eq, leftUnitor_inv_braiding_assoc, rightUnitor_inv_braiding_assoc]
    simpa only [unitors_inv_equal] using! hn.symm

private def oppositeIso {F G : EnrichedFunctor V K L} (a : StrictNatIso F G) :
    StrictNatIso (opposite G) (opposite F) where
  hom := oppositeTransformation a.hom
  inv := oppositeTransformation a.inv
  hom_inv_id := by
    apply StrictNatTrans.ext
    funext x
    have h := congrArg (fun f : StrictNatTrans G G ↦ f.app x.unop) a.inv_hom_id
    change (λ_ _).inv ≫ (a.hom.app x.unop ⊗ₘ a.inv.app x.unop) ≫
      eComp V (Opposite.op (G.obj x.unop)) (Opposite.op (F.obj x.unop))
        (Opposite.op (G.obj x.unop)) = eId V (G.obj x.unop)
    simp only [tensorHom_eComp_op_eq, leftUnitor_inv_braiding_assoc]
    simpa only [StrictNatTrans.comp_app, StrictNatTrans.id_app, unitors_inv_equal] using! h
  inv_hom_id := by
    apply StrictNatTrans.ext
    funext x
    have h := congrArg (fun f : StrictNatTrans F F ↦ f.app x.unop) a.hom_inv_id
    change (λ_ _).inv ≫ (a.inv.app x.unop ⊗ₘ a.hom.app x.unop) ≫
      eComp V (Opposite.op (F.obj x.unop)) (Opposite.op (G.obj x.unop))
        (Opposite.op (F.obj x.unop)) = eId V (F.obj x.unop)
    simp only [tensorHom_eComp_op_eq, leftUnitor_inv_braiding_assoc]
    simpa only [StrictNatTrans.comp_app, StrictNatTrans.id_app, unitors_inv_equal] using! h

private def whiskerIsoLeft {F G : EnrichedFunctor V K L} (a : StrictNatIso F G)
    {M : Type*} [EnrichedCategory V M] (H : EnrichedFunctor V M K) :
    StrictNatIso (H.comp V F) (H.comp V G) where
  hom := StrictNatTrans.whiskerLeft H a.hom
  inv := StrictNatTrans.whiskerLeft H a.inv
  hom_inv_id := StrictNatTrans.ext (funext fun z ↦
    congrArg (fun f : StrictNatTrans F F ↦ f.app (H.obj z)) a.hom_inv_id)
  inv_hom_id := StrictNatTrans.ext (funext fun z ↦
    congrArg (fun f : StrictNatTrans G G ↦ f.app (H.obj z)) a.inv_hom_id)

omit [EnrichedBase V] in
private theorem comp_id {M : Type*} [EnrichedCategory V M] (H : EnrichedFunctor V M K) :
    H.comp V (EnrichedFunctor.id V K) = H := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  have h : (H.comp V (EnrichedFunctor.id V K)).map x y = H.map x y := Category.comp_id _
  simpa only [eqToHom_refl, Category.comp_id] using! h

private theorem hasColimit_of_equivalence (e : EnrichedEquivalence V K L)
    {W : EnrichedFunctor V Jᵒᵖ V} (H : EnrichedFunctor V J K)
    (h : HasColimit W (H.comp V e.functor)) : HasColimit W H := by
  obtain ⟨x, c, hc⟩ := h
  let c' : SectionCone W (opposite ((H.comp V e.functor).comp V e.inverse)) (e.inverse.obj x) :=
    mapCocone e.inverse c
  have hc' : IsColimit c' := equivalence_preserves (reverseEquivalence e) hc
  let T := opposite H
  let b := whiskerIsoLeft (oppositeIso e.unitIso) T
  have hh : T.comp V (opposite (e.functor.comp V e.inverse)) =
      opposite ((H.comp V e.functor).comp V e.inverse) :=
    (comp_assoc T (opposite e.functor) (opposite e.inverse)).symm
  have h' : ∃ p : SectionCone W (T.comp V (opposite (e.functor.comp V e.inverse)))
      (e.inverse.obj x), IsUniversal p := by
    rw [hh]
    exact ⟨c', hc'⟩
  obtain ⟨p, hp⟩ := h'
  have ht : ∃ q : SectionCone W (T.comp V (opposite (EnrichedFunctor.id V K)))
      (e.inverse.obj x), IsUniversal q :=
    ⟨changeDiagram p b.hom, isUniversal_changeDiagram p b hp⟩
  have hId : T.comp V (opposite (EnrichedFunctor.id V K)) = T := comp_id T
  rw [hId] at ht
  exact ⟨e.inverse.obj x, ht⟩

end Equivalences


section LimitsInBase

open EnrichedTensorCoend (limitObj cone cone_leg isLimit_cone)

/-- A unit-shaped postcomposition in the opposite enrichment is precomposition. -/
private theorem postcomp_op (X Y Z : K) (f : 𝟙_ V ⟶ Y ⟶[V] Z) :
    enrichedPostcomp (Opposite.op X) (Y := Opposite.op Z) (Z := Opposite.op Y) f =
      enrichedPrecomp f X := by
  change (ρ_ (Z ⟶[V] X)).inv ≫ (Z ⟶[V] X) ◁ f ≫
    eComp V (Opposite.op X) (Opposite.op Z) (Opposite.op Y) =
      (λ_ (Z ⟶[V] X)).inv ≫ f ▷ (Z ⟶[V] X) ≫ eComp V Y Z X
  rw [eComp_op_eq, braiding_naturality_right_assoc, rightUnitor_inv_braiding_assoc]

private theorem isLimit_iff_baseComparison {W : EnrichedFunctor V J V}
    {H : EnrichedFunctor V J V} {x : V} (c : Cone W H x) :
    IsLimit c ↔ ∃ f : x ⟶ limitObj W H, IsIso f ∧
      ∀ j, f ≫ NaturalHom.π W H j =
        curry ((β_ (W.obj j) x).hom ≫ uncurry (leg c j)) := by
  let l := limitObj W H
  let p := cone W H
  let E := ForgetEnrichment.equiv V (D := Vᵒᵖ)
  have hl (f : x ⟶ l) (j : J) :
      leg (changeVertex p (E.inverse.map f.op)) j =
        curry ((f ▷ W.obj j) ≫ (β_ l (W.obj j)).hom ≫ uncurry (NaturalHom.π W H j)) := by
    rw [changeVertex_leg, cone_leg]
    have h : eHomWhiskerLeft V (ForgetEnrichment.of V (Opposite.op (H.obj j)))
        (E.inverse.map f.op) = eHomWhiskerRight V f (H.obj j) := by
      change enrichedPostcomp (Opposite.op (H.obj j)) (Y := Opposite.op l) (Z := Opposite.op x)
        (curry' f) = _
      rw [postcomp_op]
      rfl
    change _ ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (Opposite.op (H.obj j)))
      (E.inverse.map f.op) = _
    rw [h, MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    apply MonoidalClosed.uncurry_injective
    erw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have he (f : x ⟶ l) (j : J) :
      leg (changeVertex p (E.inverse.map f.op)) j = leg c j ↔
      f ≫ NaturalHom.π W H j = curry ((β_ (W.obj j) x).hom ≫ uncurry (leg c j)) := by
    let p' : W.obj j ⟶ (ihom x).obj (H.obj j) := leg c j
    let q := NaturalHom.π W H j
    change _ = p' ↔ f ≫ q = curry ((β_ (W.obj j) x).hom ≫ uncurry p')
    rw [hl]
    constructor
    · intro h
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← h,
        MonoidalClosed.uncurry_curry, braiding_naturality_left_assoc,
        SymmetricCategory.symmetry_assoc]
    · intro h
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, braiding_naturality_left_assoc,
        ← MonoidalClosed.uncurry_natural_left]
      change (β_ x (W.obj j)).hom ≫ uncurry (f ≫ q) = _
      rw [h, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
  constructor
  · intro hc
    obtain ⟨e, h⟩ := universalVertexIso p (isLimit_cone W H) c hc
    let f := (E.functor.mapIso e).unop
    have hf : E.inverse.map f.hom.op = e.hom := by
      change E.inverse.map (E.functor.map e.hom) = e.hom
      apply_fun ForgetEnrichment.homTo V
      swap
      · intro p q h
        simpa only [ForgetEnrichment.homOf_homTo] using congrArg (ForgetEnrichment.homOf V) h
      change ForgetEnrichment.homTo V (ForgetEnrichment.homOf V
        (eHomEquiv V ((eHomEquiv V).symm (ForgetEnrichment.homTo V e.hom)))) = _
      rw [ForgetEnrichment.homTo_homOf, Equiv.apply_symm_apply]
    refine ⟨f.hom, f.isIso_hom, fun j ↦ (he f.hom j).1 ?_⟩
    rw [hf, h]
  · rintro ⟨f, hf, h⟩
    let e := E.inverse.mapIso (asIso f).op
    have h' : changeVertex p e.hom = c := family_ext fun j ↦ (he f j).2 (h j)
    exact h' ▸ isUniversal_changeVertex p e (isLimit_cone W H)

open private eComp_op_op from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

private theorem limitSections_eq (H : EnrichedFunctor V J K) (a : K) :
    H.comp V (homFrom a) = sections (doubleOpposite H) (Opposite.op a) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro j k
  have h : (H.comp V (homFrom a)).map j k =
      (sections (doubleOpposite H) (Opposite.op a)).map j k := by
    change H.map j k ≫ curry (eComp V a (H.obj j) (H.obj k)) =
      H.map j k ≫ curry (eComp V (Opposite.op (Opposite.op a))
        (Opposite.op (Opposite.op (H.obj j))) (Opposite.op (Opposite.op (H.obj k))))
    rw [eComp_op_op]
  simpa only [eqToHom_refl, Category.comp_id] using! h

private theorem continuous_homFrom (Φ : WeightClass.{w,v,i} V) (a : K) :
    WeightClass.Continuous Φ (homFrom a) := by
  intro J _ W _ H x c hc
  let p := mapCone (homFrom a) c
  have he (G : EnrichedFunctor V J V) (hG : G = sections (doubleOpposite H) (Opposite.op a)) :
      ∃ f : (a ⟶[V] x) ⟶ NaturalHom.obj W G, IsIso f ∧
        ∀ j, HEq (f ≫ NaturalHom.π W G j) (component c (Opposite.op a) j) := by
    subst G
    exact ⟨limitComparison c a, (isWeightedLimit_iff c).1 hc a,
      fun j ↦ heq_of_eq (limitComparison_π c a j)⟩
  obtain ⟨f, hf, h⟩ := he (H.comp V (homFrom a)) (limitSections_eq H a)
  refine ⟨p, (isLimit_iff_baseComparison p).2 ⟨f, hf, ?_⟩, mapCone_leg _ c⟩
  intro j
  have h' : f ≫ NaturalHom.π W (H.comp V (homFrom a)) j =
    curry (leg c j ▷ (a ⟶[V] x) ≫
      eComp V (Opposite.op (H.obj j)) (Opposite.op x) (Opposite.op a)) := eq_of_heq (h j)
  rw [h']
  change _ = curry ((β_ (W.obj j) (a ⟶[V] x)).hom ≫
    uncurry (leg (mapCone (homFrom a) c) j))
  rw [mapCone_leg]
  change _ = curry ((β_ (W.obj j) (a ⟶[V] x)).hom ≫
    uncurry (leg c j ≫ curry (eComp V a x (H.obj j))))
  rw [eComp_op_eq, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let k : W.obj j ⟶ x ⟶[V] H.obj j := leg c j
  change curry (k ▷ (a ⟶[V] x) ≫ (β_ (x ⟶[V] H.obj j) (a ⟶[V] x)).hom ≫
    eComp V a x (H.obj j)) = curry ((β_ (W.obj j) (a ⟶[V] x)).hom ≫ (a ⟶[V] x) ◁ k ≫ _)
  rw [braiding_naturality_left_assoc]

end LimitsInBase


section Transport

private theorem isUniversal_mapFamily_of_iso {F G : EnrichedFunctor V K L}
    (a : StrictNatIso F G) {W : EnrichedFunctor V J V} {T : EnrichedFunctor V J Kᵒᵖ}
    {x : K} (c : SectionCone W T x) (hc : IsUniversal (mapFamily F c)) :
    IsUniversal (mapFamily G c) := by
  let ao := oppositeIso a
  let b := whiskerIsoLeft
    (show StrictNatIso (opposite F) (opposite G) from
      ⟨ao.inv, ao.hom, ao.inv_hom_id, ao.hom_inv_id⟩) T
  let e := a.forget.app (ForgetEnrichment.of V x)
  let p := changeDiagram (mapFamily F c) b.hom
  have hp : IsUniversal p := isUniversal_changeDiagram _ b hc
  have h := isUniversal_changeVertex p e hp
  have he : changeVertex p e.hom = mapFamily G c := by
    apply family_ext
    intro j
    change leg (changeVertex (changeDiagram (mapFamily F c) b.hom) e.hom) j = leg (mapFamily G c) j
    rw [changeVertex_leg, changeDiagram_leg, mapFamily_leg, mapFamily_leg]
    let d := (T.obj j).unop
    let ed := a.forget.app (ForgetEnrichment.of V d)
    change ((leg c j ≫ F.map d x) ≫ eHomWhiskerRight V ed.inv (ForgetEnrichment.of V (F.obj x))) ≫
      eHomWhiskerLeft V (ForgetEnrichment.of V (G.obj d)) e.hom = leg c j ≫ G.map d x
    simp only [Category.assoc]
    have hswap := (eHom_whisker_exchange V ed.inv e.hom).symm
    erw [hswap, ← Category.assoc (F.map d x)]
    have hn : F.map d x ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj d)) e.hom =
        G.map d x ≫ eHomWhiskerRight V ed.hom (ForgetEnrichment.of V (G.obj x)) :=
      a.hom.naturality d x
    erw [hn]
    have hi : eHomWhiskerRight V ed.hom (ForgetEnrichment.of V (G.obj x)) ≫
        eHomWhiskerRight V ed.inv (ForgetEnrichment.of V (G.obj x)) = 𝟙 _ := by
      rw [← eHomWhiskerRight_comp, ed.inv_hom_id, eHomWhiskerRight_id]
    simp only [Category.assoc]
    erw [hi, Category.comp_id]
  exact he ▸ h

private theorem presentable_of_equivalence {Φ : WeightClass.{w,v,i} V}
    (e : EnrichedEquivalence V K L) {x : K} (hx : WeightClass.Presentable Φ x) :
    WeightClass.Presentable Φ (e.functor.obj x) := by
  intro J _ W hW H
  apply (preservesColimit_iff (homFrom (e.functor.obj x)) W H).2
  intro y c hc
  let p := mapCocone e.inverse c
  have hp := equivalence_preserves (reverseEquivalence e) hc
  have hq := (preservesColimit_iff _ W (H.comp V e.inverse)).1 (hx W hW _) _ p hp
  let F := e.inverse.comp V (homFrom x)
  let G := homFrom (V := V) (e.functor.obj x)
  let ef := e.unitIso.forget.app (ForgetEnrichment.of V x)
  let t := relativeHom (a := x) (x := e.functor.obj x) e.inverse (ForgetEnrichment.homTo V ef.hom)
  have hi (z : L) : IsIso (e.inverse.map (e.functor.obj x) z ≫
      eHomWhiskerRight V ef.hom (ForgetEnrichment.of V (e.inverse.obj z))) := by
    have : IsIso (e.inverse.map (e.functor.obj x) z) :=
      equivalence_functor_map_iso (reverseEquivalence e) (e.functor.obj x) z
    have : IsIso (eHomWhiskerRight V ef.hom (ForgetEnrichment.of V (e.inverse.obj z))) := by
      change IsIso (((eHomFunctor V (ForgetEnrichment V K)).flip.obj
        (ForgetEnrichment.of V (e.inverse.obj z))).map ef.hom.op)
      infer_instance
    infer_instance
  let a : StrictNatIso G F := isoOfComponents _ t.naturality hi
  have hF : IsColimit (mapCocone F c) := by
    refine isUniversal_of_diagram_eq (congrArg opposite (comp_assoc H e.inverse (homFrom x)))
      (mapCocone (homFrom x) p) (mapCocone F c) (fun j ↦ heq_of_eq ?_) hq
    change leg (mapCocone (homFrom x) (mapCocone e.inverse c)) j = leg (mapCocone F c) j
    rw [mapCocone_leg, mapCocone_leg, mapCocone_leg, Category.assoc]
    rfl
  exact isUniversal_mapFamily_of_iso
    (show StrictNatIso F G from ⟨a.inv, a.hom, a.inv_hom_id, a.hom_inv_id⟩) c hF

end Transport

section ContractIndex

open private eComp_op_op from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private contractIndex contractHom opop from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private theorem contractHom_π (P Q : EnrichedFunctor V Dᵒᵖᵒᵖ V) (d : D) :
    (contractHom P Q).hom ≫ NaturalHom.π (contractIndex P) (contractIndex Q) d =
      NaturalHom.π P Q (opop d) := by
  exact NaturalHom.lift_π (F := contractIndex P) (G := contractIndex Q)
    (fun d ↦ NaturalHom.π P Q (opop d))
    (fun d e ↦ NaturalHom.naturality P Q (opop d) (opop e)) d

set_option maxHeartbeats 450000 in
private def contractFunctors :
    EnrichedFunctor V (EnrichedFunctorCategory V Dᵒᵖᵒᵖ V)
      (EnrichedFunctorCategory V D V) where
  obj P := .of (contractIndex P.toEnrichedFunctor)
  map P Q := (contractHom P.toEnrichedFunctor Q.toEnrichedFunctor).hom
  map_id P := by
    apply NaturalHom.hom_ext
    intro d
    let P' := StrictEnrichedFunctor.of (contractIndex P.toEnrichedFunctor)
    rw [Category.assoc]
    change eId V P ≫ (contractHom P.toEnrichedFunctor P.toEnrichedFunctor).hom ≫
      NaturalHom.π P'.toEnrichedFunctor P'.toEnrichedFunctor d =
      eId V P' ≫ NaturalHom.π P'.toEnrichedFunctor P'.toEnrichedFunctor d
    have h := contractHom_π P.toEnrichedFunctor P.toEnrichedFunctor d
    change _ ≫ (contractHom P.toEnrichedFunctor P.toEnrichedFunctor).hom ≫
      NaturalHom.π (contractIndex P.toEnrichedFunctor) (contractIndex P.toEnrichedFunctor) d = _
    rw [h, eId_π, eId_π]
    rfl
  map_comp P Q R := by
    apply NaturalHom.hom_ext
    intro d
    let P' := StrictEnrichedFunctor.of (contractIndex P.toEnrichedFunctor)
    let Q' := StrictEnrichedFunctor.of (contractIndex Q.toEnrichedFunctor)
    let R' := StrictEnrichedFunctor.of (contractIndex R.toEnrichedFunctor)
    let h (F G : EnrichedFunctorCategory V Dᵒᵖᵒᵖ V) :=
      (contractHom F.toEnrichedFunctor G.toEnrichedFunctor).hom
    simp only [Category.assoc]
    change eComp V P Q R ≫ h P R ≫ NaturalHom.π P'.toEnrichedFunctor R'.toEnrichedFunctor d =
      (h P Q ⊗ₘ h Q R) ≫ eComp V P' Q' R' ≫ NaturalHom.π P'.toEnrichedFunctor R'.toEnrichedFunctor d
    rw [eComp_π, tensorHom_comp_tensorHom_assoc]
    have hh (A B : EnrichedFunctorCategory V Dᵒᵖᵒᵖ V) :
        h A B ≫ NaturalHom.π (contractIndex A.toEnrichedFunctor)
          (contractIndex B.toEnrichedFunctor) d =
        NaturalHom.π A.toEnrichedFunctor B.toEnrichedFunctor (opop d) :=
      contractHom_π A.toEnrichedFunctor B.toEnrichedFunctor d
    erw [hh P R, hh P Q, hh Q R, eComp_π]
    rfl

private theorem contractFunctors_isIso (P Q : EnrichedFunctorCategory V Dᵒᵖᵒᵖ V) :
    IsIso ((contractFunctors (D := D)).map P Q) :=
  (contractHom P.toEnrichedFunctor Q.toEnrichedFunctor).isIso_hom

private theorem contract_liftWeight (P : EnrichedFunctor V D V) :
    contractIndex (WeightClassSpec.liftWeight P) = P := by
  cases P
  rfl

private theorem contractFunctors_ess (P : EnrichedFunctorCategory V D V) :
    ∃ Q, Nonempty (ForgetEnrichment.of V ((contractFunctors (D := D)).obj Q) ≅
      ForgetEnrichment.of V P) := by
  refine ⟨.of (WeightClassSpec.liftWeight P.toEnrichedFunctor), ⟨eqToIso ?_⟩⟩
  exact congrArg (fun F : EnrichedFunctor V D V ↦ ForgetEnrichment.of V (StrictEnrichedFunctor.of F))
    (contract_liftWeight P.toEnrichedFunctor)

private abbrev covariantEmbedding :
    EnrichedFunctor V Dᵒᵖ (EnrichedFunctorCategory V D V) :=
  EnrichedYoneda.embedding.comp V contractFunctors

private theorem covariantEmbedding_obj (a : Dᵒᵖ) :
    ((covariantEmbedding (V := V) (D := D)).obj a).toEnrichedFunctor = homFrom a.unop := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro d e
  change curry (eComp V (Opposite.op (Opposite.op a.unop)) (opop d) (opop e)) ≫
    eqToHom _ = curry (eComp V a.unop d e)
  rw [eComp_op_op, eqToHom_refl, Category.comp_id]

private theorem covariantEmbedding_eval (a b : Dᵒᵖ) (d : D) :
    (covariantEmbedding (V := V) (D := D)).map a b ≫ NaturalHom.π
      ((covariantEmbedding (V := V) (D := D)).obj a).toEnrichedFunctor
      ((covariantEmbedding (V := V) (D := D)).obj b).toEnrichedFunctor d =
    curry ((β_ (a.unop ⟶[V] d) (b.unop ⟶[V] a.unop)).hom ≫ eComp V b.unop a.unop d) := by
  change ((EnrichedYoneda.embedding (V := V)).map a b ≫
    (contractHom (homTo a) (homTo b)).hom) ≫
      NaturalHom.π (contractIndex (homTo a)) (contractIndex (homTo b)) d = _
  rw [Category.assoc, contractHom_π]
  have h := EnrichedYoneda.embedding_map_π (V := V) a b (Opposite.op d)
  change (EnrichedYoneda.embedding (V := V)).map a b ≫ NaturalHom.π (homTo a) (homTo b) (opop d) = _
  rw [h, eComp_op_eq]

private theorem covariantEmbedding_density (P : EnrichedFunctorCategory V D V) :
    ∃ c : Cocone (WeightClassSpec.liftWeight P.toEnrichedFunctor) (covariantEmbedding (V := V) (D := D)) P,
      IsColimit c := by
  let Q := StrictEnrichedFunctor.of (WeightClassSpec.liftWeight P.toEnrichedFunctor)
  have he : (contractFunctors (D := D)).obj Q = P :=
    congrArg StrictEnrichedFunctor.of (contract_liftWeight P.toEnrichedFunctor)
  suffices ∃ c : Cocone (WeightClassSpec.liftWeight P.toEnrichedFunctor)
      (covariantEmbedding (V := V) (D := D)) ((contractFunctors (D := D)).obj Q), IsColimit c by
    rwa [he] at this
  have hc := EnrichedYoneda.isColimit_densityCocone Q
  exact ⟨mapCocone contractFunctors (EnrichedYoneda.densityCocone Q),
    preservesUniversal contractFunctors contractFunctors_isIso _ contractFunctors_ess hc⟩

end ContractIndex

section CovariantYoneda

open private covariantYoneda from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
open private unitInput family_eval evaluate_composition from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedYoneda

local notation "Y" => (covariantEmbedding (V := V) (D := D))

private def covariantEvaluation (a : Dᵒᵖ) (P : EnrichedFunctorCategory V D V) :
    ((Y).obj a ⟶[V] P) ≅ P.toEnrichedFunctor.obj a.unop :=
  eqToIso (congrArg (fun Q ↦ NaturalHom.obj Q P.toEnrichedFunctor) (covariantEmbedding_obj a)) ≪≫
    covariantYoneda a.unop P.toEnrichedFunctor

private theorem covariantEvaluation_hom (a : Dᵒᵖ) (P : EnrichedFunctorCategory V D V) :
    (covariantEvaluation a P).hom =
      unitInput (eId V a.unop) ≫ uncurry (NaturalHom.π ((Y).obj a).toEnrichedFunctor
        P.toEnrichedFunctor a.unop) := by
  let A := ((Y).obj a).toEnrichedFunctor
  let W := P.toEnrichedFunctor
  have h' (A' : EnrichedFunctor V D V) (e : A' = homFrom a.unop)
      (u : 𝟙_ V ⟶ A'.obj a.unop) (hu : HEq u (eId V a.unop)) :
      (eqToIso (congrArg (fun Q ↦ NaturalHom.obj Q W) e) ≪≫ covariantYoneda a.unop W).hom =
        unitInput u ≫ uncurry (NaturalHom.π A' W a.unop) := by
    subst A'
    have hu' := eq_of_heq hu
    subst u
    simp only [eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
    rfl
  exact h' A (covariantEmbedding_obj a) (eId V a.unop) HEq.rfl

private theorem covariantEvaluation_postcompose (a : Dᵒᵖ)
    (P Q : EnrichedFunctorCategory V D V) :
    eComp V ((Y).obj a) P Q ≫ (covariantEvaluation a Q).hom =
      ((covariantEvaluation a P).hom ⊗ₘ NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor a.unop) ≫
        uncurry (𝟙 _) := by
  rw [covariantEvaluation_hom, covariantEvaluation_hom, unitInput, unitInput]
  simp only [Category.assoc]
  erw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left,
    eComp_π]
  exact evaluate_composition (eId V a.unop)
    (NaturalHom.π ((Y).obj a).toEnrichedFunctor P.toEnrichedFunctor a.unop)
    (NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor a.unop)

private theorem covariantEvaluation_embedding (a b : Dᵒᵖ) :
    (Y).map a b ≫ (covariantEvaluation a ((Y).obj b)).hom = 𝟙 _ := by
  rw [covariantEvaluation_hom, unitInput]
  let Z := (Y).obj a ⟶[V] (Y).obj b
  let m : (a ⟶[V] b) ⟶ Z := (Y).map a b
  let q : Z ⟶ (ihom (a.unop ⟶[V] a.unop)).obj (b.unop ⟶[V] a.unop) :=
    NaturalHom.π ((Y).obj a).toEnrichedFunctor ((Y).obj b).toEnrichedFunctor a.unop
  let u := eId V a.unop
  change m ≫ ((λ_ Z).inv ≫ u ▷ Z) ≫ uncurry q = 𝟙 _
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left]
  have h : m ≫ q = curry ((β_ (a.unop ⟶[V] a.unop) (b.unop ⟶[V] a.unop)).hom ≫
      eComp V b.unop a.unop a.unop) := covariantEmbedding_eval a b a.unop
  rw [h, MonoidalClosed.uncurry_curry]
  change (λ_ (b.unop ⟶[V] a.unop)).inv ≫ u ▷ (b.unop ⟶[V] a.unop) ≫
    (β_ (a.unop ⟶[V] a.unop) (b.unop ⟶[V] a.unop)).hom ≫ eComp V b.unop a.unop a.unop = _
  rw [braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc]
  exact e_comp_id V b.unop a.unop

private theorem covariantEvaluation_precompose (a b : Dᵒᵖ)
    (P : EnrichedFunctorCategory V D V) :
    (β_ ((Y).obj b ⟶[V] P) (a ⟶[V] b)).hom ≫ ((Y).map a b ⊗ₘ 𝟙 _) ≫
      eComp V ((Y).obj a) ((Y).obj b) P ≫ (covariantEvaluation a P).hom =
    (covariantEvaluation b P).hom ▷ (a ⟶[V] b) ≫
      uncurry (P.toEnrichedFunctor.map b.unop a.unop) := by
  rw [covariantEvaluation_postcompose, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    covariantEvaluation_embedding, id_tensorHom]
  change (β_ _ (b.unop ⟶[V] a.unop)).hom ≫ _ ◁
    NaturalHom.π ((Y).obj b).toEnrichedFunctor P.toEnrichedFunctor a.unop ≫ uncurry (𝟙 _) = _
  erw [MonoidalClosed.uncurry_id_eq_ev, ← MonoidalClosed.uncurry_eq, covariantEvaluation_hom]
  let W := P.toEnrichedFunctor
  let A := ((Y).obj b).toEnrichedFunctor
  -- State the Yoneda equation before choosing the dependent source hom-object.
  have hh (A' : EnrichedFunctor V D V) (e : A' = homFrom b.unop)
      (u : 𝟙_ V ⟶ A'.obj b.unop) (hu : HEq u (eId V b.unop)) :
      HEq (uncurry (NaturalHom.π A' W a.unop))
        ((β_ (b.unop ⟶[V] a.unop) (NaturalHom.obj A' W)).hom ≫
          (unitInput u ≫ uncurry (NaturalHom.π A' W b.unop)) ▷
            (b.unop ⟶[V] a.unop) ≫ uncurry (W.map b.unop a.unop)) := by
    subst A'
    have hu' := eq_of_heq hu
    subst u
    exact heq_of_eq (family_eval W b.unop a.unop _ (NaturalHom.naturality _ _))
  have h₁ := eq_of_heq (hh A (covariantEmbedding_obj b) (eId V b.unop) HEq.rfl)
  change (β_ (NaturalHom.obj A W) (b.unop ⟶[V] a.unop)).hom ≫
    uncurry (NaturalHom.π A W a.unop) =
    (unitInput (eId V b.unop) ≫ uncurry (NaturalHom.π A W b.unop)) ▷ _ ≫ _
  rw [h₁, SymmetricCategory.symmetry_assoc]

end CovariantYoneda

section Models

open FreeWeightedCompletionSpec (ContinuousFunctors)
variable (Φ : WeightClass.{w,v,i} V)

local notation "ModelCat" => ContinuousFunctors Φ D V

local instance : EnrichedCategory V ModelCat :=
  WeightClassSpec.fullEnrichment (WeightClass.continuousFunctors Φ D)

private abbrev modelInclusion : EnrichedFunctor V ModelCat (EnrichedFunctorCategory V D V) :=
  ContinuousFunctorReflectionSpec.inclusion (Φ := Φ) NaturalHom.pointwiseOperations

private theorem inclusion_map_iso (F G : ModelCat) : IsIso ((modelInclusion Φ).map F G) :=
  inferInstanceAs (IsIso (𝟙 _))

private def lift (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))
    (hH : ∀ j, WeightClass.Continuous Φ (H.obj j).toEnrichedFunctor) :
    EnrichedFunctor V J ModelCat where
  obj j := ⟨H.obj j, hH j⟩
  map := H.map
  map_id := H.map_id
  map_comp := H.map_comp

private theorem lift_comp_inclusion
    (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))
    (hH : ∀ j, WeightClass.Continuous Φ (H.obj j).toEnrichedFunctor) :
    (lift Φ H hH).comp V (modelInclusion Φ) = H := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  have h : (H.map x y ≫ 𝟙 _) = H.map x y := Category.comp_id _
  rw [eqToHom_refl, Category.comp_id]
  exact h

private def liftCocone {W : EnrichedFunctor V Jᵒᵖ V}
    {H : EnrichedFunctor V J ModelCat} {x : ModelCat}
    (c : Cocone W (H.comp V (modelInclusion Φ)) x.obj) : Cocone W H x :=
  ofLegs (a := fun j ↦ leg c j) (by
    intro j k
    have h := leg_natural c j k
    simpa only [EnrichedFunctor.comp_map, modelInclusion, ContinuousFunctorReflectionSpec.inclusion,
      WeightedLimitsSpec.opposite, Category.comp_id] using! h)

private theorem map_liftCocone {W : EnrichedFunctor V Jᵒᵖ V}
    {H : EnrichedFunctor V J ModelCat} {x : ModelCat}
    (c : Cocone W (H.comp V (modelInclusion Φ)) x.obj) :
    mapCocone (modelInclusion Φ) (liftCocone Φ c) = c := by
  apply family_ext
  intro j
  change leg (mapCocone (modelInclusion Φ) (liftCocone Φ c)) j = leg c j
  rw [mapCocone_leg]
  change leg (liftCocone Φ c) j ≫ 𝟙 _ = leg c j
  rw [Category.comp_id, liftCocone, ofLegs_leg]

private theorem liftCocone_colimit {W : EnrichedFunctor V Jᵒᵖ V}
    {H : EnrichedFunctor V J ModelCat} {x : ModelCat}
    (c : Cocone W (H.comp V (modelInclusion Φ)) x.obj) (hc : IsColimit c) :
    IsColimit (liftCocone Φ c) := by
  apply reflectsUniversal (modelInclusion Φ) (inclusion_map_iso Φ)
  change IsColimit (mapCocone (modelInclusion Φ) (liftCocone Φ c))
  rw [map_liftCocone]
  exact hc

private theorem inclusion_preserves_flat {W : EnrichedFunctor V Jᵒᵖ V}
    (hW : WeightClass.Flat Φ W) :
    PreservesColimitsOfWeight (modelInclusion Φ : EnrichedFunctor V ModelCat _) W := by
  intro H
  apply (preservesColimit_iff (modelInclusion Φ) W H).2
  intro x c hc
  let T := H.comp V (modelInclusion Φ)
  let y : ModelCat := ⟨StrictEnrichedFunctor.of (colimitFunctor W T),
    continuous_colimitFunctor T W hW (fun j ↦ (H.obj j).property)⟩
  let q : Cocone W T y.obj := pointwiseCocone W T
  let p := liftCocone Φ q
  have hq : IsColimit q := isColimit_pointwiseCocone W T
  have hp : IsColimit p := liftCocone_colimit Φ q hq
  have hm : IsColimit (mapCocone (modelInclusion Φ) p) := by
    change IsColimit (mapCocone (modelInclusion Φ) (liftCocone Φ q))
    rw [map_liftCocone]
    exact hq
  exact mapFamily_isUniversal_of_reference p (modelInclusion Φ) hp hm c hc

private abbrev arityFunctor : EnrichedFunctor V Dᵒᵖ ModelCat :=
  lift Φ (covariantEmbedding (V := V) (D := D)) (fun a ↦ by
    rw [covariantEmbedding_obj]
    exact continuous_homFrom Φ a.unop)

private theorem arity_map_iso (a b : Dᵒᵖ) :
    IsIso ((arityFunctor Φ).map a b) := by
  change IsIso ((covariantEmbedding (V := V) (D := D)).map a b)
  have h := covariantEvaluation_embedding (V := V) a b
  have hi : IsIso ((covariantEmbedding (V := V) (D := D)).map a b ≫
    (covariantEvaluation a ((covariantEmbedding (V := V) (D := D)).obj b)).hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (covariantEvaluation a _).hom

private def arityEvaluation (a : Dᵒᵖ) :
    StrictNatIso (homFrom ((arityFunctor Φ).obj a))
      ((modelInclusion Φ).comp V (NaturalHom.evaluation a.unop)) := by
  refine isoOfComponents (fun P ↦ (covariantEvaluation a P.obj).hom)
    ((naturality_iff _).2 ?_) (fun _ ↦ inferInstance)
  intro F G
  change uncurry (curry (eComp V ((covariantEmbedding (V := V) (D := D)).obj a) F.obj G.obj)) ≫
    (covariantEvaluation a G.obj).hom =
    (covariantEvaluation a F.obj).hom ▷ (F ⟶[V] G) ≫
      uncurry (𝟙 (F ⟶[V] G) ≫ NaturalHom.π F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor a.unop)
  rw [MonoidalClosed.uncurry_curry, Category.id_comp]
  have h := covariantEvaluation_postcompose a F.obj G.obj
  erw [tensorHom_def_assoc, MonoidalClosed.uncurry_id_eq_ev, ← MonoidalClosed.uncurry_eq] at h
  exact h

private theorem arity_presentable (a : Dᵒᵖ) :
    WeightClass.Presentable Φ ((arityFunctor Φ).obj a) := by
  intro J _ W hW H
  apply (preservesColimit_iff (homFrom ((arityFunctor Φ).obj a)) W H).2
  intro x c hc
  let F : EnrichedFunctor V ModelCat (EnrichedFunctorCategory V D V) := modelInclusion Φ
  let G := NaturalHom.evaluation (V := V) (C := V) a.unop
  have hp := (preservesColimit_iff F W H).1 (inclusion_preserves_flat Φ hW H) x c hc
  have hq := (isColimit_iff_evaluation (mapCocone F c)).1 hp a.unop
  have he : IsColimit (mapCocone (F.comp V G) c) := by
    refine isUniversal_of_diagram_eq (congrArg opposite (comp_assoc H F G))
      (mapCocone G (mapCocone F c)) (mapCocone (F.comp V G) c) (fun j ↦ heq_of_eq ?_) hq
    rw [mapCocone_leg, mapCocone_leg, mapCocone_leg, Category.assoc]
    rfl
  let b := arityEvaluation Φ a
  exact isUniversal_mapFamily_of_iso
    ⟨b.inv, b.hom, b.inv_hom_id, b.hom_inv_id⟩ c he

private theorem arity_density (hA : WeightClass.AxiomA Φ) (hD : WeightClass.Complete Φ D)
    (P : ModelCat) :
    WeightClass.Flat Φ (WeightClassSpec.liftWeight P.obj.toEnrichedFunctor) ∧
    ∃ c : Cocone (WeightClassSpec.liftWeight P.obj.toEnrichedFunctor) (arityFunctor Φ) P, IsColimit c := by
  refine ⟨hA hD _ P.property, ?_⟩
  have h : ∃ c : Cocone (WeightClassSpec.liftWeight P.obj.toEnrichedFunctor)
      ((arityFunctor Φ).comp V (modelInclusion Φ)) P.obj, IsColimit c := by
    rw [lift_comp_inclusion]
    exact covariantEmbedding_density P.obj
  obtain ⟨c, hc⟩ := h
  exact ⟨liftCocone Φ c, liftCocone_colimit Φ c hc⟩

open private unDoubleTarget double_unDoubleTarget from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private def aritySectionsIso (H : EnrichedFunctor V J D) (P : ModelCat) :
    StrictNatIso (sections ((doubleOpposite H).comp V (opposite (arityFunctor Φ))) P)
      (H.comp V P.obj.toEnrichedFunctor) :=
  isoOfComponents (fun j ↦ (covariantEvaluation (Opposite.op (H.obj j)) P.obj).hom)
    ((naturality_iff _).2 (by
      intro j k
      let a := Opposite.op (H.obj k)
      let b := Opposite.op (H.obj j)
      let Y := covariantEmbedding (V := V) (D := D)
      let f : (j ⟶[V] k) ⟶ (a ⟶[V] b) := H.map j k
      let B := Y.obj b ⟶[V] P.obj
      change uncurry ((f ≫ Y.map a b) ≫ curry ((β_ B (Y.obj a ⟶[V] Y.obj b)).hom ≫
          eComp V (Y.obj a) (Y.obj b) P.obj)) ≫ (covariantEvaluation a P.obj).hom =
        (covariantEvaluation b P.obj).hom ▷ (j ⟶[V] k) ≫
          uncurry (f ≫ P.obj.toEnrichedFunctor.map b.unop a.unop)
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      simp only [Category.assoc, whiskerLeft_comp_assoc]
      erw [braiding_naturality_right_assoc]
      have hn := covariantEvaluation_precompose a b P.obj
      rw [tensorHom_id] at hn
      erw [hn, MonoidalClosed.uncurry_natural_left, whisker_exchange_assoc]))
    (fun _ ↦ inferInstance)

set_option maxHeartbeats 650000 in
private theorem arity_preserves_limit_as_colimit
    {W : EnrichedFunctor V J V} {H : EnrichedFunctor V J D} {x : D}
    (hW : Φ J W) (c : Cone W H x) (hc : IsLimit c) :
    IsUniversal (mapFamily (arityFunctor Φ) c) := by
  apply (isUniversal_iff _).2
  intro P
  let F := P.obj.toEnrichedFunctor
  let p := mapCone F c
  have hp : IsLimit p := (preservesLimit_iff F W H).1 (P.property W hW H) _ c hc
  obtain ⟨f, hf, he⟩ := (isLimit_iff_baseComparison p).1 hp
  let S := sections ((doubleOpposite H).comp V (opposite (arityFunctor Φ))) P
  let e := (aritySectionsIso Φ H P).toIso
  let k := eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e.hom
  let Y := covariantEmbedding (V := V) (D := D)
  let r := mapFamily (arityFunctor Φ) c
  have h : comparison r P ≫ k = (covariantEvaluation (Opposite.op x) P.obj).hom ≫ f := by
    apply NaturalHom.hom_ext
    intro j
    have hh : uncurry' (e.hom.app j) =
        (covariantEvaluation (Opposite.op (H.obj j)) P.obj).hom :=
      MonoidalClosed.uncurry'_curry' _
    simp only [Category.assoc]
    change comparison r P ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e.hom ≫
      NaturalHom.π W (H.comp V F) j = _
    rw [postcomp_π, hh]
    have hl : comparison r P ≫ NaturalHom.π W S j = component r P j :=
      comparison_spec r P j
    rw [← Category.assoc, hl, he j, component, ← MonoidalClosed.curry_natural_right,
      ← MonoidalClosed.curry_natural_left]
    congr 1
    have hm := mapFamily_leg (arityFunctor Φ) c j
    change leg r j = leg c j ≫ (arityFunctor Φ).map (Opposite.op (H.obj j)) (Opposite.op x) at hm
    rw [hm, mapCone_leg]
    simp only [Category.assoc]
    let a := Opposite.op (H.obj j)
    let b := Opposite.op x
    let A := a ⟶[V] b
    let B := Y.obj b ⟶[V] P.obj
    let g : B ⟶ F.obj x := (covariantEvaluation b P.obj).hom
    let l : W.obj j ⟶ A := leg c j
    let t : A ⟶ (ihom (F.obj x)).obj (F.obj (H.obj j)) := F.map x (H.obj j)
    change ((l ≫ Y.map a b) ▷ B) ≫ eComp V (Y.obj a) (Y.obj b) P.obj ≫
      (covariantEvaluation a P.obj).hom =
      (W.obj j ◁ g) ≫ (β_ (W.obj j) (F.obj x)).hom ≫ uncurry (l ≫ t)
    have hn := covariantEvaluation_precompose a b P.obj
    rw [tensorHom_id] at hn
    have h₁ : (Y.map a b ▷ B) ≫ eComp V (Y.obj a) (Y.obj b) P.obj ≫
        (covariantEvaluation a P.obj).hom =
      (β_ A B).hom ≫ g ▷ A ≫ uncurry t := by
      apply (cancel_epi (β_ B A).hom).1
      simp only [SymmetricCategory.symmetry_assoc]
      exact hn
    rw [MonoidalClosed.uncurry_natural_left, comp_whiskerRight_assoc, h₁]
    rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc]
    have hx : B ◁ l ≫ g ▷ A ≫ uncurry t = g ▷ W.obj j ≫ F.obj x ◁ l ≫ uncurry t :=
      whisker_exchange_assoc g l _
    rw [hx]
  have : IsIso k := by
    change IsIso (((eHomFunctor V (EnrichedFunctorCategory V J V)).obj
      (Opposite.op (StrictEnrichedFunctor.of W))).map e.hom)
    infer_instance
  have : IsIso (comparison r P ≫ k) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ k

private theorem arity_cocontinuous : WeightClass.Cocontinuous Φ (arityFunctor (D := D) Φ) := by
  intro A _ W hW T
  rw [← double_unDoubleTarget T]
  intro x c hc
  exact ⟨mapFamily (arityFunctor Φ) c,
    arity_preserves_limit_as_colimit Φ hW (H := unDoubleTarget T) c hc,
    mapFamily_leg _ c⟩

end Models


omit [EnrichedBase V] in
private theorem id_comp_functor (F : EnrichedFunctor V K L) :
    (EnrichedFunctor.id V K).comp V F = F := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro a b
  have h : ((EnrichedFunctor.id V K).comp V F).map a b = F.map a b := Category.id_comp _
  simpa only [eqToHom_refl, Category.comp_id] using! h

set_option maxHeartbeats 700000 in
/-- The B1 arity construction given the enriched reflection theorem. -/
theorem arityExistence_conditional
    (reflection : ContinuousFunctorReflectionSpec.Reflection.{w,v,i}) :
    WeightedArityExistenceSpec.ArityExistence.{w,v,i,u} := by
  intro V _ _ _ K _ Φ hSmall hSat hA hB
  obtain ⟨D, instD, hD, ⟨E⟩⟩ := (WeightClass.b1_iff Φ).1 hB
  let M := (WeightClass.continuousFunctors Φ D).FullSubcategory
  letI : EnrichedCategory V M := WeightClassSpec.fullEnrichment (WeightClass.continuousFunctors Φ D)
  let A := Dᵒᵖ
  let Y : EnrichedFunctor V A M := arityFunctor Φ
  let I := Y.comp V E.inverse
  have hM : ∀ {J : Type i} [EnrichedCategory V J] (W : EnrichedFunctor V Jᵒᵖ V),
      HasColimitsOfWeight M W :=
    (reflection Φ NaturalHom.pointwiseOperations hSmall hSat hA hD).2
  constructor
  · intro J _ W H
    exact hasColimit_of_equivalence E H (hM W (H.comp V E.functor))
  · refine ⟨A, inferInstance, I, ?_, (WeightClass.complete_iff_op_cocomplete Φ).1 hD, ?_, ?_, ?_⟩
    · intro a b
      have : IsIso (Y.map a b) := arity_map_iso Φ a b
      have : IsIso (E.inverse.map (Y.obj a) (Y.obj b)) :=
        equivalence_functor_map_iso (reverseEquivalence E) _ _
      change IsIso (Y.map a b ≫ E.inverse.map (Y.obj a) (Y.obj b))
      infer_instance
    · refine cocontinuous_comp (arity_cocontinuous Φ) ?_
      intro J _ U _ T x c hc
      exact ⟨mapFamily E.inverse c, equivalence_preserves (reverseEquivalence E) hc,
        mapFamily_leg _ c⟩
    · intro a
      exact presentable_of_equivalence (reverseEquivalence E) (arity_presentable Φ a)
    · intro x
      let P : M := E.functor.obj x
      let W := WeightClassSpec.liftWeight P.obj.toEnrichedFunctor
      obtain ⟨hW, c, hc⟩ := arity_density Φ hA hD P
      let q := mapCocone E.inverse c
      have hq := equivalence_preserves (reverseEquivalence E) hc
      let e := E.unitIso.forget.symm.app (ForgetEnrichment.of V x)
      have h : ∃ p : Cocone W I x, IsColimit p :=
        ⟨changeVertex q e.hom, isUniversal_changeVertex q e hq⟩
      refine ⟨A, inferInstance, W, EnrichedFunctor.id V A, hW, ?_⟩
      rw [id_comp_functor]
      exact h

end TopicsUA.WeightedArityExistence

universe v8_closure_d3b94cdb896f0c59_u0 v8_closure_d3b94cdb896f0c59_u1 v8_closure_d3b94cdb896f0c59_u2 v8_closure_d3b94cdb896f0c59_u3
theorem _root_.«TopicsUA».«WeightedArityExistence».«arityExistence» : _root_.«TopicsUA».«WeightedArityExistenceSpec».«ArityExistence».{v8_closure_d3b94cdb896f0c59_u0, v8_closure_d3b94cdb896f0c59_u1, v8_closure_d3b94cdb896f0c59_u2, v8_closure_d3b94cdb896f0c59_u3} :=
  @_root_.«TopicsUA».«WeightedArityExistence».«arityExistence_conditional».{v8_closure_d3b94cdb896f0c59_u0, v8_closure_d3b94cdb896f0c59_u1, v8_closure_d3b94cdb896f0c59_u2, v8_closure_d3b94cdb896f0c59_u3} (@_root_.«TopicsUA».«ContinuousFunctorReflection».«reflection».{v8_closure_d3b94cdb896f0c59_u0, v8_closure_d3b94cdb896f0c59_u1, v8_closure_d3b94cdb896f0c59_u2})

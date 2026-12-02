import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityNerve
import Batteries.Tactic.OpenPrivate

/-! The restricted enriched Yoneda nerve and its weighted realizations. -/

noncomputable section

namespace TopicsUA.WeightedArityNerve

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry curry' uncurry')
open WeightedLimits WeightedLimitsSpec WeightedArityNerveSpec

open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private family_ext naturality_iff isoOfComponents from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

set_option backward.isDefEq.respectTransparency false

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A J : Type i} [EnrichedCategory V A] [EnrichedCategory V J]
  {K : Type u} [EnrichedCategory V K]

/-- The nerve sends an object to the presheaf of arrows from the chosen arities. -/
abbrev nerve (incl : EnrichedFunctor V A K) :
    EnrichedFunctor V K (EnrichedPresheaf V A) :=
  coconeDiagram incl

theorem nerveConstruction : NerveConstruction.{w, v, i, u} := by
  intro V _ _ _ A _ K _ ops incl
  cases ops_unique ops
  exact ⟨nerve incl, fun _ ↦ rfl, fun x y a ↦
    heq_of_eq (sectionsFunctor_map_π (opposite incl) x y a)⟩

@[simp]
theorem evaluationCocone_leg (incl : EnrichedFunctor V A K) (x : K) (a : Aᵒᵖ) :
    leg (evaluationCocone incl x) a = 𝟙 (incl.obj a.unop ⟶[V] x) := by
  have h := MonoidalClosed.curry'_id (incl.obj a.unop ⟶[V] x)
  exact (congrArg uncurry' h).symm.trans (MonoidalClosed.uncurry'_curry' _)


/-- Pointwise computation of weighted colimits reduces preservation by the nerve to
preservation by the representable functors from each arity. -/
theorem nerve_accessible (Φ : WeightClass.{w, v, i} V) (incl : EnrichedFunctor V A K)
    (h : ∀ a : A, WeightClass.Presentable Φ (incl.obj a)) :
    WeightClass.Accessible Φ (nerve incl) := by
  intro J _ W hW H
  apply (preservesColimit_iff (nerve incl) W H).2
  intro x c hc
  apply (EnrichedPointwise.isColimit_iff_evaluation _).2
  intro a
  let E := NaturalHom.evaluation (V := V) (C := V) a
  have hmap := (preservesColimit_iff (homFrom (incl.obj a.unop)) W H).1
    (h a.unop W hW H) x c hc
  have hDiag : (H.comp V (nerve incl)).comp V E = H.comp V (homFrom (incl.obj a.unop)) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    rw [eqToHom_refl, Category.comp_id]
    change (H.map j k ≫ (nerve incl).map _ _) ≫
      NaturalHom.π (nervePresheaf incl (H.obj j)) (nervePresheaf incl (H.obj k)) a = _
    rw [Category.assoc, sectionsFunctor_map_π]
    rfl
  have heval : ∃ q : Cocone W ((H.comp V (nerve incl)).comp V E) (incl.obj a.unop ⟶[V] x),
      IsColimit q ∧ ∀ j : Jᵒᵖ, HEq (leg q j)
        (leg c j ≫ (homFrom (incl.obj a.unop)).map (H.obj j.unop) x) := by
    rw [hDiag]
    exact ⟨_, hmap, fun j ↦ heq_of_eq (mapCocone_leg _ c j)⟩
  obtain ⟨q, hq, hlegs⟩ := heval
  have hqeq : q = mapCocone E (mapCocone (nerve incl) c) := by
    apply family_ext
    intro j
    change leg q j = leg (mapCocone E (mapCocone (nerve incl) c)) j
    rw [eq_of_heq (hlegs j), mapCocone_leg, mapCocone_leg, Category.assoc]
    exact congrArg (leg c j ≫ ·) (sectionsFunctor_map_π (opposite incl) (H.obj j.unop) x a).symm
  exact hqeq ▸ hq

section RepresentableLimits

private theorem proj_cast {U P Q : EnrichedFunctor V J V} (h : P = Q) (d : J) :
    HEq (eqToHom (congrArg (NaturalHom.obj U) h) ≫ NaturalHom.π U Q d) (NaturalHom.π U P d) := by
  subst Q
  rw [eqToHom_refl, Category.id_comp]

private theorem leg_cast {U P Q : EnrichedFunctor V J V} (h : P = Q)
    (c : StrictNatTrans U P) (d : J) :
    HEq (uncurry' ((h ▸ c : StrictNatTrans U Q).app d)) (uncurry' (c.app d)) := by
  subst Q
  rfl

private theorem doubleOpp_comp {C : Type*} [EnrichedCategory V C] (a b c : C) :
    eComp V (op (op a)) (op (op b)) (op (op c)) = eComp V a b c := by
  simp only [eComp_op_eq]
  exact SymmetricCategory.symmetry_assoc _ _ _

private theorem homFrom_preservesLimit (a : K) (U : EnrichedFunctor V J V)
    (H : EnrichedFunctor V J K) : PreservesLimit (homFrom a) U H := by
  apply (preservesLimit_iff _ _ _).2
  intro x c hc
  let G := H.comp V (homFrom a)
  let q := EnrichedTensorCoend.cone U G
  have hG : sections (doubleOpposite H) (op a) = G := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    rw [eqToHom_refl, Category.comp_id]
    change H.map j k ≫ curry (eComp V (op (op a)) (op (op (H.obj j))) (op (op (H.obj k)))) =
      H.map j k ≫ curry (eComp V a (H.obj j) (H.obj k))
    rw [doubleOpp_comp]
  let k : (a ⟶[V] x) ⟶ NaturalHom.obj U G :=
    limitComparison c a ≫ eqToHom (congrArg (NaturalHom.obj U) hG)
  have := (isWeightedLimit_iff c).1 hc a
  have : IsIso k := by dsimp [k]; infer_instance
  let e : ForgetEnrichment.of V (op (NaturalHom.obj U G)) ≅
      ForgetEnrichment.of V (op (a ⟶[V] x)) :=
    (ForgetEnrichment.equivInverse V Vᵒᵖ).mapIso (asIso k).op
  have hq : IsLimit q := EnrichedTensorCoend.isLimit_cone _ _
  have h : changeVertex (x' := op (a ⟶[V] x)) q e.hom = mapCone (homFrom a) c := by
    apply family_ext
    intro d
    change leg (changeVertex (x' := op (a ⟶[V] x)) q e.hom) d =
      leg (mapCone (homFrom a) c) d
    rw [changeVertex_leg, mapCone_leg, EnrichedTensorCoend.cone_leg]
    have hw : eHomWhiskerLeft V (ForgetEnrichment.of V (op (G.obj d))) e.hom =
        eHomWhiskerRight V k (G.obj d) := by
      change (ρ_ _).inv ≫ _ ◁ curry' k ≫ eComp V (op (G.obj d))
        (op (NaturalHom.obj U G)) (op (a ⟶[V] x)) = _
      rw [eComp_op_eq]
      change (ρ_ _).inv ≫ ((ihom (NaturalHom.obj U G)).obj (G.obj d)) ◁ curry' k ≫
          (β_ ((ihom (NaturalHom.obj U G)).obj (G.obj d)) ((ihom (a ⟶[V] x)).obj (NaturalHom.obj U G))).hom ≫ _ = _
      rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc]
      rfl
    change _ ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (op (G.obj d))) e.hom = _
    rw [hw, MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    apply MonoidalClosed.uncurry_injective
    change uncurry (curry ((β_ (NaturalHom.obj U G) (U.obj d)).hom ≫
      uncurry (NaturalHom.π U G d)) ≫ (MonoidalClosed.pre k).app (G.obj d)) =
      uncurry (leg c d ≫ curry (eComp V a x (H.obj d)))
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left]
    have hk : k ≫ NaturalHom.π U G d =
        curry (leg c d ▷ (a ⟶[V] x) ≫ (β_ (x ⟶[V] H.obj d) (a ⟶[V] x)).hom ≫ eComp V a x (H.obj d)) :=
      by
        dsimp only [k]
        rw [Category.assoc]
        rw [eq_of_heq (proj_cast (U := U) hG d)]
        exact limitComparison_π c a d
    rw [hk, MonoidalClosed.uncurry_curry]
    change (β_ (a ⟶[V] x) (U.obj d)).hom ≫ leg c d ▷ (a ⟶[V] x) ≫
      (β_ (x ⟶[V] H.obj d) (a ⟶[V] x)).hom ≫ eComp V a x (H.obj d) = _
    have hb := (braiding_naturality_right_assoc (a ⟶[V] x) (leg c d)
      ((β_ (x ⟶[V] H.obj d) (a ⟶[V] x)).hom ≫ eComp V a x (H.obj d))).symm
    change _ ≫ _ ≫ _ ≫ _ = _
    exact hb.trans (congrArg ((a ⟶[V] x) ◁ leg c d ≫ ·)
      (SymmetricCategory.symmetry_assoc (a ⟶[V] x) (x ⟶[V] H.obj d) _))
  rw [← h]
  exact isUniversal_changeVertex q e hq

private theorem dualSections_eq {C : Type*} [EnrichedCategory V C]
    (H : EnrichedFunctor V J Cᵒᵖ) (y : C) :
    sections (doubleOpposite H) (op (op y)) = sections H y := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro d e
  rw [eqToHom_refl, Category.comp_id]
  change H.map d e ≫ curry (eComp V (op (op (op y))) (op (op (H.obj d))) (op (op (H.obj e)))) =
    H.map d e ≫ curry (eComp V (op y) (H.obj d) (H.obj e))
  rw [doubleOpp_comp]

private theorem dualLegs {C : Type*} [EnrichedCategory V C] {U : EnrichedFunctor V J V}
    {H : EnrichedFunctor V J Cᵒᵖ} {x : C}
    (p : SectionCone U H x) (q : Cone U H (op x))
    (h : ∀ j, leg p j = leg q j) :
    IsUniversal p ↔ IsLimit q := by
  rw [isUniversal_iff p]
  change _ ↔ IsWeightedLimit q
  rw [isWeightedLimit_iff q]
  have hcomp (y : C) :
      comparison q (op (op y)) ≫ eqToHom (congrArg (NaturalHom.obj U) (dualSections_eq H y)) =
        comparison p y := by
    apply NaturalHom.hom_ext
    intro d
    rw [Category.assoc, eq_of_heq (proj_cast (U := U) (dualSections_eq H y) d)]
    have hq := comparison_spec q (op (op y)) d
    have hp := comparison_spec p y d
    refine hq.trans (?_ : component q (op (op y)) d = component p y d) |>.trans hp.symm
    change curry (leg q d ▷ (x ⟶[V] y) ≫
      eComp V (op (op (H.obj d).unop)) (op (op x)) (op (op y))) =
      curry (leg p d ▷ (x ⟶[V] y) ≫ eComp V (H.obj d).unop x y)
    rw [← h, doubleOpp_comp]
  constructor
  · intro hp y
    have := hp y.unop
    have : IsIso (comparison q (op y) ≫
        eqToHom (congrArg (NaturalHom.obj U) (dualSections_eq H y.unop))) := by
      rw [show y = op y.unop from rfl, hcomp]
      infer_instance
    exact IsIso.of_isIso_comp_right (comparison q (op y))
      (eqToHom (congrArg (NaturalHom.obj U) (dualSections_eq H y.unop)))
  · intro hq y
    have := hq (op y)
    rw [← hcomp]
    infer_instance

private theorem opposite_preserves (Φ : WeightClass.{w, v, i} V)
    (incl : EnrichedFunctor V A K) (hi : WeightClass.Cocontinuous Φ incl) :
    WeightClass.Continuous Φ (opposite incl) := by
  intro J _ U hU H
  apply (preservesLimit_iff _ _ _).2
  intro x c hc
  let p : SectionCone U H x.unop := by
    change StrictNatTrans U (sections H x.unop)
    exact (dualSections_eq H x.unop) ▸ c
  have hp (j : J) : leg p j = leg c j := by
    exact eq_of_heq (leg_cast (dualSections_eq H x.unop) c j)
  obtain ⟨p', hp', hl⟩ := hi U hU H x.unop p ((dualLegs p c hp).2 hc)
  apply (dualLegs p' (mapCone (opposite incl) c) _).1 hp'
  intro d
  rw [hl, mapCone_leg, hp]
  rfl

theorem nerveContinuity : NerveContinuity.{w, v, i, u} := by
  intro V _ _ _ A _ K _ Φ incl hi x J _ U hU H
  apply (preservesLimit_iff _ _ _).2
  intro l c hc
  have h₁ := (preservesLimit_iff (opposite incl) U H).1 ((opposite_preserves Φ incl hi) U hU H) l c hc
  have h₂ := (preservesLimit_iff (homTo x) U (H.comp V (opposite incl))).1
    (homFrom_preservesLimit (op x) U (H.comp V (opposite incl))) _ _ h₁
  let G := (H.comp V (opposite incl)).comp V (homTo x)
  let G' := H.comp V (nervePresheaf incl x)
  have hG : G = G' := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro d e
    simp only [eqToHom_refl, Category.comp_id]
    exact Category.assoc _ _ _
  have heval : ∃ q : Cone U G' ((nervePresheaf incl x).obj l),
      IsLimit q ∧ ∀ j, HEq (leg q j)
        (leg (mapCone (homTo x) (mapCone (opposite incl) c)) j) := by
    rw [← hG]
    exact ⟨_, h₂, fun _ ↦ HEq.rfl⟩
  obtain ⟨q, hq, hl⟩ := heval
  have he : q = mapCone (nervePresheaf incl x) c := by
    apply family_ext
    intro d
    change leg q d = leg (mapCone (nervePresheaf incl x) c) d
    rw [eq_of_heq (hl d), mapCone_leg, mapCone_leg, mapCone_leg, Category.assoc]
    rfl
  exact he ▸ hq

end RepresentableLimits


section Realization

open private eComp_precomp eComp_middle eId_precomp eId_postcomp eComp_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

variable (incl : EnrichedFunctor V A K)
variable (L₀ : EnrichedPresheaf V A → K)
variable (c : ∀ F : EnrichedPresheaf V A, Cocone F.toEnrichedFunctor incl (L₀ F))
variable (hc : ∀ F, IsColimit (c F))

private abbrev colimitUnit (F : EnrichedPresheaf V A) : 𝟙_ V ⟶ F ⟶[V] (nerve incl).obj (L₀ F) :=
  NaturalHom.strictEquiv _ _ (c F)

private def realizationMap (F G : EnrichedPresheaf V A) :
    (F ⟶[V] G) ⟶ (L₀ F ⟶[V] L₀ G) :=
  letI := (isUniversal_iff (c F)).1 (hc F) (L₀ G)
  enrichedPostcomp F (colimitUnit incl L₀ c G) ≫ inv (comparison (c F) (L₀ G))

@[reassoc]
private theorem realizationMap_comparison (F G : EnrichedPresheaf V A) :
    realizationMap incl L₀ c hc F G ≫ comparison (c F) (L₀ G) =
      enrichedPostcomp F (colimitUnit incl L₀ c G) := by
  have := (isUniversal_iff (c F)).1 (hc F) (L₀ G)
  simp only [realizationMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

@[reassoc]
private theorem comparison_post (F : EnrichedPresheaf V A) (y z : K) :
    eComp V (L₀ F) y z ≫ comparison (c F) z =
      (comparison (c F) y ⊗ₘ (nerve incl).map y z) ≫ eComp V F ((nerve incl).obj y) ((nerve incl).obj z) := by
  change eComp V (L₀ F) y z ≫ (nerve incl).map (L₀ F) z ≫ enrichedPrecomp (colimitUnit incl L₀ c F) ((nerve incl).obj z) =
    (((nerve incl).map (L₀ F) y ≫ enrichedPrecomp (colimitUnit incl L₀ c F) ((nerve incl).obj y)) ⊗ₘ (nerve incl).map y z) ≫ _
  rw [(nerve incl).map_comp_assoc, eComp_precomp, tensorHom_comp_whiskerRight_assoc]

@[reassoc]
private theorem comparison_pre (F G : EnrichedPresheaf V A) (y : K) :
    realizationMap incl L₀ c hc F G ▷ (L₀ G ⟶[V] y) ≫
      eComp V (L₀ F) (L₀ G) y ≫ comparison (c F) y =
    (F ⟶[V] G) ◁ comparison (c G) y ≫ eComp V F G ((nerve incl).obj y) := by
  rw [comparison_post, whiskerRight_comp_tensorHom_assoc, realizationMap_comparison]
  let f := colimitUnit incl L₀ c G
  let g := (nerve incl).map (L₀ G) y
  change (enrichedPostcomp F f ⊗ₘ g) ≫ eComp V F ((nerve incl).obj (L₀ G)) ((nerve incl).obj y) =
    (F ⟶[V] G) ◁ (g ≫ enrichedPrecomp f ((nerve incl).obj y)) ≫ eComp V F G ((nerve incl).obj y)
  rw [tensorHom_def', Category.assoc, eComp_middle, whiskerLeft_comp_assoc]

/-- Choose the vertices of the weighted colimits and act by their universal property. -/
def realization : EnrichedFunctor V (EnrichedPresheaf V A) K where
  obj := L₀
  map := realizationMap incl L₀ c hc
  map_id F := by
    have := (isUniversal_iff (c F)).1 (hc F) (L₀ F)
    apply (cancel_mono (comparison (c F) (L₀ F))).1
    rw [Category.assoc, realizationMap_comparison, eId_postcomp]
    change colimitUnit incl L₀ c F = eId V (L₀ F) ≫ (nerve incl).map _ _ ≫
      enrichedPrecomp (colimitUnit incl L₀ c F) _
    rw [(nerve incl).map_id_assoc, eId_precomp]
  map_comp F G H := by
    have := (isUniversal_iff (c F)).1 (hc F) (L₀ H)
    apply (cancel_mono (comparison (c F) (L₀ H))).1
    rw [Category.assoc, realizationMap_comparison]
    rw [tensorHom_def', Category.assoc, Category.assoc]
    erw [comparison_pre, ← whiskerLeft_comp_assoc, realizationMap_comparison]
    exact eComp_postcomp F G (colimitUnit incl L₀ c H)

/-- The weighted colimit comparisons give the enriched realization adjunction. -/
def realizationAdjunction : EnrichedAdjunction (realization incl L₀ c hc) (nerve incl) where
  homIso F x :=
    letI := (isUniversal_iff (c F)).1 (hc F) x
    asIso (comparison (c F) x)
  naturality_left F G x := comparison_pre incl L₀ c hc F G x
  naturality_right F x y := comparison_post incl L₀ c F x y

end Realization


section FullFaithfulness

open private mapHomFrom mapSections precomp_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private comparison_mapFamily from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

variable (incl : EnrichedFunctor V A K)
variable (hi : EnrichedFullyFaithful incl)
include hi

/-- At an arity, the restricted representable is the ordinary enriched Yoneda object. -/
def arityIso (a : A) : StrictNatIso (homTo a) (nervePresheaf incl (incl.obj a)) :=
  isoOfComponents (fun b : Aᵒᵖ ↦ incl.map b.unop a)
    (mapHomFrom (opposite incl) (op a)).naturality
    (fun b ↦ hi b.unop a)

private theorem arityIso_app (a b : A) :
    (arityIso incl hi a).hom.app (op b) = curry' (incl.map b a) :=
  rfl

omit [EnrichedCategory V A] [EnrichedCategory V K] hi in
private theorem uncurry_comp_curry' {P Q R Z : V} (f : P ⟶ Q) (g : Q ⊗ Z ⟶ R) :
    uncurry ((λ_ Z).inv ≫ (curry' f ⊗ₘ curry g) ≫ eComp V P Q R) = f ▷ Z ≫ g := by
  rw [MonoidalClosed.uncurry_natural_left, uncurry_enriched_comp, MonoidalClosed.uncurry_curry,
    triangle_assoc_comp_left_inv_assoc]
  unfold MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_curry, comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight_assoc]

private theorem nerve_map_arity_eq (a : A) (y : K) :
    (nerve incl).map (incl.obj a) y ≫
      eHomWhiskerRight V (arityIso incl hi a).toIso.hom ((nerve incl).obj y) =
      EnrichedYoneda.extension a (nervePresheaf incl y) := by
  let S := nervePresheaf incl y
  let Q := nervePresheaf incl (incl.obj a)
  let f : (incl.obj a ⟶[V] y) ⟶ NaturalHom.obj Q S := (nerve incl).map (incl.obj a) y
  apply NaturalHom.hom_ext
  rintro ⟨b⟩
  simp only [Category.assoc]
  change f ≫ enrichedPrecomp (NaturalHom.strictEquiv _ _ (arityIso incl hi a).hom)
    (StrictEnrichedFunctor.of S) ≫ NaturalHom.π (homTo a) S (op b) =
    EnrichedYoneda.extension a S ≫ NaturalHom.π (homTo a) S (op b)
  have hπ := precomp_π (H := S) (arityIso incl hi a).hom (op b)
  have hY := EnrichedYoneda.extension_π a b S
  rw [hπ, hY]
  have ha := arityIso_app incl hi a b
  rw [ha]
  change f ≫ (λ_ (NaturalHom.obj Q S)).inv ≫
      (curry' (incl.map b a) ⊗ₘ NaturalHom.π Q S (op b)) ≫
      eComp V (b ⟶[V] a) (incl.obj b ⟶[V] incl.obj a) (incl.obj b ⟶[V] y) = _
  rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom_assoc]
  have hf : f ≫ NaturalHom.π Q S (op b) = curry (eComp V (incl.obj b) (incl.obj a) y) :=
    sectionsFunctor_map_π (opposite incl) (incl.obj a) y (op b)
  rw [hf]
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_comp_curry' (incl.map b a) (eComp V (incl.obj b) (incl.obj a) y),
    MonoidalClosed.uncurry_curry]
  change incl.map b a ▷ _ ≫ eComp V (incl.obj b) (incl.obj a) y =
    (β_ (b ⟶[V] a) (incl.obj a ⟶[V] y)).hom ≫ uncurry (S.map (op a) (op b))
  simp only [S, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, eComp_op_eq]
  change _ = (β_ (b ⟶[V] a) (incl.obj a ⟶[V] y)).hom ≫
    (incl.obj a ⟶[V] y) ◁ incl.map b a ≫
    (β_ (incl.obj a ⟶[V] y) (incl.obj b ⟶[V] incl.obj a)).hom ≫ _
  rw [braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]
  rfl

private theorem nerve_map_arity (a : A) (y : K) :
    IsIso ((nerve incl).map (incl.obj a) y) := by
  let α : EnrichedYoneda.representable (V := V) a ≅ (nerve incl).obj (incl.obj a) :=
    (arityIso incl hi a).toIso
  let S := nervePresheaf incl y
  let Q := nervePresheaf incl (incl.obj a)
  let f := (nerve incl).map (incl.obj a) y
  let g := eHomWhiskerRight V α.hom ((nerve incl).obj y)
  have hg : IsIso g := by
    change IsIso ((eHomFunctor V (EnrichedPresheaf V A)).map α.hom.op |>.app ((nerve incl).obj y))
    infer_instance
  have h : f ≫ g = EnrichedYoneda.extension a S := nerve_map_arity_eq incl hi a y
  have : IsIso (f ≫ g) := h ▸ (EnrichedYoneda.evaluation a S).isIso_inv
  exact IsIso.of_isIso_comp_right f g

omit hi in
private theorem fullyFaithful_of_flatPresentations
    (Φ : WeightClass.{w, v, i} V) (hA : ArityHypotheses Φ incl) :
    EnrichedFullyFaithful (nerve incl) := by
  intro x y
  obtain ⟨J, _, W, H, hW, c, hc⟩ := hA.generates x
  let D := opposite (H.comp V incl)
  let F := nerve incl
  have h' := (preservesColimit_iff F W (H.comp V incl)).1
    (nerve_accessible Φ incl hA.presentable W hW _) x c hc
  let he : StrictNatIso (sections D y) (sections (D.comp V (opposite F)) (F.obj y)) :=
    isoOfComponents (fun j ↦ F.map (D.obj j).unop y) (mapSections F D y).naturality
      (fun j ↦ nerve_map_arity incl hA.fullyFaithful (H.obj j.unop) y)
  have heq : (he.toIso.hom : StrictEnrichedFunctor.of (sections D y) ⟶ _) = mapSections F D y := rfl
  have hg : IsIso (eHomWhiskerLeft V (StrictEnrichedFunctor.of W) (mapSections F D y)) := by
    rw [← heq]
    change IsIso (((eHomFunctor V (EnrichedPresheaf V J)).obj
      (op (StrictEnrichedFunctor.of W))).map he.toIso.hom)
    infer_instance
  have := (isUniversal_iff c).1 hc y
  have hm : IsIso (comparison (mapFamily F c) (F.obj y)) :=
    (isUniversal_iff (mapFamily F c)).1 h' (F.obj y)
  have hcomp : IsIso (F.map x y ≫ comparison (mapFamily F c) (F.obj y)) := by
    rw [comparison_mapFamily]
    infer_instance
  exact IsIso.of_isIso_comp_right (F.map x y) (comparison (mapFamily F c) (F.obj y))

omit [EnrichedCategory V A] hi in
/-- A fully faithful enriched functor reflects universality of weighted families. -/
private theorem isUniversal_of_image {C : Type*} [EnrichedCategory V C]
    (F : EnrichedFunctor V K C) (hF : EnrichedFullyFaithful F)
    {U : EnrichedFunctor V J V} {T : EnrichedFunctor V J Kᵒᵖ} {x : K}
    (c : SectionCone U T x) (hc : IsUniversal (mapFamily F c)) : IsUniversal c := by
  apply (isUniversal_iff c).2
  intro y
  let t : StrictNatIso (sections T y) (sections (T.comp V (opposite F)) (F.obj y)) :=
    isoOfComponents (fun d ↦ F.map (T.obj d).unop y) (mapSections F T y).naturality
      (fun d ↦ hF (T.obj d).unop y)
  let e := t.toIso
  have hE : IsIso (eHomWhiskerLeft V (StrictEnrichedFunctor.of U) (mapSections F T y)) := by
    change IsIso (((eHomFunctor V (EnrichedFunctorCategory V J V)).obj
      (op (StrictEnrichedFunctor.of U))).map e.hom)
    infer_instance
  have : IsIso (F.map x y) := hF x y
  have := (isUniversal_iff (mapFamily F c)).1 hc (F.obj y)
  have h : IsIso (comparison c y ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of U) (mapSections F T y)) := by
    rw [← comparison_mapFamily]
    infer_instance
  exact IsIso.of_isIso_comp_right (comparison c y)
    (eHomWhiskerLeft V (StrictEnrichedFunctor.of U) (mapSections F T y))

end FullFaithfulness


section DiagramIso

open private precomp_π postcomp_π whiskerIso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private theorem op_postcomp {C : Type*} [EnrichedCategory V C] (a b c : C)
    (f : 𝟙_ V ⟶ c ⟶[V] b) :
    enrichedPostcomp (op a) (Y := op b) (Z := op c) f = enrichedPrecomp f a := by
  change (ρ_ (b ⟶[V] a)).inv ≫ (b ⟶[V] a) ◁ f ≫ eComp V (op a) (op b) (op c) =
    (λ_ (b ⟶[V] a)).inv ≫ f ▷ (b ⟶[V] a) ≫ eComp V c b a
  simp only [eComp_op_eq, Category.assoc, braiding_naturality_right_assoc,
    braiding_tensorUnit_right, Iso.inv_hom_id_assoc]

private theorem op_precomp {C : Type*} [EnrichedCategory V C] (a b c : C)
    (f : 𝟙_ V ⟶ b ⟶[V] a) :
    enrichedPrecomp (X := op a) (Y := op b) f (op c) = enrichedPostcomp c f := by
  change (λ_ (c ⟶[V] b)).inv ≫ f ▷ (c ⟶[V] b) ≫ eComp V (op a) (op b) (op c) =
    (ρ_ (c ⟶[V] b)).inv ≫ (c ⟶[V] b) ◁ f ≫ eComp V c b a
  simp only [eComp_op_eq, Category.assoc, braiding_naturality_left_assoc,
    braiding_tensorUnit_left, Iso.inv_hom_id_assoc]

private def isoOfOrdinaryComponents {C E : Type*} [EnrichedCategory V C]
    [Category E] [EnrichedOrdinaryCategory V E] {F G : EnrichedFunctor V C E}
    (e : ∀ x, F.obj x ≅ G.obj x)
    (h : StrictNaturality F G (fun x ↦ eHomEquiv V (e x).hom)) : StrictNatIso F G where
  hom := ⟨_, h⟩
  inv := ⟨fun x ↦ eHomEquiv V (e x).inv, by
    intro x y
    have he : IsIso (eHomWhiskerLeft V (G.obj x) (e y).hom) := by
      change IsIso (((eHomFunctor V E).obj (op (G.obj x))).map (e y).hom)
      infer_instance
    change G.map x y ≫ eHomWhiskerLeft V (G.obj x) (e y).inv =
      F.map x y ≫ eHomWhiskerRight V (e x).inv (F.obj y)
    refine (cancel_mono (eHomWhiskerLeft V (G.obj x) (e y).hom)).1 ?_
    have hh : F.map x y ≫ eHomWhiskerLeft V (F.obj x) (e y).hom =
        G.map x y ≫ eHomWhiskerRight V (e x).hom (G.obj y) := h x y
    rw [Category.assoc, ← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id, Category.comp_id,
      Category.assoc, ← eHom_whisker_exchange, ← Category.assoc, hh, Category.assoc,
      ← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id, Category.comp_id]⟩
  hom_inv_id := by
    apply StrictNatTrans.ext
    funext x
    change (λ_ (𝟙_ V)).inv ≫ (eHomEquiv V (e x).hom ⊗ₘ eHomEquiv V (e x).inv) ≫ _ = eId V (F.obj x)
    rw [← eHomEquiv_comp, Iso.hom_inv_id, eHomEquiv_id]
  inv_hom_id := by
    apply StrictNatTrans.ext
    funext x
    change (λ_ (𝟙_ V)).inv ≫ (eHomEquiv V (e x).inv ⊗ₘ eHomEquiv V (e x).hom) ≫ _ = eId V (G.obj x)
    rw [← eHomEquiv_comp, Iso.inv_hom_id, eHomEquiv_id]

private def oppositeIso {C E : Type*} [EnrichedCategory V C]
    [Category E] [EnrichedOrdinaryCategory V E] {F G : EnrichedFunctor V C E}
    (e : ∀ x, F.obj x ≅ G.obj x)
    (h : StrictNaturality F G (fun x ↦ eHomEquiv V (e x).hom)) :
    StrictNatIso (opposite G) (opposite F) := by
  let t (x : Cᵒᵖ) : (opposite G).obj x ≅ (opposite F).obj x := (e x.unop).op
  apply isoOfOrdinaryComponents t
  intro x y
  change G.map y.unop x.unop ≫ enrichedPostcomp (op (G.obj x.unop))
      (Y := op (G.obj y.unop)) (Z := op (F.obj y.unop)) ((eHomEquiv V (C := E)) (e y.unop).hom) =
    F.map y.unop x.unop ≫ enrichedPrecomp (X := op (G.obj x.unop)) (Y := op (F.obj x.unop))
      ((eHomEquiv V (C := E)) (e x.unop).hom) (op (F.obj y.unop))
  rw [op_postcomp, op_precomp]
  exact (h y.unop x.unop).symm

variable (incl : EnrichedFunctor V A K) (hi : EnrichedFullyFaithful incl)

private theorem yonedaNerveNaturality :
    StrictNaturality (EnrichedYoneda.embedding (V := V) (A := A)) (incl.comp V (nerve incl))
      (fun a ↦ NaturalHom.strictEquiv _ _ (arityIso incl hi a).hom) := by
  let e (a : A) := (arityIso incl hi a).toIso
  intro a b
  apply NaturalHom.hom_ext
  rintro ⟨d⟩
  simp only [Category.assoc]
  change EnrichedYoneda.embedding.map a b ≫
      eHomWhiskerLeft V (EnrichedYoneda.representable a) (e b).hom ≫
        NaturalHom.π (homTo a) (nervePresheaf incl (incl.obj b)) (op d) =
    (incl.map a b ≫ (nerve incl).map (incl.obj a) (incl.obj b)) ≫
      enrichedPrecomp (NaturalHom.strictEquiv _ _ (arityIso incl hi a).hom) ((nerve incl).obj (incl.obj b)) ≫
        NaturalHom.π (homTo a) (nervePresheaf incl (incl.obj b)) (op d)
  erw [postcomp_π, ← Category.assoc (EnrichedYoneda.embedding.map a b),
    EnrichedYoneda.embedding_map_π, precomp_π]
  have he : (e b).hom.app (op d) = curry' (incl.map d b) := rfl
  erw [he, MonoidalClosed.uncurry'_curry', arityIso_app]
  let Q := nervePresheaf incl (incl.obj a)
  let S := nervePresheaf incl (incl.obj b)
  change curry (eComp V d a b) ≫ (ihom (d ⟶[V] a)).map (incl.map d b) =
    (incl.map a b ≫ (nerve incl).map (incl.obj a) (incl.obj b)) ≫
      (λ_ (NaturalHom.obj Q S)).inv ≫ (curry' (incl.map d a) ⊗ₘ NaturalHom.π Q S (op d)) ≫
      eComp V (d ⟶[V] a) (incl.obj d ⟶[V] incl.obj a) (incl.obj d ⟶[V] incl.obj b)
  let f : (incl.obj a ⟶[V] incl.obj b) ⟶ NaturalHom.obj Q S :=
    (nerve incl).map (incl.obj a) (incl.obj b)
  change _ = (incl.map a b ≫ f) ≫ (λ_ _).inv ≫ _ ≫ _
  rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom_assoc]
  rw [Category.assoc]
  have hf : f ≫ NaturalHom.π Q S (op d) = curry (eComp V (incl.obj d) (incl.obj a) (incl.obj b)) :=
    sectionsFunctor_map_π (opposite incl) (incl.obj a) (incl.obj b) (op d)
  rw [hf]
  apply MonoidalClosed.uncurry_injective
  let X := incl.obj d ⟶[V] incl.obj a
  let Y := incl.obj d ⟶[V] incl.obj b
  let Z := a ⟶[V] b
  let M : (X ⊗ (incl.obj a ⟶[V] incl.obj b)) ⟶ Y := eComp V (incl.obj d) (incl.obj a) (incl.obj b)
  change uncurry (curry (eComp V d a b) ≫ (ihom (d ⟶[V] a)).map (incl.map d b)) =
    uncurry ((λ_ Z).inv ≫ (curry' (incl.map d a) ⊗ₘ (incl.map a b ≫ curry M)) ≫
      eComp V (d ⟶[V] a) X Y)
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    ← MonoidalClosed.curry_natural_left,
    uncurry_comp_curry' (incl.map d a) (X ◁ incl.map a b ≫ M), incl.map_comp,
    tensorHom_def (incl.map d a) (incl.map a b)]
  exact Category.assoc _ _ _

private def yonedaOppositeIso :
    StrictNatIso (opposite (incl.comp V (nerve incl))) (opposite (EnrichedYoneda.embedding (V := V))) :=
  oppositeIso (fun a ↦ (arityIso incl hi a).toIso) (yonedaNerveNaturality incl hi)

include hi in
private theorem mappedEvaluation_isColimit (x : K) :
    IsColimit (mapCocone (nerve incl) (evaluationCocone incl x)) := by
  let F := (nerve incl).obj x
  let c := EnrichedYoneda.densityCocone F
  let e := yonedaOppositeIso incl hi
  have h : changeDiagram (mapCocone (nerve incl) (evaluationCocone incl x)) e.hom = c := by
    apply family_ext
    rintro ⟨a⟩
    change leg (changeDiagram (mapCocone (nerve incl) (evaluationCocone incl x)) e.hom) (op a) =
      leg c (op a)
    rw [changeDiagram_leg, mapCocone_leg, evaluationCocone_leg]
    change (𝟙 _ ≫ (nerve incl).map (incl.obj a) x) ≫
      eHomWhiskerRight V (arityIso incl hi a).toIso.hom F = leg c (op a)
    rw [Category.id_comp]
    exact (nerve_map_arity_eq incl hi a x).trans (EnrichedYoneda.densityCocone_leg F a).symm
  let p := mapCocone (nerve incl) (evaluationCocone incl x)
  apply (isUniversal_iff p).2
  intro G
  let e' := (whiskerIso e (homTo G)).toIso
  have hh : IsIso (comparison (changeDiagram p e.hom) G) := by
    rw [h]
    exact (isUniversal_iff c).1 (EnrichedYoneda.isColimit_densityCocone F) G
  have hE : IsIso (eHomWhiskerLeft V F e'.hom) := by
    change IsIso (((eHomFunctor V (EnrichedPresheaf V A)).obj (op F)).map e'.hom)
    infer_instance
  rw [comparison_changeDiagram] at hh
  change IsIso (comparison p G ≫ eHomWhiskerLeft V F e'.hom) at hh
  exact IsIso.of_isIso_comp_right (comparison p G) (eHomWhiskerLeft V F e'.hom)

end DiagramIso


section TransportContinuity

private theorem preservesLimit_of_iso {C : Type*} [EnrichedCategory V C]
    {F G : EnrichedFunctor V C V}
    (e : ∀ x, F.obj x ≅ G.obj x)
    (he : StrictNaturality F G (fun x ↦ curry' (e x).hom))
    (U : EnrichedFunctor V J V) (H : EnrichedFunctor V J C)
    (hF : PreservesLimit F U H) : PreservesLimit G U H := by
  apply (preservesLimit_iff G U H).2
  intro x c hc
  let f := mapCone F c
  let h (j : J) : (doubleOpposite (H.comp V F)).obj j ≅ (doubleOpposite (H.comp V G)).obj j :=
    (e (H.obj j)).op.op
  have hs : StrictNaturality (doubleOpposite (H.comp V F)) (doubleOpposite (H.comp V G))
      (fun j ↦ eHomEquiv V (h j).hom) := by
    intro a b
    change (H.map a b ≫ F.map (H.obj a) (H.obj b)) ≫
        enrichedPostcomp (V := V) (op (op (F.obj (H.obj a))))
          (Y := op (op (F.obj (H.obj b)))) (Z := op (op (G.obj (H.obj b)))) (curry' (e (H.obj b)).hom) =
      (H.map a b ≫ G.map (H.obj a) (H.obj b)) ≫
        enrichedPrecomp (V := V) (X := op (op (F.obj (H.obj a)))) (Y := op (op (G.obj (H.obj a))))
          (curry' (e (H.obj a)).hom) (op (op (G.obj (H.obj b))))
    have h₁ := op_postcomp (V := V) (op (F.obj (H.obj a))) (op (F.obj (H.obj b)))
      (op (G.obj (H.obj b))) (curry' (e (H.obj b)).hom)
    have h₂ := op_precomp (V := V) (G.obj (H.obj b)) (F.obj (H.obj b))
      (F.obj (H.obj a)) (curry' (e (H.obj b)).hom)
    have h₃ := op_precomp (V := V) (op (F.obj (H.obj a))) (op (G.obj (H.obj a)))
      (op (G.obj (H.obj b))) (curry' (e (H.obj a)).hom)
    have h₄ := op_postcomp (V := V) (G.obj (H.obj b)) (G.obj (H.obj a))
      (F.obj (H.obj a)) (curry' (e (H.obj a)).hom)
    rw [h₁, h₂, h₃, h₄]
    simpa only [Category.assoc] using congrArg (H.map a b ≫ ·) (he (H.obj a) (H.obj b))
  let t := isoOfOrdinaryComponents h hs
  let v : ForgetEnrichment.of V (op (F.obj x)) ≅ ForgetEnrichment.of V (op (G.obj x)) :=
    (ForgetEnrichment.equivInverse V Vᵒᵖ).mapIso (e x).op.symm
  have hq := isUniversal_changeVertex (changeDiagram f t.hom) v
    (isUniversal_changeDiagram f t ((preservesLimit_iff F U H).1 hF x c hc))
  have eq : changeVertex (x' := op (G.obj x)) (changeDiagram f t.hom) v.hom = mapCone G c := by
    apply family_ext
    intro j
    change leg (changeVertex (x' := op (G.obj x)) (changeDiagram f t.hom) v.hom) j =
      leg (mapCone G c) j
    rw [changeVertex_leg, changeDiagram_leg, mapCone_leg, mapCone_leg]
    change ((leg c j ≫ F.map x (H.obj j)) ≫ enrichedPrecomp
        (X := op (G.obj (H.obj j))) (Y := op (F.obj (H.obj j)))
        (curry' (e (H.obj j)).hom) (op (F.obj x))) ≫
        enrichedPostcomp (op (G.obj (H.obj j))) (Y := op (F.obj x)) (Z := op (G.obj x))
          (curry' (e x).inv) =
      leg c j ≫ G.map x (H.obj j)
    let l : U.obj j ⟶ x ⟶[V] H.obj j := leg c j
    have hp := op_precomp (V := V) (G.obj (H.obj j)) (F.obj (H.obj j)) (F.obj x)
      (curry' (e (H.obj j)).hom)
    have hq := op_postcomp (V := V) (G.obj (H.obj j)) (F.obj x) (G.obj x) (curry' (e x).inv)
    change ((l ≫ F.map x (H.obj j)) ≫ _) ≫ _ = l ≫ G.map x (H.obj j)
    rw [hp, hq]
    rw [Category.assoc, Category.assoc, ← Category.assoc (F.map x (H.obj j)), he x (H.obj j)]
    rw [Category.assoc]
    change l ≫ G.map x (H.obj j) ≫ eHomWhiskerRight V (e x).hom _ ≫
      eHomWhiskerRight V (e x).inv _ = l ≫ G.map x (H.obj j)
    rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id, Category.comp_id]
  exact eq ▸ hq

private theorem preservesLimit_comp {C E L : Type*} [EnrichedCategory V C] [EnrichedCategory V E]
    [EnrichedCategory V L] (F : EnrichedFunctor V C E) (G : EnrichedFunctor V E L)
    (U : EnrichedFunctor V J V) (H : EnrichedFunctor V J C)
    (hF : PreservesLimit F U H) (hG : PreservesLimit G U (H.comp V F)) :
    PreservesLimit (F.comp V G) U H := by
  intro x c hc
  obtain ⟨p, hp, hl⟩ := hF x c hc
  obtain ⟨q, hq, hm⟩ := hG (F.obj x) p hp
  have hD : (H.comp V F).comp V G = H.comp V (F.comp V G) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro d e
    simp only [eqToHom_refl, Category.comp_id]
    exact Category.assoc _ _ _
  have he : ∃ q' : Cone U ((H.comp V F).comp V G) ((F.comp V G).obj x), IsLimit q' ∧
      ∀ j, HEq (leg q' j) (leg c j ≫ (F.comp V G).map x (H.obj j)) := by
    refine ⟨q, hq, fun j ↦ heq_of_eq ?_⟩
    rw [hm, hl, Category.assoc]
    rfl
  rw [hD] at he
  obtain ⟨q', hq', hl'⟩ := he
  exact ⟨q', hq', fun j ↦ eq_of_heq (hl' j)⟩

end TransportContinuity

section FlatWeights

open EnrichedTensorCoend (coend ι)
open EnrichedTensorCoendSpec (presentation)
open private colimitAction colimitAction_ι from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private abbrev doubl (a : A) : Aᵒᵖᵒᵖ := op (op a)

private def doubleUnop : EnrichedFunctor V Aᵒᵖᵒᵖ A where
  obj a := a.unop.unop
  map _ _ := 𝟙 _
  map_id a := Category.comp_id _
  map_comp a b c := by
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    exact doubleOpp_comp a.unop.unop b.unop.unop c.unop.unop

variable (W : EnrichedFunctor V Aᵒᵖ V)

private abbrev liftedWeight : EnrichedFunctor V (Aᵒᵖᵒᵖ)ᵒᵖ V :=
  WeightClassSpec.liftWeight W

private abbrev liftDiagram (P : EnrichedFunctor V A V) :=
  (doubleUnop (V := V) (A := A)).comp V P

private theorem liftDiagram_map (P : EnrichedFunctor V A V) (a b : Aᵒᵖᵒᵖ) :
    (liftDiagram P).map a b = P.map a.unop.unop b.unop.unop := Category.id_comp _

private theorem coendLift_balanced (P : EnrichedFunctor V A V) (p : A × A) :
    (presentation W P).fst p ≫ ι (liftedWeight W) (liftDiagram P) (doubl p.1) =
      (presentation W P).snd p ≫ ι (liftedWeight W) (liftDiagram P) (doubl p.2) := by
  rcases p with ⟨a, b⟩
  have h := EnrichedTensorCoend.condition (liftedWeight W) (liftDiagram P) (doubl a, doubl b)
  simp only [presentation, liftDiagram_map] at h
  exact h

private theorem coendLiftInv_balanced (P : EnrichedFunctor V A V) (p : Aᵒᵖᵒᵖ × Aᵒᵖᵒᵖ) :
    (presentation (liftedWeight W) (liftDiagram P)).fst p ≫ ι W P p.1.unop.unop =
      (presentation (liftedWeight W) (liftDiagram P)).snd p ≫ ι W P p.2.unop.unop := by
  rcases p with ⟨a, b⟩
  have h := EnrichedTensorCoend.condition W P (a.unop.unop, b.unop.unop)
  simp only [presentation, liftDiagram_map]
  exact h

private def coendLiftIso (P : EnrichedFunctor V A V) :
    coend W P ≅ coend (liftedWeight W) (liftDiagram P) where
  hom := EnrichedTensorCoend.desc (fun a ↦ ι (liftedWeight W) (liftDiagram P) (doubl a))
    (coendLift_balanced W P)
  inv := EnrichedTensorCoend.desc (fun a ↦ ι W P a.unop.unop) (coendLiftInv_balanced W P)
  hom_inv_id := by
    apply EnrichedTensorCoend.hom_ext
    intro a
    simp only [EnrichedTensorCoend.ι_desc_assoc, EnrichedTensorCoend.ι_desc, Category.comp_id]
  inv_hom_id := by
    apply EnrichedTensorCoend.hom_ext
    intro a
    simp only [EnrichedTensorCoend.ι_desc_assoc, EnrichedTensorCoend.ι_desc, Category.comp_id]

@[reassoc]
private theorem coendLiftIso_hom_ι (P : EnrichedFunctor V A V) (a : A) :
    ι W P a ≫ (coendLiftIso W P).hom = ι (liftedWeight W) (liftDiagram P) (doubl a) :=
  EnrichedTensorCoend.ι_desc _ (coendLift_balanced W P) a

private theorem coendLiftNaturality :
    StrictNaturality (WeightClass.colimitOperation W)
      ((EnrichedPointwise.restriction (K := V) (doubleUnop (V := V) (A := A))).comp V
        (WeightClass.colimitOperation (liftedWeight W)))
      (fun P ↦ curry' (coendLiftIso W P.toEnrichedFunctor).hom) := by
  apply (naturality_iff _).2
  intro P Q
  let R := EnrichedPointwise.restriction (K := V) (doubleUnop (V := V) (A := A))
  change uncurry (curry (colimitAction W P Q)) ≫ (coendLiftIso W Q.toEnrichedFunctor).hom =
    (coendLiftIso W P.toEnrichedFunctor).hom ▷ (P ⟶[V] Q) ≫
      uncurry (R.map P Q ≫ curry (colimitAction (liftedWeight W) (R.obj P) (R.obj Q)))
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  apply EnrichedTensorCoend.tensor_hom_ext
  intro a
  rw [MonoidalClosed.uncurry_curry, ← Category.assoc (ι W _ a ▷ _), colimitAction_ι]
  simp only [Category.assoc, coendLiftIso_hom_ι]
  rw [← comp_whiskerRight_assoc, coendLiftIso_hom_ι]
  rw [← whisker_exchange_assoc]
  let P' := R.obj P
  let Q' := R.obj Q
  have hC := colimitAction_ι (liftedWeight W) P' Q' (doubl a)
  let z := R.map P Q
  change _ = (_ ◁ z) ≫
    (ι (liftedWeight W) P'.toEnrichedFunctor (doubl a) ▷ (P' ⟶[V] Q')) ≫
      colimitAction (liftedWeight W) P' Q'
  rw [hC]
  let B := W.obj (op a)
  let X := P.toEnrichedFunctor.obj a
  let p := NaturalHom.π P'.toEnrichedFunctor Q'.toEnrichedFunctor (doubl a)
  let q := ι (liftedWeight W) Q'.toEnrichedFunctor (doubl a)
  change (α_ B X (P ⟶[V] Q)).hom ≫
    B ◁ uncurry (NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor a) ≫ q =
    (B ⊗ X) ◁ z ≫ (α_ B X (P' ⟶[V] Q')).hom ≫ B ◁ uncurry p ≫ q
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  have hp : z ≫ p = NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor a :=
    EnrichedPointwise.restriction_map_π doubleUnop P Q (doubl a)
  rw [hp]

private theorem flat_of_continuous (Φ : WeightClass.{w, v, i} V)
    (hA : WeightClass.Cocomplete Φ A) (hax : WeightClass.AxiomA Φ)
    (hW : WeightClass.Continuous Φ W) : WeightClass.Flat Φ W := by
  have hc : WeightClass.Complete Φ Aᵒᵖ := by
    intro J _ U hU H
    obtain ⟨x, p, hp⟩ := hA U hU H
    let q : Cone U H (op x) := by
      change StrictNatTrans U (sections (doubleOpposite H) (op (op x)))
      exact (dualSections_eq H x).symm ▸ p
    refine ⟨op x, q, (dualLegs p q (fun j ↦ ?_)).1 hp⟩
    exact (eq_of_heq (leg_cast (dualSections_eq H x).symm p j)).symm
  have hflat := hax hc W hW
  have hcont : WeightClass.Continuous Φ (WeightClass.colimitOperation (liftedWeight W)) :=
    @WeightClass.presheafFlat_iff _ _ _ _ _ _ (liftedWeight W) Φ |>.1 hflat
  apply (WeightClass.presheafFlat_iff W Φ).2
  intro J _ U hU H
  let R := EnrichedPointwise.restriction (K := V) (doubleUnop (V := V) (A := A))
  let T := R.comp V (WeightClass.colimitOperation (liftedWeight W))
  apply preservesLimit_of_iso (F := T) (G := WeightClass.colimitOperation W)
    (fun P ↦ (coendLiftIso W P.toEnrichedFunctor).symm)
  · let e : StrictNatIso (WeightClass.colimitOperation W) T :=
      isoOfOrdinaryComponents (fun P ↦ coendLiftIso W P.toEnrichedFunctor)
        (coendLiftNaturality W)
    exact e.inv.naturality
  · exact preservesLimit_comp R (WeightClass.colimitOperation (liftedWeight W)) U H
      (EnrichedPointwise.restriction_preservesLimit (doubleUnop (V := V) (A := A)) H U) (hcont U hU (H.comp V R))

end FlatWeights

section Main

open private changeVertex_comparison from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

variable (incl : EnrichedFunctor V A K)
variable (Φ : WeightClass.{w, v, i} V)
variable (hA : ArityHypotheses Φ incl)

include hA in
/-- The canonical evaluation at each object gives the weighted colimit of the arities. -/
theorem evaluation_isColimit (x : K) : IsColimit (evaluationCocone incl x) :=
  isUniversal_of_image (nerve incl) (fullyFaithful_of_flatPresentations incl Φ hA)
    (evaluationCocone incl x) (mappedEvaluation_isColimit incl hA.fullyFaithful x)

private theorem realizationCounit_isIso
    (L₀ : EnrichedPresheaf V A → K)
    (c : ∀ F : EnrichedPresheaf V A, Cocone F.toEnrichedFunctor incl (L₀ F))
    (hc : ∀ F, IsColimit (c F)) (x : K) (hx : IsColimit (evaluationCocone incl x)) :
    IsIso (ForgetEnrichment.homOf V ((realizationAdjunction incl L₀ c hc).counitApp x)) := by
  let F := (nerve incl).obj x
  obtain ⟨e, he⟩ := EnrichedPointwise.universalVertexIso (c F) (hc F) (evaluationCocone incl x) hx
  have hk := changeVertex_comparison (c F) e.hom
  rw [he] at hk
  have hid : NaturalHom.strictEquiv F.toEnrichedFunctor F.toEnrichedFunctor (evaluationCocone incl x) =
      eId V F := eHomEquiv_id V F
  change NaturalHom.strictEquiv F.toEnrichedFunctor F.toEnrichedFunctor (evaluationCocone incl x) = _ at hk
  rw [hid] at hk
  have hk' : ForgetEnrichment.homTo V e.hom =
      eId V F ≫ ((realizationAdjunction incl L₀ c hc).homIso F x).inv := by
    have := (isUniversal_iff (c F)).1 (hc F) x
    change _ = eId V F ≫ inv (comparison (c F) x)
    rw [hk, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have ha : ForgetEnrichment.homOf V ((realizationAdjunction incl L₀ c hc).counitApp x) = e.hom :=
    (congrArg (ForgetEnrichment.homOf V) hk').symm
  rw [ha]
  infer_instance

include hA in
private theorem repleteImage (hax : WeightClass.AxiomA Φ)
    (hK : SmallWeightedCocomplete (V := V) K) (F : EnrichedPresheaf V A) :
    (∃ x : K, Nonempty (F ≅ (nerve incl).obj x)) ↔ WeightClass.Continuous Φ F.toEnrichedFunctor := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    intro J _ U hU H
    let f := e.inv
    change StrictNatTrans (nervePresheaf incl x) F.toEnrichedFunctor at f
    let t (a : Aᵒᵖ) : (nervePresheaf incl x).obj a ≅ F.toEnrichedFunctor.obj a :=
      (ForgetEnrichment.equivFunctor V V).mapIso
        ((NaturalHom.evaluation (C := V) a).forget.mapIso
          ((ForgetEnrichment.equivInverse V (EnrichedPresheaf V A)).mapIso e.symm))
    have ht (a : Aᵒᵖ) : (t a).hom = uncurry' (f.app a) := by
      change uncurry' (NaturalHom.strictEquiv _ _ f ≫ NaturalHom.π _ _ a) = _
      rw [NaturalHom.strictEquiv_π]
    apply preservesLimit_of_iso t
    · have he (a : Aᵒᵖ) : curry' (t a).hom = f.app a := by rw [ht, MonoidalClosed.curry'_uncurry']
      simpa only [he] using f.naturality
    · exact nerveContinuity Φ incl hA.preservesColimits x U hU H
  · intro hF
    have hf := flat_of_continuous F.toEnrichedFunctor Φ hA.cocomplete hax hF
    obtain ⟨x, c, hc⟩ := hK F.toEnrichedFunctor incl
    have hn := (preservesColimit_iff (nerve incl) F.toEnrichedFunctor incl).1
      (nerve_accessible Φ incl hA.presentable F.toEnrichedFunctor hf incl) x c hc
    let e := yonedaOppositeIso incl hA.fullyFaithful
    have hd := isUniversal_changeDiagram (mapCocone (nerve incl) c) e hn
    obtain ⟨g, _⟩ := EnrichedPointwise.universalVertexIso
      (EnrichedYoneda.densityCocone F) (EnrichedYoneda.isColimit_densityCocone F) _ hd
    exact ⟨x, ⟨(ForgetEnrichment.equivFunctor V (EnrichedPresheaf V A)).mapIso g⟩⟩

end Main

/-- The nerve of any given generating choice of presentable arities. -/
theorem weightedNerve : WeightedNerve.{w, v, i, u} := by
  classical
  intro V _ _ _ A _ K _ Φ ops incl _ _ hax hK hA
  cases ops_unique ops
  have hchoose : ∀ F : EnrichedPresheaf V A, ∃ (x : K) (c : Cocone F.toEnrichedFunctor incl x),
      IsColimit c := fun F ↦ hK F.toEnrichedFunctor incl
  choose L₀ c hc using hchoose
  refine ⟨nerve incl,
    ⟨fun _ ↦ rfl, fun x y a ↦ heq_of_eq (sectionsFunctor_map_π (opposite incl) x y a)⟩,
    ⟨realization incl L₀ c hc, realizationAdjunction incl L₀ c hc, ?_, ?_⟩,
    fullyFaithful_of_flatPresentations incl Φ hA, nerve_accessible Φ incl hA.presentable,
    repleteImage incl Φ hA hax hK, ?_⟩
  · intro F
    exact ⟨c F, hc F, fun x ↦ ⟨comparison (c F) x, comparison_spec (c F) x, HEq.rfl⟩⟩
  · exact realizationCounit_isIso incl L₀ c hc
  · intro x
    exact ⟨flat_of_continuous (nervePresheaf incl x) Φ hA.cocomplete hax
      (nerveContinuity Φ incl hA.preservesColimits x), evaluation_isColimit incl Φ hA x⟩

end TopicsUA.WeightedArityNerve

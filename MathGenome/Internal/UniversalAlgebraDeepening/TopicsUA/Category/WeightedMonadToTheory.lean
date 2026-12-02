import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedMonadToTheory
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedFreeArityAlgebras
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
import Batteries.Tactic.OpenPrivate

/-! A monad gives an enriched Lawvere theory on the fixed arity labels. -/

noncomputable section

namespace TopicsUA.WeightedMonadToTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open WeightedLimitsSpec (opposite SectionCone IsUniversal leg)
open WeightedLimits (mapFamily mapFamily_leg comparison isUniversal_iff)
open EnrichedTheorySpec (Label Extension triangleFunctor dualArity)
open scoped MonoidalClosed
open EnrichedTheorySpec.Extension (enriched_assoc)
open EnrichedFreeArityAlgebrasSpec (ArityLaws pureMap extendHom arityComp)
open WeightedMonadToTheorySpec

universe w v i a k u₁ u₂ u₃

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {A : Type a} [EnrichedCategory V A] {K : Type k} [EnrichedCategory V K]

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

section Weighted

variable [EnrichedBase.{w,v,i} V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
  {E : Type u₃} [EnrichedCategory V E]
  {I : Type i} [EnrichedCategory V I]
  {W : EnrichedFunctor V I V} {H : EnrichedFunctor V I Cᵒᵖ} {x : C}

open private mapSections isoOfComponents family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private comparison_mapFamily from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
private theorem comparison_mapFamily_isIso_iff
    (F : EnrichedFunctor V C D) (hf : ∀ x y, IsIso (F.map x y))
    (c : SectionCone W H x) (y : C) :
    IsIso (comparison (mapFamily F c) (F.obj y)) ↔ IsIso (comparison c y) := by
  let e := isoOfComponents (F := WeightedLimitsSpec.sections H y)
    (G := WeightedLimitsSpec.sections (H.comp V (opposite F)) (F.obj y))
    (fun j ↦ F.map (H.obj j).unop y) (mapSections F H y).naturality
    (fun j ↦ hf (H.obj j).unop y)
  let e' := e.toIso
  let m := eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e'.hom
  have hm : IsIso m := by
    change IsIso (((eHomFunctor V (EnrichedFunctorCategory V I V)).obj
      (op (StrictEnrichedFunctor.of W))).map e'.hom)
    infer_instance
  have he : F.map x y ≫ comparison (mapFamily F c) (F.obj y) = comparison c y ≫ m :=
    comparison_mapFamily F c y
  haveI := hf x y
  constructor
  · intro h
    have : IsIso (comparison c y ≫ m) := by rw [← he]; infer_instance
    exact IsIso.of_isIso_comp_right _ m
  · intro h
    have : IsIso (F.map x y ≫ comparison (mapFamily F c) (F.obj y)) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_left (F.map x y) _

private theorem universal_of_mapFamily (F : EnrichedFunctor V C D)
    (hf : ∀ x y, IsIso (F.map x y)) (c : SectionCone W H x)
    (hc : IsUniversal (mapFamily F c)) : IsUniversal c := by
  rw [isUniversal_iff] at hc ⊢
  intro y
  exact (comparison_mapFamily_isIso_iff F hf c y).mp (hc (F.obj y))

private theorem universal_mapFamily_of_surjective (F : EnrichedFunctor V C D)
    (hf : ∀ x y, IsIso (F.map x y)) (hs : Function.Surjective F.obj)
    (c : SectionCone W H x) (hc : IsUniversal c) : IsUniversal (mapFamily F c) := by
  rw [isUniversal_iff] at hc ⊢
  intro y
  obtain ⟨z, rfl⟩ := hs y
  exact (comparison_mapFamily_isIso_iff F hf c z).mpr (hc z)

private theorem universal_iff_of_legs {H' : EnrichedFunctor V I Cᵒᵖ} (h : H = H')
    (c : SectionCone W H x) (c' : SectionCone W H' x)
    (hl : ∀ d, leg c d ≫ eqToHom (by rw [h]) = leg c' d) :
    IsUniversal c ↔ IsUniversal c' := by
  subst H'
  have e : c = c' := family_ext (fun d ↦ by simpa only [eqToHom_refl, Category.comp_id, leg] using hl d)
  rw [e]

private theorem universal_mapFamily_comp (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E)
    (c : SectionCone W H x) :
    IsUniversal (mapFamily (F.comp V G) c) ↔ IsUniversal (mapFamily G (mapFamily F c)) := by
  have h : H.comp V (opposite (F.comp V G)) =
      (H.comp V (opposite F)).comp V (opposite G) :=
    (enriched_assoc H (opposite F) (opposite G)).symm
  apply universal_iff_of_legs h
  intro d
  have he : eqToHom (by rw [h] : (((H.comp V (opposite (F.comp V G))).obj d).unop ⟶[V]
      (F.comp V G).obj x) = ((((H.comp V (opposite F)).comp V (opposite G)).obj d).unop ⟶[V]
      (F.comp V G).obj x)) = 𝟙 _ := rfl
  rw [he, Category.comp_id, mapFamily_leg, mapFamily_leg, mapFamily_leg,
    EnrichedFunctor.comp_map, Category.assoc]
  rfl

private theorem cocontinuous_iff_mapFamily (Φ : WeightClass.{w,v,i} V)
    (F : EnrichedFunctor V C D) :
    WeightClass.Cocontinuous Φ F ↔
      ∀ {J : Type i} [EnrichedCategory V J] (U : EnrichedFunctor V J V), Φ J U →
        ∀ (T : EnrichedFunctor V J Cᵒᵖ) (z : C) (p : SectionCone U T z),
          IsUniversal p → IsUniversal (mapFamily F p) := by
  constructor
  · intro h J _ U hU T z p hp
    obtain ⟨q, hq, hl⟩ := h U hU T z p hp
    have e : q = mapFamily F p := family_ext (fun d ↦ (hl d).trans (mapFamily_leg F p d).symm)
    exact e ▸ hq
  · intro h J _ U hU T z p hp
    exact ⟨mapFamily F p, h U hU T z p hp, mapFamily_leg F p⟩

private theorem cocontinuous_comp (Φ : WeightClass.{w,v,i} V)
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E)
    (hF : WeightClass.Cocontinuous Φ F) (hG : WeightClass.Cocontinuous Φ G) :
    WeightClass.Cocontinuous Φ (F.comp V G) := by
  rw [cocontinuous_iff_mapFamily] at hF hG ⊢
  intro J _ U hU T z p hp
  exact (universal_mapFamily_comp F G p).mpr (hG U hU _ _ _ (hF U hU T z p hp))

private theorem cocontinuous_of_comp (Φ : WeightClass.{w,v,i} V)
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E)
    (hg : ∀ x y, IsIso (G.map x y)) (h : WeightClass.Cocontinuous Φ (F.comp V G)) :
    WeightClass.Cocontinuous Φ F := by
  rw [cocontinuous_iff_mapFamily] at h ⊢
  intro J _ U hU T z p hp
  exact universal_of_mapFamily G hg _ ((universal_mapFamily_comp F G p).mp (h U hU T z p hp))

private theorem cocontinuous_leftAdjoint (Φ : WeightClass.{w,v,i} V)
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C} (h : EnrichedAdjunction F G) :
    WeightClass.Cocontinuous Φ F :=
  (cocontinuous_iff_mapFamily Φ F).mpr (fun _ _ _ _ _ hp ↦ h.isUniversal_mapFamily hp)

open private pure_inv from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedFreeArityAlgebras

/-- The labelled inclusion sends the pure functor to the free algebra functor on arities. -/
theorem pure_comp_inclusion (P : EnrichedMonad V K) (ι : EnrichedFunctor V A K) :
    (FreeArity.pure P ι).comp V (FreeArity.inclusion P ι) = ι.comp V (EnrichedMonad.free P) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  change (pureMap P ι x y ≫ (FreeArity.homIso P ι ⟨x⟩ ⟨y⟩).inv) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact pure_inv P ι (EnrichedAlgebra.operations P) x y

/-- The pure functor preserves all the arity colimits which the inclusion preserves. -/
theorem pure_cocontinuous (Φ : WeightClass.{w,v,i} V) (ι : EnrichedFunctor V A K)
    (hι : WeightClass.Cocontinuous Φ ι) (P : EnrichedMonad V K) :
    WeightClass.Cocontinuous Φ (FreeArity.pure P ι) := by
  apply cocontinuous_of_comp Φ (FreeArity.pure P ι) (FreeArity.inclusion P ι)
  · intro x y
    change IsIso (FreeArity.homIso P ι x y).inv
    infer_instance
  · rw [pure_comp_inclusion]
    exact cocontinuous_comp Φ _ _ hι (cocontinuous_leftAdjoint Φ (EnrichedMonad.freeForgetAdjunction P))

theorem purePreservation : PurePreservation.{w,v,i,a,k} := by
  intro V _ _ _ A _ K _ Φ ι _ _ hι P laws j hobj hmap
  have e : laws = FreeArity.laws P ι (EnrichedAlgebra.operations P) := Subsingleton.elim _ _
  subst laws
  have he : j = FreeArity.pure P ι := by
    rcases j with ⟨obj, map, map_id, map_comp⟩
    change obj = EnrichedFreeArityAlgebrasSpec.FreeArity.mk at hobj
    subst obj
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    change map x y ≫ 𝟙 _ = pureMap P ι x y
    rw [Category.comp_id]
    have hm : HEq (map x y) (pureMap P ι x y) := hmap x y
    exact eq_of_heq hm
  have hc : WeightClass.Cocontinuous Φ (FreeArity.pure P ι) :=
    pure_cocontinuous Φ ι hι P
  cases he
  exact @hc

end Weighted

section MonadMaps

open EnrichedMonadSpec (appHom)
open private point_postcomp appHom_id appHom_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad
open private map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
open private whisker_middle from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction

local notation "⟪" x "⟫₀" => ForgetEnrichment.of V x

variable {P Q R : EnrichedMonad V K} (p : EnrichedMonadHom P Q)

private theorem point_mapHom (y : K) :
    P.η.app y ≫ enrichedPostcomp y (p.toStrictNatTrans.app y) = Q.η.app y := by
  have h := congrArg (ForgetEnrichment.homTo V) (p.unit y)
  simpa only [ForgetEnrichment.homTo_homOf] using!
    (point_postcomp (appHom P.η y) (appHom p.toStrictNatTrans y)).trans h

private theorem pureMap_mapHom (ι : EnrichedFunctor V A K) (x y : A) :
    pureMap P ι x y ≫ mapHom p ι x y = pureMap Q ι x y := by
  change (ι.map x y ≫ eHomWhiskerLeft V ⟪ι.obj x⟫₀ (appHom P.η (ι.obj y))) ≫
    eHomWhiskerLeft V ⟪ι.obj x⟫₀ (appHom p.toStrictNatTrans (ι.obj y)) =
    ι.map x y ≫ eHomWhiskerLeft V ⟪ι.obj x⟫₀ (appHom Q.η (ι.obj y))
  rw [Category.assoc, ← eHomWhiskerLeft_comp, p.unit]

private theorem extendHom_mapHom (x y : K) :
    extendHom P x (EnrichedMonad.freeObj P y) ≫
      enrichedPostcomp (P.functor.obj x) (p.toStrictNatTrans.app y) =
    enrichedPostcomp x (p.toStrictNatTrans.app y) ≫
      extendHom Q x (EnrichedMonad.freeObj Q y) ≫
      enrichedPrecomp (p.toStrictNatTrans.app x) (Q.functor.obj y) := by
  let f := p.toStrictNatTrans
  change (P.functor.map x (P.functor.obj y) ≫
      eHomWhiskerLeft V ⟪P.functor.obj x⟫₀ (appHom P.μ y)) ≫
      eHomWhiskerLeft V ⟪P.functor.obj x⟫₀ (appHom f y) =
    enrichedPostcomp x (f.app y) ≫
      (Q.functor.map x (Q.functor.obj y) ≫
        eHomWhiskerLeft V ⟪Q.functor.obj x⟫₀ (appHom Q.μ y)) ≫
      eHomWhiskerRight V (appHom f x) ⟪Q.functor.obj y⟫₀
  rw [Category.assoc, ← eHomWhiskerLeft_comp, p.mul, eHomWhiskerLeft_comp,
    eHomWhiskerLeft_comp]
  have h := map_postcomp P.functor x (f.app y)
  change enrichedPostcomp x (f.app y) ≫ P.functor.map x (Q.functor.obj y) =
    P.functor.map x (P.functor.obj y) ≫
      eHomWhiskerLeft V ⟪P.functor.obj x⟫₀ (P.functor.forget.map (appHom f y)) at h
  simp only [Category.assoc]
  rw [← reassoc_of% h]
  have hn := f.naturality_hom x (Q.functor.obj y)
  change P.functor.map x (Q.functor.obj y) ≫
      eHomWhiskerLeft V ⟪P.functor.obj x⟫₀ (appHom f (Q.functor.obj y)) =
    Q.functor.map x (Q.functor.obj y) ≫
      eHomWhiskerRight V (appHom f x) ⟪Q.functor.obj (Q.functor.obj y)⟫₀ at hn
  rw [reassoc_of% hn, ← eHom_whisker_exchange]

private theorem arityComp_mapHom (ι : EnrichedFunctor V A K) (x y z : A) :
    arityComp P ι ⟨x⟩ ⟨y⟩ ⟨z⟩ ≫ mapHom p ι x z =
      (mapHom p ι x y ⊗ₘ mapHom p ι y z) ≫ arityComp Q ι ⟨x⟩ ⟨y⟩ ⟨z⟩ := by
  let X := ι.obj x
  let Y := ι.obj y
  let Z := ι.obj z
  let f := p.toStrictNatTrans
  change ((X ⟶[V] P.functor.obj Y) ◁ extendHom P Y (EnrichedMonad.freeObj P Z) ≫
      eComp V X (P.functor.obj Y) (P.functor.obj Z)) ≫ enrichedPostcomp X (f.app Z) =
    (enrichedPostcomp X (f.app Y) ⊗ₘ enrichedPostcomp Y (f.app Z)) ≫
      ((X ⟶[V] Q.functor.obj Y) ◁ extendHom Q Y (EnrichedMonad.freeObj Q Z) ≫
        eComp V X (Q.functor.obj Y) (Q.functor.obj Z))
  have hm := eComp_eHomWhiskerLeft V ⟪X⟫₀ ⟪P.functor.obj Y⟫₀ (appHom f Z)
  change eComp V X (P.functor.obj Y) (P.functor.obj Z) ≫ enrichedPostcomp X (f.app Z) =
    (X ⟶[V] P.functor.obj Y) ◁ enrichedPostcomp (P.functor.obj Y) (f.app Z) ≫
      eComp V X (P.functor.obj Y) (Q.functor.obj Z) at hm
  rw [Category.assoc, hm, ← whiskerLeft_comp_assoc, extendHom_mapHom]
  simp only [whiskerLeft_comp_assoc]
  rw [← whisker_middle (W := X) (f.app Y)]
  simp only [tensorHom_def_assoc]
  let m := enrichedPostcomp X (f.app Y)
  let n := enrichedPostcomp Y (f.app Z)
  let t : (Y ⟶[V] Q.functor.obj Z) ⟶ (Q.functor.obj Y ⟶[V] Q.functor.obj Z) :=
    extendHom Q Y (EnrichedMonad.freeObj Q Z)
  change (X ⟶[V] P.functor.obj Y) ◁ n ≫ (X ⟶[V] P.functor.obj Y) ◁ t ≫
      m ▷ (Q.functor.obj Y ⟶[V] Q.functor.obj Z) ≫ eComp V X (Q.functor.obj Y) (Q.functor.obj Z) =
    m ▷ (Y ⟶[V] P.functor.obj Z) ≫ (X ⟶[V] Q.functor.obj Y) ◁ n ≫
      (X ⟶[V] Q.functor.obj Y) ◁ t ≫ eComp V X (Q.functor.obj Y) (Q.functor.obj Z)
  rw [whisker_exchange_assoc m t, whisker_exchange_assoc m n]

/-- A monad map acts on free arrows by postcomposition and fixes each label. -/
def freeArityMap [HasEqualizers V] (ι : EnrichedFunctor V A K) :
    EnrichedFunctor V (FreeArity P ι) (FreeArity Q ι) where
  obj x := ⟨x.label⟩
  map x y := mapHom p ι x.label y.label
  map_id x := point_mapHom p (ι.obj x.label)
  map_comp x y z := arityComp_mapHom p ι x.label y.label z.label

private theorem mapHom_id (P : EnrichedMonad V K) (ι : EnrichedFunctor V A K) (x y : A) :
    mapHom (EnrichedMonad.idHom P) ι x y = 𝟙 _ := by
  change eHomWhiskerLeft V ⟪ι.obj x⟫₀
    (appHom (StrictNatTrans.id P.functor) (ι.obj y)) = _
  rw [appHom_id, eHomWhiskerLeft_id]
  rfl

private theorem mapHom_comp (q : EnrichedMonadHom Q R) (ι : EnrichedFunctor V A K) (x y : A) :
    mapHom (EnrichedMonad.compHom p q) ι x y = mapHom p ι x y ≫ mapHom q ι x y := by
  change eHomWhiskerLeft V ⟪ι.obj x⟫₀
    (appHom (StrictNatTrans.comp p.toStrictNatTrans q.toStrictNatTrans) (ι.obj y)) = _
  rw [appHom_comp, eHomWhiskerLeft_comp]
  rfl

end MonadMaps

section Lawvere

variable [EnrichedBase.{w,v,i} V]
  (Φ : WeightClass.{w,v,i} V) (ι : EnrichedFunctor V A K)

private abbrev freeLaws (P : EnrichedMonad V K) : ArityLaws P ι :=
  FreeArity.laws P ι (EnrichedAlgebra.operations P)

private def freeExtension (P : EnrichedMonad V K) :
    Extension (V := V) (EnrichedTheorySpec.opLabelEquiv A) :=
  extension P ι (freeLaws ι P) (FreeArity.pure P ι) rfl

private theorem relabel_cocontinuous (P : EnrichedMonad V K) :
    letI := labelEnrichment P ι (freeLaws ι P)
    WeightClass.Cocontinuous Φ (relabel P ι (freeLaws ι P)) := by
  letI := labelEnrichment P ι (freeLaws ι P)
  let F := relabel P ι (freeLaws ι P)
  apply (cocontinuous_iff_mapFamily Φ F).mpr
  intro J _ U hU T z p hp
  exact universal_mapFamily_of_surjective F (fun _ _ ↦ by
      change IsIso (𝟙 _)
      infer_instance)
    (fun x ↦ ⟨⟨x.arity⟩, rfl⟩) _ hp

private theorem doubleOppositeId_cocontinuous {B : Type*} [EnrichedCategory V B] :
    WeightClass.Cocontinuous Φ (WeightedLimitsSpec.doubleOpposite (EnrichedFunctor.id V B)) := by
  let F := WeightedLimitsSpec.doubleOpposite (EnrichedFunctor.id V B)
  apply (cocontinuous_iff_mapFamily Φ F).mpr
  intro J _ U hU T z p hp
  exact universal_mapFamily_of_surjective F (fun _ _ ↦ by
      change IsIso (𝟙 _)
      infer_instance)
    (fun x ↦ ⟨x.unop.unop, rfl⟩) _ hp

private theorem freeExtension_continuous (hι : WeightClass.Cocontinuous Φ ι)
    (P : EnrichedMonad V K) :
    letI := (freeExtension ι P).enrichment
    WeightClass.Continuous Φ (freeExtension ι P).arities := by
  letI := labelEnrichment P ι (freeLaws ι P)
  let F := (FreeArity.pure P ι).comp V (relabel P ι (freeLaws ι P))
  let G := WeightedLimitsSpec.doubleOpposite (EnrichedFunctor.id V (Label A))
  apply (dualArity_preserves Φ (freeExtension ι P)).mpr
  have he : dualArity (freeExtension ι P) = F.comp V G := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    change F.map x y ≫ 𝟙 _ = F.map x y ≫ 𝟙 _
    rfl
  have hF : WeightClass.Cocontinuous Φ F :=
    cocontinuous_comp Φ (FreeArity.pure P ι) (relabel P ι (freeLaws ι P))
      (pure_cocontinuous Φ ι hι P) (relabel_cocontinuous Φ ι P)
  have hG : WeightClass.Cocontinuous Φ G := doubleOppositeId_cocontinuous (B := Label A) Φ
  have hc : WeightClass.Cocontinuous Φ (F.comp V G) := cocontinuous_comp Φ F G hF hG
  exact he.symm ▸ @hc

/-- The opposite of the labelled pure functor as a Lawvere theory. -/
def theory (hι : WeightClass.Cocontinuous Φ ι) (P : EnrichedMonad V K) :
    LawvereTheory (A := A) Φ :=
  ⟨freeExtension ι P, freeExtension_continuous Φ ι hι P⟩

/-- A hom-object in the theory is the reverse-oriented Kleisli hom-object. -/
theorem theory_hom (hι : WeightClass.Cocontinuous Φ ι) (P : EnrichedMonad V K) (x y : A) :
    let E := theory Φ ι hι P
    letI : EnrichedCategory V (Label A)ᵒᵖ := E.obj.enrichment
    ((op (Label.mk y)) ⟶[V] (op (Label.mk x))) =
      (ι.obj x ⟶[V] P.functor.obj (ι.obj y)) := rfl

/-- The theory arity functor acts by the monad unit on each arity hom-object. -/
theorem theory_arities_map (hι : WeightClass.Cocontinuous Φ ι)
    (P : EnrichedMonad V K) (x y : A) :
    HEq ((theory Φ ι hι P).lawvereArity.map (op y) (op x)) (pureMap P ι x y) := by
  change HEq (pureMap P ι x y ≫ 𝟙 _) (pureMap P ι x y)
  rw [Category.comp_id]

variable {P Q R : EnrichedMonad V K}

private def labelMap (p : EnrichedMonadHom P Q) :
    @EnrichedFunctor V _ _ (Label A) (labelEnrichment P ι (freeLaws ι P))
      (Label A) (labelEnrichment Q ι (freeLaws ι Q)) := by
  let F := freeArityMap p ι
  exact @EnrichedFunctor.mk V _ _ (Label A) (labelEnrichment P ι (freeLaws ι P))
    (Label A) (labelEnrichment Q ι (freeLaws ι Q)) id
    (fun x y ↦ F.map ⟨x.arity⟩ ⟨y.arity⟩)
    (fun x ↦ F.map_id ⟨x.arity⟩)
    (fun x y z ↦ F.map_comp ⟨x.arity⟩ ⟨y.arity⟩ ⟨z.arity⟩)

private def extensionMap (p : EnrichedMonadHom P Q) :
    Extension.Triangle (freeExtension ι P) (freeExtension ι Q) where
  functor := by
    exact @opposite V _ _ (Label A) (labelEnrichment P ι (freeLaws ι P))
      (Label A) (labelEnrichment Q ι (freeLaws ι Q)) _ (labelMap ι p)
  commutes := by
    letI := (freeExtension ι Q).enrichment
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    change ((pureMap P ι y.unop x.unop ≫ 𝟙 _) ≫ mapHom p ι y.unop x.unop) ≫ 𝟙 _ =
      pureMap Q ι y.unop x.unop ≫ 𝟙 _
    simp only [Category.comp_id, pureMap_mapHom]

/-- The monad-to-theory functor on all enriched monads. -/
def functor (hι : WeightClass.Cocontinuous Φ ι) :
    EnrichedMonad V K ⥤ LawvereTheory (A := A) Φ where
  obj := theory Φ ι hι
  map p := ⟨extensionMap ι p⟩
  map_id P := by
    apply ObjectProperty.hom_ext
    apply Extension.Triangle.ext
    letI := (freeExtension ι P).enrichment
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    change mapHom (EnrichedMonad.idHom P) ι y.unop.arity x.unop.arity ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, mapHom_id]
  map_comp {P Q R} p q := by
    apply ObjectProperty.hom_ext
    apply Extension.Triangle.ext
    refine @EnrichedFunctor.ext V _ _ (Label A)ᵒᵖ (Label A)ᵒᵖ
      (freeExtension ι P).enrichment (freeExtension ι R).enrichment _ _ (fun _ ↦ rfl) ?_
    intro x y
    change mapHom (EnrichedMonad.compHom p q) ι y.unop.arity x.unop.arity ≫ 𝟙 _ =
      mapHom p ι y.unop.arity x.unop.arity ≫ mapHom q ι y.unop.arity x.unop.arity
    rw [Category.comp_id, mapHom_comp]

/-- The theory triangle acts on each entire Kleisli hom-object. -/
theorem functor_map_hom (hι : WeightClass.Cocontinuous Φ ι)
    (p : EnrichedMonadHom P Q) (x y : A) :
    HEq ((triangleFunctor ((functor Φ ι hι).map p)).map (op (Label.mk y)) (op (Label.mk x)))
      (mapHom p ι x y) := HEq.rfl

/-- Restrict the construction to the full subcategory of accessible monads. -/
def accessibleFunctor (hι : WeightClass.Cocontinuous Φ ι) :
    AccessibleEnrichedMonad Φ K ⥤ LawvereTheory (A := A) Φ :=
  (show ObjectProperty (EnrichedMonad V K) from IsAccessibleMonad Φ).ι ⋙ functor Φ ι hι

theorem lawvereFunctoriality : LawvereFunctoriality.{w,v,i,a,k} := by
  intro V _ _ _ A _ K _ Φ ι _ _ hι
  refine ⟨inferInstance, fun _ _ ↦ Equiv.refl _, functor Φ ι hι, freeLaws ι,
    fun P ↦ FreeArity.pure P ι, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ ↦ HEq.rfl, fun _ ↦ rfl, fun _ _ p ↦ functor_map_hom Φ ι hι p,
    accessibleFunctor Φ ι hι, rfl⟩

end Lawvere

end TopicsUA.WeightedMonadToTheory

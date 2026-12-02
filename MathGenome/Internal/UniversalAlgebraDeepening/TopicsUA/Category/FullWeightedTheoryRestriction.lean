import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FullWeightedTheoryRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.SmallWeightedTheoryEquivalence
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.AbsoluteWeightedArityPresentations
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityExistence
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadToTheory
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.SmallWeightedTheoryEquivalence
/-! Restriction along a small generating subcategory of presentable arities. -/

noncomputable section

namespace TopicsUA.FullWeightedTheoryRestriction

open CategoryTheory CategoryTheory.Category MonoidalCategory Opposite
open scoped MonoidalClosed
open FullWeightedTheoryRestrictionSpec
open EnrichedTheorySpec (Extension Label Lawvere opLabelEquiv triangleFunctor)
open EnrichedTheorySpec.Extension (enriched_assoc)
open AbsoluteWeightedArityPresentationsSpec (restrictTo fullInclusion)
open WeightClassSpec (Class B1 LocallySmall Saturated AxiomA Presentable Continuous Cocontinuous)
open WeightedArityNerveSpec (ArityHypotheses)
open WeightedLimitsSpec (opposite)

universe w v i u

set_option backward.isDefEq.respectTransparency false

section Transport

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type*} {D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]

private def withObjects (F : EnrichedFunctor V C D) {g : C → D}
    (h : F.obj = g) (x y : C) : (x ⟶[V] y) ⟶ (g x ⟶[V] g y) :=
  F.map x y ≫ eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[V] b) (congrFun h x) (congrFun h y))

private theorem withObjects_heq (F : EnrichedFunctor V C D) {g : C → D}
    (h : F.obj = g) (x y : C) : HEq (withObjects F h x y) (F.map x y) := by
  cases h
  simp [withObjects]

private theorem withObjects_id (F : EnrichedFunctor V C D) {g : C → D}
    (h : F.obj = g) (x : C) : eId V x ≫ withObjects F h x x = eId V (g x) := by
  cases h
  simp [withObjects]

private theorem withObjects_comp (F : EnrichedFunctor V C D) {g : C → D}
    (h : F.obj = g) (x y z : C) :
    eComp V x y z ≫ withObjects F h x z =
      (withObjects F h x y ⊗ₘ withObjects F h y z) ≫ eComp V (g x) (g y) (g z) := by
  cases h
  simp [withObjects]

private theorem comp_heq {a b c a' b' c' : V} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst a' b' c'
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem map_heq (F : EnrichedFunctor V C D) {x y x' y' : C}
    (hx : x = x') (hy : y = y') : HEq (F.map x y) (F.map x' y') := by
  cases hx
  cases hy
  rfl

private theorem functor_ext_of_heq {F G : EnrichedFunctor V C D}
    (h : F.obj = G.obj) (hm : ∀ x y, HEq (F.map x y) (G.map x y)) : F = G := by
  apply EnrichedFunctor.ext V (congrFun h)
  intro x y
  exact eq_of_heq ((withObjects_heq F h x y).trans (hm x y))

end Transport

section Restriction

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A₀ : Type i} [EnrichedCategory V A₀] {K : Type u} [EnrichedCategory V K]
  {Φ : Class.{w,v,i} V} (I : EnrichedFunctor V A₀ K)
  (hI : ∀ a, Presentable Φ (I.obj a))

local notation "Ar" => {a : K // Presentable Φ a}
local notation "Th" => Lawvere (A := Ar) Φ
local notation "Th₀" => Lawvere (A := A₀) Φ

private def labelInclusion (E : Th) :
    @EnrichedFunctor V _ _ (Label A₀)ᵒᵖ (restrictedEnrichment I hI E) E.L _ := by
  letI := restrictedEnrichment I hI E
  exact
    { obj := imageLabel I hI E
      map := fun _ _ ↦ 𝟙 _
      map_id := fun _ ↦ comp_id _
      map_comp := fun _ _ _ ↦ by simp only [comp_id, tensorHom_id, id_whiskerRight, id_comp]; rfl }

open private cocontinuous_of_comp cocontinuous_comp cocontinuous_iff_mapFamily
  universal_mapFamily_of_surjective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadToTheory
open private unDoubleTarget from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private theorem cocontinuous_of_fullyFaithful_surjective
    {C : Type*} {D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) (hf : ∀ x y, IsIso (F.map x y))
    (hs : Function.Surjective F.obj) : Cocontinuous Φ F := by
  apply (cocontinuous_iff_mapFamily Φ F).2
  intro J _ W hW T x c hc
  exact universal_mapFamily_of_surjective F hf hs c hc

private theorem opposite_opposite_cocontinuous
    {C : Type i} {D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) (hF : Cocontinuous Φ F) :
    Cocontinuous Φ (opposite (opposite F)) := by
  let U : EnrichedFunctor V Cᵒᵖᵒᵖ C := unDoubleTarget (EnrichedFunctor.id V Cᵒᵖᵒᵖ)
  let D' : EnrichedFunctor V D Dᵒᵖᵒᵖ := WeightedLimitsSpec.doubleOpposite (EnrichedFunctor.id V D)
  have hu : Cocontinuous Φ U :=
    cocontinuous_of_fullyFaithful_surjective U (fun _ _ ↦ IsIso.id _) (fun x ↦ ⟨op (op x), rfl⟩)
  have hd : Cocontinuous Φ D' :=
    cocontinuous_of_fullyFaithful_surjective D' (fun _ _ ↦ IsIso.id _) (fun x ↦ ⟨x.unop.unop, rfl⟩)
  have e : (U.comp V F).comp V D' = opposite (opposite F) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    change ((𝟙 _ ≫ F.map x.unop.unop y.unop.unop) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  have hUF : Cocontinuous Φ (U.comp V F) := cocontinuous_comp Φ U F hu hF
  have hc : Cocontinuous Φ ((U.comp V F).comp V D') := cocontinuous_comp Φ (U.comp V F) D' hUF hd
  have heq : Cocontinuous Φ ((U.comp V F).comp V D') = Cocontinuous Φ (opposite (opposite F)) :=
    congrArg (fun G : EnrichedFunctor V Cᵒᵖᵒᵖ Dᵒᵖᵒᵖ ↦ Cocontinuous Φ G) e
  exact @Eq.mp _ _ heq hc

private theorem inclusion_cocontinuous (h : Cocontinuous Φ I) :
    Cocontinuous Φ (restrictTo I hI) := by
  apply cocontinuous_of_comp Φ (restrictTo I hI) (fullInclusion (Presentable Φ))
    (fun _ _ ↦ IsIso.id _)
  have e : (restrictTo I hI).comp V (fullInclusion (Presentable Φ)) = I := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (I.map x y ≫ 𝟙 _) ≫ 𝟙 _ = I.map x y
    simp
  rwa [e]

private theorem restrictedExtension_continuous (h : Cocontinuous Φ I) (E : Th) :
    let e := restrictedExtension I hI E
    @Continuous V _ _ _ _ _ _ e.enrichment Φ e.arities := by
  let e := restrictedExtension I hI E
  letI := e.enrichment
  change Continuous Φ e.arities
  apply (WeightClass.continuous_iff_op_cocontinuous Φ _).2
  apply cocontinuous_of_comp Φ (opposite e.arities) (opposite (labelInclusion I hI E))
    (fun _ _ ↦ IsIso.id _)
  have he : (opposite e.arities).comp V (opposite (labelInclusion I hI E)) =
      (opposite (opposite (restrictTo I hI))).comp V (opposite E.lawvereArity) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    change (((opposite (restrictTo I hI)).map y.unop x.unop ≫
      E.lawvereArity.map _ _) ≫ 𝟙 _) ≫ 𝟙 _ =
      (opposite (restrictTo I hI)).map y.unop x.unop ≫ E.lawvereArity.map _ _
    simp
  rw [he]
  apply cocontinuous_comp
  · exact opposite_opposite_cocontinuous _ (inclusion_cocontinuous I hI h)
  · exact (WeightClass.continuous_iff_op_cocontinuous Φ E.lawvereArity).1 E.property

private def restrictedObject (h : Cocontinuous Φ I) (E : Th) : Th₀ :=
  ⟨restrictedExtension I hI E, restrictedExtension_continuous I hI h E⟩

private theorem map_congr {C : Type*} {D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    {F G : EnrichedFunctor V C D} (e : F = G) (x y : C) :
    HEq (F.map x y) (G.map x y) := by
  subst G
  rfl

private theorem imageLabel_map {E F : Th} (f : E ⟶ F) (x : (Label A₀)ᵒᵖ) :
    (triangleFunctor f).obj (imageLabel I hI E x) = imageLabel I hI F x :=
  congrArg (fun G : EnrichedFunctor V Arᵒᵖ F.L ↦
    G.obj ((opposite (restrictTo I hI)).obj (op x.unop.arity))) f.hom.commutes

private def restrictedArrow {E F : Th} (f : E ⟶ F) :
    @EnrichedFunctor V _ _ (Label A₀)ᵒᵖ (restrictedEnrichment I hI E)
      (Label A₀)ᵒᵖ (restrictedEnrichment I hI F) := by
  letI := restrictedEnrichment I hI E
  let G := (labelInclusion I hI E).comp V (triangleFunctor f)
  have hg : G.obj = imageLabel I hI F := funext (imageLabel_map I hI f)
  exact @EnrichedFunctor.mk V _ _ (Label A₀)ᵒᵖ (restrictedEnrichment I hI E)
    (Label A₀)ᵒᵖ (restrictedEnrichment I hI F) id
    (withObjects G hg) (withObjects_id G hg) (withObjects_comp G hg)

private abbrev restrictedMap {E F : Th} (f : E ⟶ F) (x y : (Label A₀)ᵒᵖ) :=
  @EnrichedFunctor.map V _ _ (Label A₀)ᵒᵖ (restrictedEnrichment I hI E)
    (Label A₀)ᵒᵖ (restrictedEnrichment I hI F) (restrictedArrow I hI f) x y

private theorem restrictedArrow_map {E F : Th} (f : E ⟶ F) (x y : (Label A₀)ᵒᵖ) :
    HEq (restrictedMap I hI f x y)
      ((triangleFunctor f).map (imageLabel I hI E x) (imageLabel I hI E y)) := by
  letI := restrictedEnrichment I hI E
  let G := (labelInclusion I hI E).comp V (triangleFunctor f)
  have hg : G.obj = imageLabel I hI F := funext (imageLabel_map I hI f)
  refine (withObjects_heq G hg x y).trans (heq_of_eq ?_)
  exact Category.id_comp _

private def restrictedTriangle {E F : Th} (f : E ⟶ F) :
    Extension.Triangle (restrictedExtension I hI E) (restrictedExtension I hI F) where
  functor := restrictedArrow I hI f
  commutes := by
    refine @functor_ext_of_heq V _ _ A₀ᵒᵖ (Label A₀)ᵒᵖ _ (restrictedEnrichment I hI F)
      _ _ rfl ?_
    intro x y
    let x' := (opposite (restrictTo I hI)).obj x
    let y' := (opposite (restrictTo I hI)).obj y
    have h := @map_congr V _ _ _ Arᵒᵖ F.L _ (EnrichedTheorySpec.lawvereEnrichment F)
      _ _ f.hom.commutes x' y'
    change HEq (E.lawvereArity.map x' y' ≫ (triangleFunctor f).map _ _)
      (F.lawvereArity.map x' y') at h
    change HEq ((((opposite (restrictTo I hI)).map x y) ≫ E.lawvereArity.map x' y') ≫
        restrictedMap I hI f (opLabelEquiv A₀ x) (opLabelEquiv A₀ y))
      (((opposite (restrictTo I hI)).map x y) ≫ F.lawvereArity.map x' y')
    rw [Category.assoc]
    have he : (imageLabel I hI F (opLabelEquiv A₀ x) ⟶[V]
        imageLabel I hI F (opLabelEquiv A₀ y)) =
        ((triangleFunctor f).obj (E.lawvereArity.obj x') ⟶[V]
          (triangleFunctor f).obj (E.lawvereArity.obj y')) :=
      congrArg₂ (fun a b : F.L ↦ a ⟶[V] b)
        (imageLabel_map I hI f (opLabelEquiv A₀ x)).symm
        (imageLabel_map I hI f (opLabelEquiv A₀ y)).symm
    exact (comp_heq rfl rfl he HEq.rfl (comp_heq rfl rfl he HEq.rfl
      (restrictedArrow_map I hI f _ _))).trans (comp_heq rfl rfl he.symm HEq.rfl h)

variable (h : Cocontinuous Φ I)

/-- Restrict a theory and each of its triangles to the chosen small arities. -/
def restriction : Th ⥤ Th₀ where
  obj := restrictedObject I hI h
  map f := ⟨restrictedTriangle I hI f⟩
  map_id E := by
    apply ObjectProperty.hom_ext
    apply Extension.Triangle.ext
    refine @functor_ext_of_heq V _ _ (Label A₀)ᵒᵖ (Label A₀)ᵒᵖ
      (restrictedEnrichment I hI E) (restrictedEnrichment I hI E) _ _ rfl ?_
    intro x y
    exact restrictedArrow_map I hI (𝟙 E) x y
  map_comp {E F G} f g := by
    apply ObjectProperty.hom_ext
    apply Extension.Triangle.ext
    refine @functor_ext_of_heq V _ _ (Label A₀)ᵒᵖ (Label A₀)ᵒᵖ
      (restrictedEnrichment I hI E) (restrictedEnrichment I hI G) _ _ rfl ?_
    intro x y
    refine (restrictedArrow_map I hI (f ≫ g) x y).trans ?_
    change HEq (((triangleFunctor f).map (imageLabel I hI E x) (imageLabel I hI E y)) ≫
      ((triangleFunctor g).map ((triangleFunctor f).obj (imageLabel I hI E x))
        ((triangleFunctor f).obj (imageLabel I hI E y))))
      (restrictedMap I hI f x y ≫ restrictedMap I hI g x y)
    have hf := imageLabel_map I hI f
    have hg := imageLabel_map I hI g
    have he := congrArg₂ (fun a b : F.L ↦ a ⟶[V] b) (hf x) (hf y)
    have he' := congrArg₂ (fun a b : G.L ↦ a ⟶[V] b)
      ((congrArg (triangleFunctor g).obj (hf x)).trans (hg x))
      ((congrArg (triangleFunctor g).obj (hf y)).trans (hg y))
    have hmap : HEq
        ((triangleFunctor g).map ((triangleFunctor f).obj (imageLabel I hI E x))
          ((triangleFunctor f).obj (imageLabel I hI E y)))
        ((triangleFunctor g).map (imageLabel I hI F x) (imageLabel I hI F y)) :=
      map_heq (triangleFunctor g) (hf x) (hf y)
    exact comp_heq rfl he he' (restrictedArrow_map I hI f x y).symm
      (hmap.trans (restrictedArrow_map I hI g x y).symm)

/-- The restriction functor uses the inherited enrichment and the original hom maps. -/
theorem restriction_spec : IsRestriction I hI (restriction I hI h) :=
  ⟨fun _ ↦ rfl, fun _ _ f ↦ restrictedArrow_map I hI f⟩

section EssentialSurjectivity

open WeightedMonadRecoverySpec (FreeTheory)
open WeightedMonadToTheorySpec (extension)
open EnrichedMonadSpec (MonadData)
open EnrichedFreeArityAlgebrasSpec (pureMap)
open SmallWeightedTheoryEquivalenceSpec (SmallComparison)

private theorem extension_eq {S : Type*} [EnrichedCategory V S] {T : Type*}
    {labels : S ≃ T} {E F : Extension (V := V) labels} (he : E.enrichment = F.enrichment)
    (ha : HEq E.arities F.arities) : E = F := by
  cases E
  cases F
  exact Eq.mpr (Extension.mk.injEq _ _ _ _ _ _) ⟨he, ha⟩

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

private theorem restriction_free
    (hfull : Cocontinuous Φ (fullInclusion (K := K) (Presentable Φ)))
    {P : MonadData V K} (B : FreeTheory Φ I P) :
    (restriction I hI h).obj
        (WeightedMonadToTheory.theory Φ (fullInclusion (Presentable Φ)) hfull P) =
      B.theory := by
  apply ObjectProperty.FullSubcategory.ext
  let F := WeightedMonadToTheory.theory Φ (fullInclusion (Presentable Φ)) hfull P
  change restrictedExtension I hI F = B.theory.obj
  have he : (restrictedExtension I hI F).enrichment = B.theory.obj.enrichment := rfl
  refine extension_eq he (heq_of_eq ?_)
  refine @functor_ext_of_heq V _ _ A₀ᵒᵖ (Label A₀)ᵒᵖ _ B.theory.obj.enrichment
    _ _ (funext fun x ↦ (B.theory.obj.onLabels x).symm) ?_
  intro x y
  have hleft : @EnrichedFunctor.map V _ _ _ _ _ (restrictedEnrichment I hI F)
      (restrictedExtension I hI F).arities x y = pureMap P I y.unop x.unop := by
    change I.map y.unop x.unop ≫
        (pureMap P (fullInclusion (Presentable Φ)) ⟨I.obj y.unop, hI y.unop⟩ ⟨I.obj x.unop, hI x.unop⟩ ≫ 𝟙 _) =
      pureMap P I y.unop x.unop
    simp only [pureMap, fullInclusion, Category.comp_id]
    erw [Category.id_comp]
  have hright : HEq (B.theory.lawvereArity.map x y) (pureMap P I y.unop x.unop) := by
    change HEq (B.pure.map y.unop x.unop ≫ 𝟙 _) _
    rw [Category.comp_id]
    exact B.pure_homs y.unop x.unop
  exact (heq_of_eq hleft).trans hright.symm

/-- Every small theory extends along the chosen full inclusion. -/
theorem restriction_essSurj (comparison : SmallComparison.{w,v,i,u})
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) :
    (restriction I data.presentable data.preservesColimits).EssSurj := by
  have hK : WeightedArityNerveSpec.SmallWeightedCocomplete (V := V) K := (WeightedArityExistence.arityExistence Φ hl hs ha hb).1
  have hfull : Cocontinuous Φ (fullInclusion (K := K) (Presentable Φ)) := (AbsoluteWeightedArityPresentations.presentableColimits Φ hl hs ha hb).2
  let ops : WeightClassSpec.Operations V A₀ᵒᵖ := NaturalHom.pointwiseOperations
  obtain ⟨cat, main⟩ := comparison Φ I ops hl hs ha hK data
  letI := cat
  obtain ⟨hom, N, hN, opsB, T, B, e, hid, hcomp, hobj, hinv, _⟩ := main
  constructor
  intro S
  let P := e.functor.obj S
  let F := WeightedMonadToTheory.theory Φ (fullInclusion (Presentable Φ)) hfull P.obj
  refine ⟨F, ⟨?_⟩⟩
  exact (eqToIso (restriction_free I data.presentable data.preservesColimits hfull (B P.obj))).trans
    ((eqToIso (hinv P).symm).trans (e.unitIso.app S).symm)

end EssentialSurjectivity

section Normalized

open EnrichedTheorySpec (dualArity)
open WeightedLimitsSpec (IsColimit IsLimit Cocone Cone leg component)
open WeightedLimits (comparison comparison_spec isUniversal_iff)
open WeightedArityNerveSpec (nervePresheaf)
open AbsoluteWeightedArityPresentationsSpec (limitWeight)
open EnrichedNaturalHomSpec (proj)
open MonoidalClosed BraidedCategory

section Relabel
variable {A : Type*} [EnrichedCategory V A]

/-- Use the arity objects themselves as indices for the covariant theory homs. -/
private def CovariantLabels (_E : (Lawvere (A := A) Φ)) := A

private abbrev covariantArity (E : (Lawvere (A := A) Φ)) : EnrichedFunctor V A E.Lᵒᵖ := dualArity E.obj

private instance covariantLabelsEnrichment (E : (Lawvere (A := A) Φ)) : EnrichedCategory V (CovariantLabels E) where
  Hom a b := (covariantArity E).obj a ⟶[V] (covariantArity E).obj b
  id a := eId V ((covariantArity E).obj a)
  comp a b c := eComp V ((covariantArity E).obj a) ((covariantArity E).obj b)
    ((covariantArity E).obj c)
  id_comp a b := e_id_comp V ((covariantArity E).obj a) ((covariantArity E).obj b)
  comp_id a b := e_comp_id V ((covariantArity E).obj a) ((covariantArity E).obj b)
  assoc a b c d := e_assoc V ((covariantArity E).obj a) ((covariantArity E).obj b)
    ((covariantArity E).obj c) ((covariantArity E).obj d)

private def labelledArity (E : (Lawvere (A := A) Φ)) : EnrichedFunctor V A (CovariantLabels E) where
  obj := id
  map := (covariantArity E).map
  map_id := (covariantArity E).map_id
  map_comp := (covariantArity E).map_comp

private def unlabel (E : (Lawvere (A := A) Φ)) : EnrichedFunctor V (CovariantLabels E) E.Lᵒᵖ where
  obj := (covariantArity E).obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := by
    change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]
    rfl

private theorem normalized_obj_map {E F : (Lawvere (A := A) Φ)} (f : E ⟶ F) (a : A) :
    (opposite (triangleFunctor f)).obj ((covariantArity E).obj a) =
      (covariantArity F).obj a :=
  congrArg op (congrArg (fun G : EnrichedFunctor V Aᵒᵖ F.L ↦ G.obj (op a)) f.hom.commutes)

private def normalizedArrow {E F : (Lawvere (A := A) Φ)} (f : E ⟶ F) :
    EnrichedFunctor V (CovariantLabels E) (CovariantLabels F) := by
  let G := (unlabel E).comp V (opposite (triangleFunctor f))
  have hg : G.obj = (unlabel F).obj := funext (normalized_obj_map f)
  exact ⟨id, withObjects G hg, withObjects_id G hg, withObjects_comp G hg⟩

private theorem normalizedArrow_hom {E F : (Lawvere (A := A) Φ)} (f : E ⟶ F) (a b : A) :
    HEq ((normalizedArrow f).map a b) ((triangleFunctor f).map
      (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a))) := by
  let G := (unlabel E).comp V (opposite (triangleFunctor f))
  have hg : G.obj = (unlabel F).obj := funext (normalized_obj_map f)
  exact (withObjects_heq G hg a b).trans (heq_of_eq (Category.id_comp _))

private theorem normalizedArrow_pure {E F : (Lawvere (A := A) Φ)} (f : E ⟶ F) (a b : A) :
    (labelledArity E).map a b ≫ (normalizedArrow f).map a b = (labelledArity F).map a b := by
  have h := @map_congr V _ _ _ Aᵒᵖ F.L _ (EnrichedTheorySpec.lawvereEnrichment F)
    _ _ f.hom.commutes (op b) (op a)
  change HEq ((labelledArity E).map a b ≫ (triangleFunctor f).map
      (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a))) ((labelledArity F).map a b) at h
  have he := congrArg₂ (fun x y : F.Lᵒᵖ ↦ x ⟶[V] y)
    (normalized_obj_map f a).symm (normalized_obj_map f b).symm
  exact eq_of_heq ((comp_heq rfl rfl he HEq.rfl (normalizedArrow_hom f a b)).trans h)

private def homTransport {C : Type*} [EnrichedCategory V C] {a a' b b' : C}
    (ha : a = a') (hb : b = b') : (a ⟶[V] b) ⟶ (a' ⟶[V] b') :=
  eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ha hb)

private theorem homTransport_id {C : Type*} [EnrichedCategory V C] {x y : C} (h : x = y) :
    eId V x ≫ homTransport h h = eId V y := by
  cases h
  exact Category.comp_id _

private theorem homTransport_comp {C : Type*} [EnrichedCategory V C]
    {x y z x' y' z' : C} (hx : x = x') (hy : y = y') (hz : z = z') :
    eComp V x y z ≫ homTransport hx hz =
      (homTransport hx hy ⊗ₘ homTransport hy hz) ≫ eComp V x' y' z' := by
  cases hx
  cases hy
  cases hz
  simp only [homTransport, eqToHom_refl, Category.comp_id, id_tensorHom_id, Category.id_comp]

private theorem homTransport_heq {C : Type*} [EnrichedCategory V C] {a a' b b' : C}
    (ha : a = a') (hb : b = b') : HEq (homTransport (V := V) ha hb) (𝟙 (a ⟶[V] b)) := by
  cases ha
  cases hb
  rfl

private def relabelObject (E : Lawvere (A := A) Φ) (x : E.Lᵒᵖ) : CovariantLabels E :=
  x.unop.unop.arity

private theorem unlabel_relabelObject (E : Lawvere (A := A) Φ) (x : E.Lᵒᵖ) :
    (unlabel E).obj (relabelObject E x) = x :=
  congrArg op (E.obj.onLabels (op x.unop.unop.arity))

private theorem relabelObject_unlabel (E : Lawvere (A := A) Φ) (a : A) :
    relabelObject E ((unlabel E).obj a) = a :=
  congrArg (fun x : E.L ↦ x.unop.arity) (E.obj.onLabels (op a))

private def relabel (E : Lawvere (A := A) Φ) : EnrichedFunctor V E.Lᵒᵖ (CovariantLabels E) where
  obj := relabelObject E
  map x y := homTransport (unlabel_relabelObject E x).symm (unlabel_relabelObject E y).symm
  map_id x := homTransport_id (unlabel_relabelObject E x).symm
  map_comp x y z := homTransport_comp (unlabel_relabelObject E x).symm
    (unlabel_relabelObject E y).symm (unlabel_relabelObject E z).symm

private def unopFunctor {C : Type*} {D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    (F : EnrichedFunctor V Cᵒᵖ Dᵒᵖ) : EnrichedFunctor V C D where
  obj x := (F.obj (op x)).unop
  map x y := F.map (op y) (op x)
  map_id x := F.map_id (op x)
  map_comp x y z := by
    have h := F.map_comp (op z) (op y) (op x)
    rw [eComp_op_eq, Category.assoc, tensorHom_eComp_op_eq] at h
    exact (cancel_epi (β_ (y ⟶[V] z) (x ⟶[V] y)).hom).1 h

private def onTheory {E F : Lawvere (A := A) Φ}
    (G : EnrichedFunctor V (CovariantLabels E) (CovariantLabels F)) :
    EnrichedFunctor V E.L F.L :=
  unopFunctor (((relabel E).comp V G).comp V (unlabel F))

private theorem onTheory_obj {E F : Lawvere (A := A) Φ}
    (G : EnrichedFunctor V (CovariantLabels E) (CovariantLabels F)) (hg : ∀ a : A, G.obj a = a)
    (a : A) : (onTheory G).obj (E.lawvereArity.obj (op a)) = F.lawvereArity.obj (op a) := by
  change ((unlabel F).obj (G.obj (relabelObject E ((unlabel E).obj a)))).unop = _
  rw [relabelObject_unlabel E a, hg a]
  rfl

private theorem onTheory_map {E F : Lawvere (A := A) Φ}
    (G : EnrichedFunctor V (CovariantLabels E) (CovariantLabels F)) (a b : A) :
    HEq ((onTheory G).map (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a)))
      (G.map a b) := by
  let x : E.Lᵒᵖ := (unlabel E).obj a
  let y : E.Lᵒᵖ := (unlabel E).obj b
  let a' := relabelObject E x
  let b' := relabelObject E y
  have ha : a' = (a : CovariantLabels E) := relabelObject_unlabel E a
  have hb : b' = (b : CovariantLabels E) := relabelObject_unlabel E b
  let H := @EnrichedCategory.Hom V _ _ (CovariantLabels E) _ a b
  have hp : HEq ((relabel E).map x y) (𝟙 H) :=
    homTransport_heq (V := V) (unlabel_relabelObject E x).symm (unlabel_relabelObject E y).symm
  have hs := congrArg₂ (fun x y : CovariantLabels E ↦ x ⟶[V] y) ha hb
  have ht := congrArg₂ (fun x y : CovariantLabels F ↦ x ⟶[V] y)
    (congrArg G.obj ha) (congrArg G.obj hb)
  change HEq ((((relabel E).map x y) ≫ G.map a' b') ≫ 𝟙 _) (G.map a b)
  rw [Category.comp_id]
  have hsource : (x ⟶[V] y) = H := rfl
  exact (comp_heq hsource hs ht hp (map_heq G ha hb)).trans (heq_of_eq (Category.id_comp _))

private def theoryTriangle {E F : Lawvere (A := A) Φ}
    (G : EnrichedFunctor V (CovariantLabels E) (CovariantLabels F)) (hg : ∀ a : A, G.obj a = a)
    (hp : ∀ a b : A, HEq ((labelledArity E).map a b ≫ G.map a b) ((labelledArity F).map a b)) :
    E ⟶ F :=
  ⟨⟨onTheory G, by
    refine @functor_ext_of_heq V _ _ Aᵒᵖ F.L _ (EnrichedTheorySpec.lawvereEnrichment F)
      _ _ (funext fun x ↦ onTheory_obj G hg x.unop) ?_
    intro x y
    let a := y.unop
    let b := x.unop
    have he := congrArg₂ (fun x y : F.L ↦ x ⟶[V] y)
      (onTheory_obj G hg b) (onTheory_obj G hg a)
    have he' := congrArg₂ (fun x y : CovariantLabels F ↦ x ⟶[V] y) (hg a) (hg b)
    change HEq (E.lawvereArity.map x y ≫ (onTheory G).map _ _) (F.lawvereArity.map x y)
    exact (comp_heq rfl rfl (he.trans he'.symm) HEq.rfl (onTheory_map G a b)).trans (hp a b)⟩⟩

end Relabel

private def normalizedDiagram (E : Th) := (restrictTo I hI).comp V (labelledArity E)

private theorem normalized_presentations (hl : LocallySmall Φ) (hs : Saturated Φ)
    (ha : AxiomA Φ) (hb : B1 Φ K) (data : ArityHypotheses Φ I)
    (E : Th) (a : Ar) :
    (∃ c : Cocone (nervePresheaf I a.val) (normalizedDiagram I data.presentable E) a,
      IsColimit c ∧ ∀ d : A₀ᵒᵖ, leg c d = (labelledArity E).map
        ⟨I.obj d.unop, data.presentable d.unop⟩ a) ∧
    (∃ c : Cone (limitWeight I a.val) (normalizedDiagram I data.presentable E) a,
      IsLimit c ∧ ∀ d : A₀, leg c d = (labelledArity E).map a ⟨I.obj d, data.presentable d⟩) :=
  ((AbsoluteWeightedArityPresentations.absolutePresentations.{w,v,i,u,u}
    Φ I hl hs ha hb data).2.2 a.val a.property).2.2.2
      (Presentable Φ) a.property data.presentable (labelledArity E)

private theorem normalizedArrow_eq_of_restriction {E F : Th} {f g : E ⟶ F}
    (e : (restriction I hI h).map f = (restriction I hI h).map g) (a b : A₀) :
    (normalizedArrow f).map ⟨I.obj a, hI a⟩ ⟨I.obj b, hI b⟩ =
    (normalizedArrow g).map ⟨I.obj a, hI a⟩ ⟨I.obj b, hI b⟩ := by
  let x := op (Label.mk b)
  let y := op (Label.mk a)
  have hmap : HEq (restrictedMap I hI f x y) (restrictedMap I hI g x y) :=
    @map_congr V _ _ _ (Label A₀)ᵒᵖ (Label A₀)ᵒᵖ
      (restrictedEnrichment I hI E) (restrictedEnrichment I hI F) _ _
      (congrArg triangleFunctor e) x y
  exact eq_of_heq (((normalizedArrow_hom f _ _).trans
    (restrictedArrow_map I hI f x y).symm).trans (hmap.trans
      ((restrictedArrow_map I hI g x y).trans (normalizedArrow_hom g _ _).symm)))

private theorem hom_ext_of_colimit {C : Type*} [EnrichedCategory V C]
    {W : EnrichedFunctor V A₀ᵒᵖ V} {J : EnrichedFunctor V A₀ C} {x y : C}
    (c : Cocone W J x) (hc : IsColimit c) {Z : V} {f g : Z ⟶ (x ⟶[V] y)}
    (h : ∀ d : A₀ᵒᵖ, (leg c d ⊗ₘ f) ≫ eComp V (J.obj d.unop) x y =
      (leg c d ⊗ₘ g) ≫ eComp V (J.obj d.unop) x y) : f = g := by
  letI := (isUniversal_iff c).1 hc y
  apply (cancel_mono (comparison c y)).1
  apply NaturalHom.hom_ext
  intro d
  simp only [Category.assoc]
  erw [comparison_spec c y d]
  apply uncurry_injective
  simp only [component, uncurry_natural_left, uncurry_curry]
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc]
  exact h d

private theorem hom_ext_of_limit {C : Type*} [EnrichedCategory V C]
    {W : EnrichedFunctor V A₀ V} {J : EnrichedFunctor V A₀ C} {x y : C}
    (c : Cone W J y) (hc : IsLimit c) {Z : V} {f g : Z ⟶ (x ⟶[V] y)}
    (h : ∀ d : A₀, (f ⊗ₘ leg c d) ≫ eComp V x y (J.obj d) =
      (g ⊗ₘ leg c d) ≫ eComp V x y (J.obj d)) : f = g := by
  letI := (isUniversal_iff c).1 hc (op x)
  apply (cancel_mono (comparison c (op x))).1
  apply NaturalHom.hom_ext
  intro d
  simp only [Category.assoc]
  erw [comparison_spec c (op x) d]
  apply uncurry_injective
  simp only [component, uncurry_natural_left, uncurry_curry]
  change (W.obj d ◁ f) ≫ leg c d ▷ (x ⟶[V] y) ≫
      (β_ _ _).hom ≫ eComp V x y (J.obj d) =
    (W.obj d ◁ g) ≫ leg c d ▷ (x ⟶[V] y) ≫
      (β_ _ _).hom ≫ eComp V x y (J.obj d)
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc,
    braiding_naturality_assoc, braiding_naturality_assoc, h d]

private theorem map_comp_right_parameter {C : Type*} [EnrichedCategory V C]
    {D : Type*} [EnrichedCategory V D] (F : EnrichedFunctor V C D)
    (x y z : C) {P : V} (p : P ⟶ (y ⟶[V] z)) :
    (F.map x y ⊗ₘ (p ≫ F.map y z)) ≫ eComp V (F.obj x) (F.obj y) (F.obj z) =
      (x ⟶[V] y) ◁ p ≫ eComp V x y z ≫ F.map x z := by
  rw [F.map_comp, whiskerLeft_comp_tensorHom_assoc]

private theorem map_comp_left_parameter {C : Type*} [EnrichedCategory V C]
    {D : Type*} [EnrichedCategory V D] (F : EnrichedFunctor V C D)
    (x y z : C) {P : V} (p : P ⟶ (x ⟶[V] y)) :
    ((p ≫ F.map x y) ⊗ₘ F.map y z) ≫ eComp V (F.obj x) (F.obj y) (F.obj z) =
      p ▷ (y ⟶[V] z) ≫ eComp V x y z ≫ F.map x z := by
  rw [F.map_comp, whiskerRight_comp_tensorHom_assoc]

/-- A triangle is determined by the hom-object maps on the small arities. -/
theorem restriction_faithful (hl : LocallySmall Φ) (hs : Saturated Φ)
    (ha : AxiomA Φ) (hb : B1 Φ K) (data : ArityHypotheses Φ I) :
    (restriction I data.presentable data.preservesColimits).Faithful := by
  constructor
  intro E F f g he
  let S := restrictTo I data.presentable
  have hsmall (a b : A₀) :
      (normalizedArrow f).map (S.obj a) (S.obj b) =
        (normalizedArrow g).map (S.obj a) (S.obj b) :=
    normalizedArrow_eq_of_restriction I data.presentable data.preservesColimits he a b
  have hrow (a : A₀) (y : Ar) :
      (normalizedArrow f).map (S.obj a) y = (normalizedArrow g).map (S.obj a) y := by
    obtain ⟨c, hc, hlc⟩ := (normalized_presentations I hl hs ha hb data F y).2
    apply hom_ext_of_limit c hc
    intro d
    rw [hlc d]
    change (((normalizedArrow f).map (S.obj a) y) ⊗ₘ
        (labelledArity F).map y (S.obj d)) ≫ @eComp V _ _ (CovariantLabels F) _ (S.obj a) y (S.obj d) =
      (((normalizedArrow g).map (S.obj a) y) ⊗ₘ
        (labelledArity F).map y (S.obj d)) ≫ @eComp V _ _ (CovariantLabels F) _ (S.obj a) y (S.obj d)
    conv_lhs => rw [← normalizedArrow_pure f y (S.obj d)]
    conv_rhs => rw [← normalizedArrow_pure g y (S.obj d)]
    exact (map_comp_right_parameter (normalizedArrow f) (S.obj a) y (S.obj d)
      ((labelledArity E).map y (S.obj d))).trans (by
      rw [hsmall a d]
      exact (map_comp_right_parameter (normalizedArrow g) (S.obj a) y (S.obj d)
        ((labelledArity E).map y (S.obj d))).symm)
  have hall (x y : Ar) :
      (normalizedArrow f).map x y = (normalizedArrow g).map x y := by
    obtain ⟨c, hc, hlc⟩ := (normalized_presentations I hl hs ha hb data F x).1
    apply hom_ext_of_colimit c hc
    intro d
    rw [hlc d]
    change ((labelledArity F).map (S.obj d.unop) x ⊗ₘ (normalizedArrow f).map x y) ≫
        @eComp V _ _ (CovariantLabels F) _ (S.obj d.unop) x y =
      ((labelledArity F).map (S.obj d.unop) x ⊗ₘ (normalizedArrow g).map x y) ≫
        @eComp V _ _ (CovariantLabels F) _ (S.obj d.unop) x y
    conv_lhs => rw [← normalizedArrow_pure f (S.obj d.unop) x]
    conv_rhs => rw [← normalizedArrow_pure g (S.obj d.unop) x]
    exact (map_comp_left_parameter (normalizedArrow f) (S.obj d.unop) x y
      ((labelledArity E).map (S.obj d.unop) x)).trans (by
      rw [hrow d.unop y]
      exact (map_comp_left_parameter (normalizedArrow g) (S.obj d.unop) x y
        ((labelledArity E).map (S.obj d.unop) x)).symm)
  apply ObjectProperty.hom_ext
  apply Extension.Triangle.ext
  refine @functor_ext_of_heq V _ _ E.L F.L (EnrichedTheorySpec.lawvereEnrichment E)
    (EnrichedTheorySpec.lawvereEnrichment F) _ _ ?_ ?_
  · funext z
    exact (f.hom.onLabels z).trans (g.hom.onLabels z).symm
  · intro x y
    obtain ⟨a, ax⟩ := (opLabelEquiv Ar).surjective x
    obtain ⟨b, by'⟩ := (opLabelEquiv Ar).surjective y
    have hx : E.lawvereArity.obj a = x := (E.obj.onLabels a).trans ax
    have hy : E.lawvereArity.obj b = y := (E.obj.onLabels b).trans by'
    refine (map_heq (triangleFunctor f) hx.symm hy.symm).trans ?_
    refine (normalizedArrow_hom f b.unop a.unop).symm.trans ?_
    refine (heq_of_eq (hall b.unop a.unop)).trans ?_
    exact (normalizedArrow_hom g b.unop a.unop).trans (map_heq (triangleFunctor g) hx hy)


open WeightedLimitsSpec (homFrom)
open private coendArrow coendArrow_isIso_iff coendArrow_ι coendMap coendMap_ι
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.AbsoluteWeightedArityPresentations

local notation "Coend" => EnrichedTensorCoend.coend
local notation "inj" => EnrichedTensorCoend.ι

/-- The coend of the homs into the small diagram, with composition as comparison. -/
private structure HomColimit {J : Type i} [EnrichedCategory V J] {C : Type*}
    [EnrichedCategory V C] (W : EnrichedFunctor V Jᵒᵖ V) (D : EnrichedFunctor V J C)
    (x y : C) (l : ∀ j : J, W.obj (op j) ⟶ (D.obj j ⟶[V] y)) where
  comparison : Coend W (D.comp V (homFrom x)) ⟶ (x ⟶[V] y)
  isIso_comparison : IsIso comparison
  injection (j : J) : inj W (D.comp V (homFrom x)) j ≫ comparison =
    (β_ _ _).hom ≫ (x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y

private theorem homColimit_of_cocone {J : Type i} [EnrichedCategory V J] {C : Type*}
    [EnrichedCategory V C] {W : EnrichedFunctor V Jᵒᵖ V} {D : EnrichedFunctor V J C}
    {x y : C} (l : ∀ j : J, W.obj (op j) ⟶ (D.obj j ⟶[V] y))
    (c : Cocone W (D.comp V (homFrom x)) (x ⟶[V] y)) (hc : IsColimit c)
    (hl : ∀ j : J, leg c (op j) = l j ≫ (homFrom x).map (D.obj j) y) :
    Nonempty (HomColimit W D x y l) := by
  refine ⟨⟨coendArrow c, (coendArrow_isIso_iff c).2 hc, ?_⟩⟩
  intro j
  rw [coendArrow_ι, hl]
  change _ ≫ uncurry (l j ≫ curry (eComp V x (D.obj j) y)) = _
  rw [uncurry_natural_left, uncurry_curry]
  rfl

private theorem cocone_congr {J : Type i} [EnrichedCategory V J]
    {W : EnrichedFunctor V Jᵒᵖ V} {D D' : EnrichedFunctor V J V} {x : V}
    (e : D = D') (c : Cocone W D x) (hc : IsColimit c) :
    ∃ c' : Cocone W D' x, IsColimit c' ∧ ∀ a : Jᵒᵖ, HEq (leg c' a) (leg c a) := by
  subst D'
  exact ⟨c, hc, fun _ ↦ HEq.rfl⟩

/-- Applying a represented functor to the absolute arity colimit computes each hom-column. -/
private theorem rightHomColimit (hl : LocallySmall Φ) (hs : Saturated Φ)
    (ha : AxiomA Φ) (hb : B1 Φ K) (data : ArityHypotheses Φ I)
    {C : Type*} [EnrichedCategory V C] (F : EnrichedFunctor V Ar C) (x : C) (y : Ar) :
    Nonempty (HomColimit (nervePresheaf I y.val) ((restrictTo I data.presentable).comp V F)
      x (F.obj y) (fun j ↦ F.map ⟨I.obj j, data.presentable j⟩ y)) := by
  let J := restrictTo I data.presentable
  let G := F.comp V (homFrom x)
  have habs := ((AbsoluteWeightedArityPresentations.absolutePresentations
    Φ I hl hs ha hb data).2.2 y.val y.property).2.2.2
      (Presentable Φ) y.property data.presentable G
  obtain ⟨c, hc, hlegs⟩ := habs.1
  have e : J.comp V G = (J.comp V F).comp V (homFrom x) := (enriched_assoc J F _).symm
  obtain ⟨c', hc', hlegs'⟩ := cocone_congr e c hc
  refine homColimit_of_cocone _ c' hc' (fun j ↦ ?_)
  exact eq_of_heq ((hlegs' (op j)).trans (heq_of_eq (hlegs (op j))))

open private dualCompositionUnit image_isColimit_of_unit
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.AbsoluteWeightedArityPresentations

/-- The absolute limit gives the dual coend presentation for each hom-row. -/
private theorem leftHomColimit (hl : LocallySmall Φ) (hs : Saturated Φ)
    (ha : AxiomA Φ) (hb : B1 Φ K) (data : ArityHypotheses Φ I)
    {C : Type*} [EnrichedCategory V C] (F : EnrichedFunctor V Ar C) (x : Ar) (y : C) :
    Nonempty (HomColimit (nervePresheaf (opposite I) (op x.val))
      (opposite ((restrictTo I data.presentable).comp V F)) (op y) (op (F.obj x))
      (fun j ↦ F.map x ⟨I.obj j.unop, data.presentable j.unop⟩)) := by
  let J := restrictTo I data.presentable
  let G := (opposite F).comp V (homFrom (op y))
  let c := WeightedLimits.mapCocone G
    (WeightedArityNerveSpec.evaluationCocone (opposite J) (op x))
  have hx := (AbsoluteWeightedArityPresentations.absolutePresentations.{w,v,i,u,u}
    Φ I hl hs ha hb data).2.2 x.val x.property
  obtain ⟨k, hk⟩ := dualCompositionUnit Φ I x.val x.property hx.1 hx.2.1
  have hc : IsColimit c := image_isColimit_of_unit
    (I := opposite J) (a := op x) (fun a b ↦ data.fullyFaithful b.unop a.unop) G k hk
  have e : (opposite J).comp V G =
      (opposite (J.comp V F)).comp V (homFrom (op y)) :=
    (enriched_assoc (opposite J) (opposite F) _).symm
  obtain ⟨c', hc', hlegs'⟩ := cocone_congr e c hc
  refine homColimit_of_cocone _ c' hc' (fun j ↦ ?_)
  refine eq_of_heq ((hlegs' (op j)).trans (heq_of_eq ?_))
  change leg (WeightedLimits.mapCocone G
    (WeightedArityNerveSpec.evaluationCocone (opposite J) (op x))) (op j) = _
  rw [WeightedLimits.mapCocone_leg, WeightedArityNerve.evaluationCocone_leg]
  erw [Category.id_comp]
  rfl

/-- Extend a map of diagrams through the two hom-column presentations. -/
private def extendHomColumn {J : Type i} [EnrichedCategory V J]
    {C : Type*} [EnrichedCategory V C] {C' : Type*} [EnrichedCategory V C']
    {W : EnrichedFunctor V Jᵒᵖ V} {D : EnrichedFunctor V J C} {D' : EnrichedFunctor V J C'}
    {x y : C} {x' y' : C'}
    {l : ∀ j : J, W.obj (op j) ⟶ (D.obj j ⟶[V] y)}
    {l' : ∀ j : J, W.obj (op j) ⟶ (D'.obj j ⟶[V] y')}
    (A : HomColimit W D x y l) (B : HomColimit W D' x' y' l')
    (t : StrictNatTrans (D.comp V (homFrom x)) (D'.comp V (homFrom x'))) :
    (x ⟶[V] y) ⟶ (x' ⟶[V] y') :=
  letI := A.isIso_comparison
  inv A.comparison ≫ coendMap W t ≫ B.comparison

section ColumnMaps

variable {J : Type i} [EnrichedCategory V J]
  {C : Type*} [EnrichedCategory V C] {C' : Type*} [EnrichedCategory V C']
  {W : EnrichedFunctor V Jᵒᵖ V} {D : EnrichedFunctor V J C} {D' : EnrichedFunctor V J C'}
  {x y : C} {x' y' : C'}
  {l : ∀ j : J, W.obj (op j) ⟶ (D.obj j ⟶[V] y)}
  {l' : ∀ j : J, W.obj (op j) ⟶ (D'.obj j ⟶[V] y')}

/-- The action on a coend summand is the given map on the small hom-object. -/
private theorem extendHomColumn_comp
    (A : HomColimit W D x y l) (B : HomColimit W D' x' y' l')
    (t : StrictNatTrans (D.comp V (homFrom x)) (D'.comp V (homFrom x'))) (j : J) :
    (x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y ≫ extendHomColumn A B t =
      (uncurry' (t.app j) ⊗ₘ l' j) ≫ eComp V x' (D'.obj j) y' := by
  letI := A.isIso_comparison
  apply (cancel_epi (β_ (W.obj (op j)) (x ⟶[V] D.obj j)).hom).1
  let A' := D.comp V (homFrom x)
  let B' := D'.comp V (homFrom x')
  have h : inj W A' j ≫ A.comparison ≫ extendHomColumn A B t =
      (W.obj (op j) ◁ uncurry' (t.app j)) ≫ inj W B' j ≫ B.comparison := by
    unfold extendHomColumn
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, coendMap_ι, Category.assoc]
  calc
    _ = inj W A' j ≫ A.comparison ≫ extendHomColumn A B t := by
      have ha := congrArg (fun m ↦ m ≫ extendHomColumn A B t) (A.injection j)
      exact (by simpa only [Category.assoc] using ha.symm)
    _ = _ := by
      rw [h, B.injection]
      let tj : (x ⟶[V] D.obj j) ⟶ (x' ⟶[V] D'.obj j) := uncurry' (t.app j)
      change W.obj (op j) ◁ tj ≫ (β_ _ _).hom ≫ _ ≫ _ =
        (β_ _ _).hom ≫ (tj ⊗ₘ l' j) ≫ _
      rw [braiding_naturality_right_assoc, tensorHom_def_assoc]

/-- Composition with the small cocone legs detects maps out of the hom-column. -/
private theorem homColimit_ext (A : HomColimit W D x y l) {Z : V}
    {f g : (x ⟶[V] y) ⟶ Z}
    (h : ∀ j : J, (x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y ≫ f =
      (x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y ≫ g) : f = g := by
  letI := A.isIso_comparison
  apply (cancel_epi A.comparison).1
  apply EnrichedTensorCoend.hom_ext
  intro j
  rw [← Category.assoc, ← Category.assoc, A.injection]
  simp only [Category.assoc, h j]

/-- The same test works with another hom-object tensored on the right. -/
private theorem homColimit_tensorRight_ext (A : HomColimit W D x y l) {P Z : V}
    {f g : (x ⟶[V] y) ⊗ P ⟶ Z}
    (h : ∀ j : J, (((x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y) ▷ P) ≫ f =
      (((x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y) ▷ P) ≫ g) : f = g := by
  letI := A.isIso_comparison
  let e := whiskerRightIso (asIso A.comparison) P
  apply (cancel_epi e.hom).1
  apply EnrichedTensorCoend.tensor_hom_ext
  intro j
  change (inj W (D.comp V (homFrom x)) j ▷ P) ≫ (A.comparison ▷ P) ≫ f =
    (inj W (D.comp V (homFrom x)) j ▷ P) ≫ (A.comparison ▷ P) ≫ g
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, A.injection]
  simp only [comp_whiskerRight, Category.assoc]
  exact congrArg (fun p ↦ ((β_ (W.obj (op j)) (x ⟶[V] D.obj j)).hom ▷ P) ≫ p)
    (by simpa only [comp_whiskerRight, Category.assoc] using h j)

/-- The same test works with another hom-object tensored on the left. -/
private theorem homColimit_tensorLeft_ext (A : HomColimit W D x y l) {P Z : V}
    {f g : P ⊗ (x ⟶[V] y) ⟶ Z}
    (h : ∀ j : J, (P ◁ ((x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y)) ≫ f =
      (P ◁ ((x ⟶[V] D.obj j) ◁ l j ≫ eComp V x (D.obj j) y)) ≫ g) : f = g := by
  apply (cancel_epi (β_ (x ⟶[V] y) P).hom).1
  apply homColimit_tensorRight_ext A
  intro j
  rwa [braiding_naturality_left_assoc, braiding_naturality_left_assoc, h j]

end ColumnMaps

section RowTests

variable {J : Type i} [EnrichedCategory V J]
  {C : Type*} [EnrichedCategory V C] {W : EnrichedFunctor V Jᵒᵖ V}
  {D : EnrichedFunctor V J Cᵒᵖ} {x y : C}
  {l : ∀ j : J, W.obj (op j) ⟶ (x ⟶[V] (D.obj j).unop)}

private theorem opposite_composition (j : J) :
    (op y ⟶[V] D.obj j) ◁ l j ≫ eComp V (op y) (D.obj j) (op x) =
      (β_ ((D.obj j).unop ⟶[V] y) (W.obj (op j))).hom ≫
        l j ▷ ((D.obj j).unop ⟶[V] y) ≫ eComp V x (D.obj j).unop y := by
  rw [eComp_op_eq]
  change ((D.obj j).unop ⟶[V] y) ◁ l j ≫
      (β_ ((D.obj j).unop ⟶[V] y) (x ⟶[V] (D.obj j).unop)).hom ≫
      eComp V x (D.obj j).unop y = _
  rw [braiding_naturality_right_assoc]

private theorem homRow_ext (A : HomColimit W D (op y) (op x) l) {Z : V}
    {f g : (x ⟶[V] y) ⟶ Z}
    (h : ∀ j : J, l j ▷ ((D.obj j).unop ⟶[V] y) ≫ eComp V x (D.obj j).unop y ≫ f =
      l j ▷ ((D.obj j).unop ⟶[V] y) ≫ eComp V x (D.obj j).unop y ≫ g) : f = g := by
  apply homColimit_ext A
  intro j
  rw [← Category.assoc, ← Category.assoc, opposite_composition, Category.assoc,
    Category.assoc, h j]
  simp only [Category.assoc]

private theorem homRow_tensorRight_ext (A : HomColimit W D (op y) (op x) l) {P Z : V}
    {f g : (x ⟶[V] y) ⊗ P ⟶ Z}
    (h : ∀ j : J, ((l j ▷ ((D.obj j).unop ⟶[V] y) ≫ eComp V x (D.obj j).unop y) ▷ P) ≫ f =
      ((l j ▷ ((D.obj j).unop ⟶[V] y) ≫ eComp V x (D.obj j).unop y) ▷ P) ≫ g) : f = g := by
  apply homColimit_tensorRight_ext A
  intro j
  rw [opposite_composition]
  simp only [comp_whiskerRight, Category.assoc]
  exact congrArg (fun p ↦ ((β_ ((D.obj j).unop ⟶[V] y) (W.obj (op j))).hom ▷ P) ≫ p)
    (by simpa only [comp_whiskerRight, Category.assoc] using h j)

private theorem homRow_tensorLeft_ext (A : HomColimit W D (op y) (op x) l) {P Z : V}
    {f g : P ⊗ (x ⟶[V] y) ⟶ Z}
    (h : ∀ j : J, (P ◁ (l j ▷ ((D.obj j).unop ⟶[V] y) ≫ eComp V x (D.obj j).unop y)) ≫ f =
      (P ◁ (l j ▷ ((D.obj j).unop ⟶[V] y) ≫ eComp V x (D.obj j).unop y)) ≫ g) : f = g := by
  apply (cancel_epi (β_ (x ⟶[V] y) P).hom).1
  apply homRow_tensorRight_ext A
  intro j
  rw [braiding_naturality_left_assoc, braiding_naturality_left_assoc, h j]

end RowTests

section CompositionWithLegs

variable {C : Type*} [EnrichedCategory V C] {P : V}

@[reassoc]
private theorem compose_postcomposition (a b c d : C) (p : P ⟶ (c ⟶[V] d)) :
    (a ⟶[V] b) ◁ ((b ⟶[V] c) ◁ p ≫ eComp V b c d) ≫ eComp V a b d =
      (α_ (a ⟶[V] b) (b ⟶[V] c) P).inv ≫ eComp V a b c ▷ P ≫
        (a ⟶[V] c) ◁ p ≫ eComp V a c d := by
  rw [whiskerLeft_comp_assoc, ← e_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc]

@[reassoc]
private theorem compose_middle (a b c d : C) (p : P ⟶ (b ⟶[V] c)) :
    (((a ⟶[V] b) ◁ p ≫ eComp V a b c) ▷ (c ⟶[V] d)) ≫ eComp V a c d =
      (α_ (a ⟶[V] b) P (c ⟶[V] d)).hom ≫
        (a ⟶[V] b) ◁ (p ▷ (c ⟶[V] d) ≫ eComp V b c d) ≫ eComp V a b d := by
  rw [comp_whiskerRight_assoc, ← e_assoc', associator_naturality_middle_assoc, whiskerLeft_comp_assoc]

@[reassoc]
private theorem compose_middle_reverse (a b c d : C) (p : P ⟶ (b ⟶[V] c)) :
    (a ⟶[V] b) ◁ (p ▷ (c ⟶[V] d) ≫ eComp V b c d) ≫ eComp V a b d =
      (α_ (a ⟶[V] b) P (c ⟶[V] d)).inv ≫
        (((a ⟶[V] b) ◁ p ≫ eComp V a b c) ▷ (c ⟶[V] d)) ≫ eComp V a c d := by
  rw [compose_middle, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem compose_precomposition (a b c d : C) (p : P ⟶ (a ⟶[V] b)) :
    ((p ▷ (b ⟶[V] c) ≫ eComp V a b c) ▷ (c ⟶[V] d)) ≫ eComp V a c d =
      (α_ P (b ⟶[V] c) (c ⟶[V] d)).hom ≫ P ◁ eComp V b c d ≫
        p ▷ (b ⟶[V] d) ≫ eComp V a b d := by
  rw [comp_whiskerRight_assoc, ← e_assoc', associator_naturality_left_assoc, whisker_exchange_assoc]

@[reassoc]
private theorem tensor_comp_assoc (a b c d : C) {Q R S : V}
    (f : Q ⟶ (a ⟶[V] b)) (g : R ⟶ (b ⟶[V] c)) (k : S ⟶ (c ⟶[V] d)) :
    (((f ⊗ₘ g) ≫ eComp V a b c) ⊗ₘ k) ≫ eComp V a c d =
      (α_ Q R S).hom ≫ (f ⊗ₘ ((g ⊗ₘ k) ≫ eComp V b c d)) ≫ eComp V a b d := by
  rw [← tensorHom_comp_whiskerRight_assoc, ← e_assoc', associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc]

end CompositionWithLegs

section ExtendTriangles

private abbrev smallArity (a : A₀) : Ar := ⟨I.obj a, hI a⟩

private abbrev smallMap
    {E F : Lawvere (A := Ar) Φ}
    (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F) (a b : A₀) :
    @Quiver.Hom V _ ((normalizedDiagram I hI E).obj a ⟶[V] (normalizedDiagram I hI E).obj b)
      ((normalizedDiagram I hI F).obj a ⟶[V] (normalizedDiagram I hI F).obj b) :=
  (normalizedArrow t).map a b

private theorem smallMap_comp
    {E F : Lawvere (A := Ar) Φ}
    (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F) (a b c : A₀) :
    eComp V ((normalizedDiagram I hI E).obj a) ((normalizedDiagram I hI E).obj b)
        ((normalizedDiagram I hI E).obj c) ≫ smallMap I hI h t a c =
      (smallMap I hI h t a b ⊗ₘ smallMap I hI h t b c) ≫
        eComp V ((normalizedDiagram I hI F).obj a) ((normalizedDiagram I hI F).obj b)
          ((normalizedDiagram I hI F).obj c) :=
  (normalizedArrow t).map_comp a b c

private theorem smallMap_arity
    {E F : Lawvere (A := Ar) Φ}
    (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F) (a b : A₀) :
    (normalizedDiagram I hI E).map a b ≫ smallMap I hI h t a b =
      (normalizedDiagram I hI F).map a b :=
  normalizedArrow_pure t a b

private theorem smallMap_pure
    {E F : Lawvere (A := Ar) Φ}
    (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F) (hf : EnrichedBasicsSpec.fullyFaithful I) (a b : A₀) :
    (labelledArity E).map (smallArity I hI a) (smallArity I hI b) ≫ smallMap I hI h t a b =
      (labelledArity F).map (smallArity I hI a) (smallArity I hI b) := by
  letI := hf a b
  apply (cancel_epi (I.map a b)).1
  rw [← Category.assoc]
  exact smallMap_arity I hI h t a b

open private naturality_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private def smallColumn
    {E F : Lawvere (A := Ar) Φ}
    (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F) (a : A₀) :
    StrictNatTrans ((normalizedDiagram I hI E).comp V
      (homFrom ((normalizedDiagram I hI E).obj a)))
      ((normalizedDiagram I hI F).comp V (homFrom ((normalizedDiagram I hI F).obj a))) where
  app b := curry' (smallMap I hI h t a b)
  naturality := by
    apply (naturality_iff _).2
    intro b c
    let J := normalizedDiagram I hI E
    let J' := normalizedDiagram I hI F
    change uncurry (J.map b c ≫ curry (eComp V (J.obj a) (J.obj b) (J.obj c))) ≫
        smallMap I hI h t a c =
      (smallMap I hI h t a b ▷ (b ⟶[V] c)) ≫
        uncurry (J'.map b c ≫ curry (eComp V (J'.obj a) (J'.obj b) (J'.obj c)))
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry, Category.assoc]
    have eq := smallMap_arity I hI h t b c
    erw [← eq, ← tensorHom_def_assoc, smallMap_comp I hI h t a b c,
      whiskerLeft_comp_tensorHom_assoc]

private def extendRight
    {E F : Lawvere (A := Ar) Φ}
    (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a : A₀) (y : Ar) :
    @Quiver.Hom V _ (((normalizedDiagram I hI E).obj a) ⟶[V] (labelledArity E).obj y)
      (((normalizedDiagram I hI F).obj a) ⟶[V] (labelledArity F).obj y) :=
  extendHomColumn
    (Classical.choice (rightHomColimit I hl hs ha hb data (labelledArity E)
      ((normalizedDiagram I hI E).obj a) y))
    (Classical.choice (rightHomColimit I hl hs ha hb data (labelledArity F)
      ((normalizedDiagram I hI F).obj a) y))
    (smallColumn I hI h t a)

private theorem extendRight_comp
    {E F : Lawvere (A := Ar) Φ}
    (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a d : A₀) (y : Ar) :
    (((normalizedDiagram I hI E).obj a) ⟶[V] ((normalizedDiagram I hI E).obj d)) ◁
        (labelledArity E).map (smallArity I hI d) y ≫
      eComp V ((normalizedDiagram I hI E).obj a) ((normalizedDiagram I hI E).obj d)
        ((labelledArity E).obj y) ≫ extendRight I hI h t hl hs ha hb data a y =
      (smallMap I hI h t a d ⊗ₘ (labelledArity F).map (smallArity I hI d) y) ≫
        eComp V ((normalizedDiagram I hI F).obj a) ((normalizedDiagram I hI F).obj d)
          ((labelledArity F).obj y) := by
  unfold extendRight
  have q := extendHomColumn_comp
    (Classical.choice (rightHomColimit I hl hs ha hb data (labelledArity E)
      ((normalizedDiagram I hI E).obj a) y))
    (Classical.choice (rightHomColimit I hl hs ha hb data (labelledArity F)
      ((normalizedDiagram I hI F).obj a) y))
    (smallColumn I hI h t a) d
  simpa only [smallColumn, uncurry'_curry'] using! q

local notation "jE[" E "]" => labelledArity E
local notation "dE[" E "]" => normalizedDiagram I hI E
local notation "s" => smallArity I hI

/-- The first extension commutes with composition by any arrow between small labels. -/
private theorem extendRight_composition
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a b : A₀) (y : Ar) :
    eComp V (dE[E].obj a) (dE[E].obj b) (jE[E].obj y) ≫ extendRight I hI h t hl hs ha hb data a y =
      (smallMap I hI h t a b ⊗ₘ extendRight I hI h t hl hs ha hb data b y) ≫
        eComp V (dE[F].obj a) (dE[F].obj b) (jE[F].obj y) := by
  apply homColimit_tensorLeft_ext (Classical.choice
    (rightHomColimit I hl hs ha hb data jE[E] (dE[E].obj b) y))
  intro d
  let A := dE[E].obj a
  let B := dE[E].obj b
  let D := dE[E].obj d
  let Y := jE[E].obj y
  let A' := dE[F].obj a
  let B' := dE[F].obj b
  let D' := dE[F].obj d
  let Y' := jE[F].obj y
  let U := (nervePresheaf I y.val).obj (op d)
  let l : U ⟶ (D ⟶[V] Y) := jE[E].map (s d) y
  let l' : U ⟶ (D' ⟶[V] Y') := jE[F].map (s d) y
  let f := smallMap I hI h t a b
  let g := smallMap I hI h t b d
  let k := smallMap I hI h t a d
  let r := extendRight I hI h t hl hs ha hb data a y
  let r' := extendRight I hI h t hl hs ha hb data b y
  have h₁ : (A ⟶[V] D) ◁ l ≫ eComp V A D Y ≫ r = (k ⊗ₘ l') ≫ eComp V A' D' Y' :=
    extendRight_comp I hI h t hl hs ha hb data a d y
  have h₂ : (B ⟶[V] D) ◁ l ≫ eComp V B D Y ≫ r' = (g ⊗ₘ l') ≫ eComp V B' D' Y' :=
    extendRight_comp I hI h t hl hs ha hb data b d y
  have h₃ : eComp V A B D ≫ k = (f ⊗ₘ g) ≫ eComp V A' B' D' :=
    smallMap_comp I hI h t a b d
  change (A ⟶[V] B) ◁ ((B ⟶[V] D) ◁ l ≫ eComp V B D Y) ≫
      (eComp V A B Y ≫ r) =
    (A ⟶[V] B) ◁ ((B ⟶[V] D) ◁ l ≫ eComp V B D Y) ≫
      (f ⊗ₘ r') ≫ eComp V A' B' Y'
  rw [compose_postcomposition_assoc, h₁, whiskerRight_comp_tensorHom_assoc, h₃,
    whiskerLeft_comp_tensorHom_assoc, Category.assoc, h₂,
    ← tensorHom_comp_whiskerRight_assoc, ← associator_inv_naturality_assoc,
    e_assoc, tensorHom_comp_whiskerLeft_assoc]

/-- The first extension sends pure arity arrows to pure arity arrows. -/
private theorem extendRight_pure
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a : A₀) (y : Ar) :
    jE[E].map (s a) y ≫ extendRight I hI h t hl hs ha hb data a y = jE[F].map (s a) y := by
  apply homColimit_ext (Classical.choice
    (rightHomColimit I hl hs ha hb data (EnrichedFunctor.id V Ar) (s a) y))
  intro d
  change ((s a ⟶[V] s d) ◁ 𝟙 (s d ⟶[V] y)) ≫
    eComp V (s a) (s d) y ≫ jE[E].map (s a) y ≫
      extendRight I hI h t hl hs ha hb data a y =
    ((s a ⟶[V] s d) ◁ 𝟙 (s d ⟶[V] y)) ≫
      eComp V (s a) (s d) y ≫ jE[F].map (s a) y
  simp only [whiskerLeft_id, Category.id_comp]
  erw [jE[E].map_comp_assoc, tensorHom_def_assoc,
    extendRight_comp I hI h t hl hs ha hb data a d y,
    whiskerRight_comp_tensorHom_assoc, smallMap_pure I hI h t data.fullyFaithful a d,
    ← jE[F].map_comp]

/-- The first extension has the prescribed small hom maps. -/
private theorem extendRight_small
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a b : A₀) :
    extendRight I hI h t hl hs ha hb data a (s b) = smallMap I hI h t a b := by
  apply homColimit_ext (Classical.choice
    (rightHomColimit I hl hs ha hb data jE[E] (dE[E].obj a) (s b)))
  intro d
  change (dE[E].obj a ⟶[V] dE[E].obj d) ◁ jE[E].map (s d) (s b) ≫
    eComp V (dE[E].obj a) (dE[E].obj d) (dE[E].obj b) ≫
      extendRight I hI h t hl hs ha hb data a (s b) =
    (dE[E].obj a ⟶[V] dE[E].obj d) ◁ jE[E].map (s d) (s b) ≫
      eComp V (dE[E].obj a) (dE[E].obj d) (dE[E].obj b) ≫ smallMap I hI h t a b
  erw [extendRight_comp I hI h t hl hs ha hb data a d (s b),
    smallMap_comp I hI h t a d b, whiskerLeft_comp_tensorHom_assoc,
    smallMap_pure I hI h t data.fullyFaithful d b]
  rfl

/-- The first extension is natural in the small source, for the second coend. -/
private def extendedRow
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (y : Ar) :
    StrictNatTrans ((opposite dE[E]).comp V (homFrom (op (jE[E].obj y))))
      ((opposite dE[F]).comp V (homFrom (op (jE[F].obj y)))) where
  app a := curry' (extendRight I hI h t hl hs ha hb data a.unop y)
  naturality := by
    apply (naturality_iff _).2
    intro a b
    let A := dE[E].obj b.unop
    let B := dE[E].obj a.unop
    let Y := jE[E].obj y
    let A' := dE[F].obj b.unop
    let B' := dE[F].obj a.unop
    let Y' := jE[F].obj y
    let p := dE[E].map b.unop a.unop
    let p' := dE[F].map b.unop a.unop
    let f := extendRight I hI h t hl hs ha hb data a.unop y
    let g := extendRight I hI h t hl hs ha hb data b.unop y
    change uncurry (p ≫ curry (eComp V (op Y) (op B) (op A))) ≫ g =
      f ▷ (a ⟶[V] b) ≫ uncurry (p' ≫ curry (eComp V (op Y') (op B') (op A')))
    simp only [uncurry_natural_left, uncurry_curry, eComp_op_eq, Category.assoc]
    change (B ⟶[V] Y) ◁ p ≫ (β_ _ _).hom ≫ eComp V A B Y ≫ g =
      f ▷ (a ⟶[V] b) ≫ (B' ⟶[V] Y') ◁ p' ≫ (β_ _ _).hom ≫ eComp V A' B' Y'
    have hc : eComp V A B Y ≫ g =
        (smallMap I hI h t b.unop a.unop ⊗ₘ f) ≫ eComp V A' B' Y' :=
      extendRight_composition I hI h t hl hs ha hb data b.unop a.unop y
    have hp : p ≫ smallMap I hI h t b.unop a.unop = p' :=
      smallMap_arity I hI h t b.unop a.unop
    rw [braiding_naturality_right_assoc, hc, whiskerRight_comp_tensorHom_assoc, hp,
      ← tensorHom_def_assoc, braiding_naturality_assoc]
    rfl

/-- The hom action obtained by extending at both endpoints. -/
private def extendHom
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (x y : Ar) :
    @Quiver.Hom V _ (jE[E].obj x ⟶[V] jE[E].obj y) (jE[F].obj x ⟶[V] jE[F].obj y) :=
  extendHomColumn (C := (CovariantLabels E)ᵒᵖ) (C' := (CovariantLabels F)ᵒᵖ)
    (Classical.choice (leftHomColimit I hl hs ha hb data jE[E] x (jE[E].obj y)))
    (Classical.choice (leftHomColimit I hl hs ha hb data jE[F] x (jE[F].obj y)))
    (extendedRow I hI h t hl hs ha hb data y)

/-- The second extension respects precomposition by the original cocone legs. -/
private theorem extendHom_comp
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (x y : Ar) (a : A₀) :
    jE[E].map x (s a) ▷ (dE[E].obj a ⟶[V] jE[E].obj y) ≫
        eComp V (jE[E].obj x) (dE[E].obj a) (jE[E].obj y) ≫
          extendHom I hI h t hl hs ha hb data x y =
      (jE[F].map x (s a) ⊗ₘ extendRight I hI h t hl hs ha hb data a y) ≫
        eComp V (jE[F].obj x) (dE[F].obj a) (jE[F].obj y) := by
  let X := jE[E].obj x
  let A := dE[E].obj a
  let Y := jE[E].obj y
  let X' := jE[F].obj x
  let A' := dE[F].obj a
  let Y' := jE[F].obj y
  let l : (x ⟶[V] s a) ⟶ (X ⟶[V] A) := jE[E].map x (s a)
  let l' : (x ⟶[V] s a) ⟶ (X' ⟶[V] A') := jE[F].map x (s a)
  let f := extendRight I hI h t hl hs ha hb data a y
  let g := extendHom I hI h t hl hs ha hb data x y
  have q := extendHomColumn_comp
    (Classical.choice (leftHomColimit I hl hs ha hb data jE[E] x (jE[E].obj y)))
    (Classical.choice (leftHomColimit I hl hs ha hb data jE[F] x (jE[F].obj y)))
    (extendedRow I hI h t hl hs ha hb data y) (op a)
  have q' : (A ⟶[V] Y) ◁ l ≫ eComp V (op Y) (op A) (op X) ≫ g =
      (f ⊗ₘ l') ≫ eComp V (op Y') (op A') (op X') := by
    simpa only [extendedRow, uncurry'_curry'] using! q
  simp only [eComp_op_eq, Category.assoc] at q'
  rw [braiding_naturality_right_assoc, braiding_naturality_assoc] at q'
  exact (cancel_epi (β_ _ _).hom).1 q'

/-- The extended hom maps commute with the full arity functors. -/
private theorem extendHom_pure
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (x y : Ar) :
    jE[E].map x y ≫ extendHom I hI h t hl hs ha hb data x y = jE[F].map x y := by
  apply homRow_ext (Classical.choice
    (leftHomColimit I hl hs ha hb data (EnrichedFunctor.id V Ar) x y))
  intro d
  let a := d.unop
  change (𝟙 (x ⟶[V] s a) ▷ (s a ⟶[V] y)) ≫ eComp V x (s a) y ≫ jE[E].map x y ≫
        extendHom I hI h t hl hs ha hb data x y =
    (𝟙 (x ⟶[V] s a) ▷ (s a ⟶[V] y)) ≫ eComp V x (s a) y ≫ jE[F].map x y
  simp only [id_whiskerRight, Category.id_comp]
  erw [jE[E].map_comp_assoc, tensorHom_def'_assoc,
    extendHom_comp I hI h t hl hs ha hb data x y a, whiskerLeft_comp_tensorHom_assoc,
    extendRight_pure I hI h t hl hs ha hb data a y, ← jE[F].map_comp]

/-- Extending at a source already in the small arities recovers the first extension. -/
private theorem extendHom_small_source
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a : A₀) (y : Ar) :
    extendHom I hI h t hl hs ha hb data (s a) y = extendRight I hI h t hl hs ha hb data a y := by
  apply homRow_ext (Classical.choice (leftHomColimit I hl hs ha hb data jE[E] (s a) (jE[E].obj y)))
  intro d
  let b := d.unop
  change (jE[E].map (s a) (s b) ▷ (dE[E].obj b ⟶[V] jE[E].obj y)) ≫
      eComp V (dE[E].obj a) (dE[E].obj b) (jE[E].obj y) ≫
      extendHom I hI h t hl hs ha hb data (s a) y =
    (jE[E].map (s a) (s b) ▷ (dE[E].obj b ⟶[V] jE[E].obj y)) ≫
      eComp V (dE[E].obj a) (dE[E].obj b) (jE[E].obj y) ≫
      extendRight I hI h t hl hs ha hb data a y
  erw [extendHom_comp I hI h t hl hs ha hb data (s a) y b,
    extendRight_composition I hI h t hl hs ha hb data a b y, whiskerRight_comp_tensorHom_assoc,
    smallMap_pure I hI h t data.fullyFaithful a b]
  rfl

/-- The first extension preserves postcomposition by any pure arrow. -/
private theorem extendRight_postcompose
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a : A₀) (y z : Ar) :
    (dE[E].obj a ⟶[V] jE[E].obj y) ◁ jE[E].map y z ≫
        eComp V (dE[E].obj a) (jE[E].obj y) (jE[E].obj z) ≫
          extendRight I hI h t hl hs ha hb data a z =
      (extendRight I hI h t hl hs ha hb data a y ⊗ₘ jE[F].map y z) ≫
        eComp V (dE[F].obj a) (jE[F].obj y) (jE[F].obj z) := by
  apply homColimit_tensorRight_ext (Classical.choice
    (rightHomColimit I hl hs ha hb data jE[E] (dE[E].obj a) y))
  intro b
  let A := dE[E].obj a
  let B := dE[E].obj b
  let Y := jE[E].obj y
  let Z := jE[E].obj z
  let A' := dE[F].obj a
  let B' := dE[F].obj b
  let Y' := jE[F].obj y
  let Z' := jE[F].obj z
  let U := s b ⟶[V] y
  let T := y ⟶[V] z
  let l : U ⟶ (B ⟶[V] Y) := jE[E].map (s b) y
  let p : T ⟶ (Y ⟶[V] Z) := jE[E].map y z
  let l' : U ⟶ (B' ⟶[V] Y') := jE[F].map (s b) y
  let p' : T ⟶ (Y' ⟶[V] Z') := jE[F].map y z
  let f := smallMap I hI h t a b
  let ry := extendRight I hI h t hl hs ha hb data a y
  let rz := extendRight I hI h t hl hs ha hb data a z
  let gen := (A ⟶[V] B) ◁ l ≫ eComp V A B Y
  have hy : gen ≫ ry = (f ⊗ₘ l') ≫ eComp V A' B' Y' := by
    simpa only [gen, Category.assoc] using!
      extendRight_comp I hI h t hl hs ha hb data a b y
  have hz : (A ⟶[V] B) ◁ jE[E].map (s b) z ≫ eComp V A B Z ≫ rz =
      (f ⊗ₘ jE[F].map (s b) z) ≫ eComp V A' B' Z' :=
    extendRight_comp I hI h t hl hs ha hb data a b z
  have he : (l ⊗ₘ p) ≫ eComp V B Y Z =
      eComp V (s b) y z ≫ jE[E].map (s b) z := (jE[E].map_comp (s b) y z).symm
  have hf : (l' ⊗ₘ p') ≫ eComp V B' Y' Z' =
      eComp V (s b) y z ≫ jE[F].map (s b) z := (jE[F].map_comp (s b) y z).symm
  change (gen ▷ T) ≫ (A ⟶[V] Y) ◁ p ≫ eComp V A Y Z ≫ rz =
    (gen ▷ T) ≫ (ry ⊗ₘ p') ≫ eComp V A' Y' Z'
  rw [← tensorHom_def_assoc, whiskerRight_comp_tensorHom_assoc, hy]
  have hg : gen = (𝟙 (A ⟶[V] B) ⊗ₘ l) ≫ eComp V A B Y := by
    rw [tensorHom_def, id_whiskerRight, Category.id_comp]
  rw [hg, tensor_comp_assoc, tensor_comp_assoc_assoc, he, hf, id_tensorHom,
    whiskerLeft_comp_assoc, hz, whiskerLeft_comp_tensorHom_assoc]

/-- Composition out of a small source commutes with the extended action. -/
private theorem extendRight_composition_full
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (a : A₀) (y z : Ar) :
    eComp V (dE[E].obj a) (jE[E].obj y) (jE[E].obj z) ≫
        extendRight I hI h t hl hs ha hb data a z =
      (extendRight I hI h t hl hs ha hb data a y ⊗ₘ extendHom I hI h t hl hs ha hb data y z) ≫
        eComp V (dE[F].obj a) (jE[F].obj y) (jE[F].obj z) := by
  apply homRow_tensorLeft_ext (Classical.choice
    (leftHomColimit I hl hs ha hb data jE[E] y (jE[E].obj z)))
  intro d
  let b := d.unop
  let A := dE[E].obj a
  let Y := jE[E].obj y
  let B := dE[E].obj b
  let Z := jE[E].obj z
  let A' := dE[F].obj a
  let Y' := jE[F].obj y
  let B' := dE[F].obj b
  let Z' := jE[F].obj z
  let p : (y ⟶[V] s b) ⟶ (Y ⟶[V] B) := jE[E].map y (s b)
  let p' : (y ⟶[V] s b) ⟶ (Y' ⟶[V] B') := jE[F].map y (s b)
  let gen := p ▷ (B ⟶[V] Z) ≫ eComp V Y B Z
  let ry := extendRight I hI h t hl hs ha hb data a y
  let rz := extendRight I hI h t hl hs ha hb data a z
  let rb := extendRight I hI h t hl hs ha hb data a (s b)
  let bz := extendRight I hI h t hl hs ha hb data b z
  let yz := extendHom I hI h t hl hs ha hb data y z
  have hg : gen ≫ yz = (p' ⊗ₘ bz) ≫ eComp V Y' B' Z' := by
    simpa only [gen, Category.assoc] using!
      extendHom_comp I hI h t hl hs ha hb data y z b
  have hc : eComp V A B Z ≫ rz = (rb ⊗ₘ bz) ≫ eComp V A' B' Z' := by
    dsimp only [rb]
    erw [extendRight_small I hI h t hl hs ha hb data a b]
    exact extendRight_composition I hI h t hl hs ha hb data a b z
  have hp : (A ⟶[V] Y) ◁ p ≫ eComp V A Y B ≫ rb =
      (ry ⊗ₘ p') ≫ eComp V A' Y' B' :=
    extendRight_postcompose I hI h t hl hs ha hb data a y (s b)
  change (A ⟶[V] Y) ◁ gen ≫ (eComp V A Y Z ≫ rz) =
    (A ⟶[V] Y) ◁ gen ≫ (ry ⊗ₘ yz) ≫ eComp V A' Y' Z'
  rw [compose_middle_reverse_assoc, hc, whiskerRight_comp_tensorHom_assoc]
  simp only [Category.assoc]
  rw [hp, tensor_comp_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp_tensorHom_assoc, hg]

/-- The two-variable extension preserves enriched composition on all hom-objects. -/
private theorem extendHom_composition
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) (x y z : Ar) :
    eComp V (jE[E].obj x) (jE[E].obj y) (jE[E].obj z) ≫
        extendHom I hI h t hl hs ha hb data x z =
      (extendHom I hI h t hl hs ha hb data x y ⊗ₘ extendHom I hI h t hl hs ha hb data y z) ≫
        eComp V (jE[F].obj x) (jE[F].obj y) (jE[F].obj z) := by
  apply homRow_tensorRight_ext (Classical.choice
    (leftHomColimit I hl hs ha hb data jE[E] x (jE[E].obj y)))
  intro d
  let a := d.unop
  let X := jE[E].obj x
  let A := dE[E].obj a
  let Y := jE[E].obj y
  let Z := jE[E].obj z
  let X' := jE[F].obj x
  let A' := dE[F].obj a
  let Y' := jE[F].obj y
  let Z' := jE[F].obj z
  let p : (x ⟶[V] s a) ⟶ (X ⟶[V] A) := jE[E].map x (s a)
  let p' : (x ⟶[V] s a) ⟶ (X' ⟶[V] A') := jE[F].map x (s a)
  let gen := p ▷ (A ⟶[V] Y) ≫ eComp V X A Y
  let xy := extendHom I hI h t hl hs ha hb data x y
  let xz := extendHom I hI h t hl hs ha hb data x z
  let yz := extendHom I hI h t hl hs ha hb data y z
  let ay := extendRight I hI h t hl hs ha hb data a y
  let az := extendRight I hI h t hl hs ha hb data a z
  have hxy : gen ≫ xy = (p' ⊗ₘ ay) ≫ eComp V X' A' Y' := by
    simpa only [gen, Category.assoc] using!
      extendHom_comp I hI h t hl hs ha hb data x y a
  have hxz : p ▷ (A ⟶[V] Z) ≫ eComp V X A Z ≫ xz =
      (p' ⊗ₘ az) ≫ eComp V X' A' Z' :=
    extendHom_comp I hI h t hl hs ha hb data x z a
  have hc : eComp V A Y Z ≫ az = (ay ⊗ₘ yz) ≫ eComp V A' Y' Z' :=
    extendRight_composition_full I hI h t hl hs ha hb data a y z
  change (gen ▷ (Y ⟶[V] Z)) ≫ (eComp V X Y Z ≫ xz) =
    (gen ▷ (Y ⟶[V] Z)) ≫ (xy ⊗ₘ yz) ≫ eComp V X' Y' Z'
  rw [compose_precomposition_assoc, hxz, whiskerLeft_comp_tensorHom_assoc, hc,
    whiskerRight_comp_tensorHom_assoc, hxy, tensor_comp_assoc]

private def extendTriangleFunctor
    {E F : Th} (t : (restriction I hI h).obj E ⟶ (restriction I hI h).obj F)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (data : ArityHypotheses Φ I) : EnrichedFunctor V (CovariantLabels E) (CovariantLabels F) where
  obj := id
  map := extendHom I hI h t hl hs ha hb data
  map_id x := by
    change eId V (jE[E].obj x) ≫ extendHom I hI h t hl hs ha hb data x x =
      eId V (jE[F].obj x)
    rw [← jE[E].map_id x, Category.assoc, extendHom_pure, jE[F].map_id]
  map_comp := extendHom_composition I hI h t hl hs ha hb data

/-- Each small triangle extends to a triangle under all the arities. -/
theorem restriction_full (hl : LocallySmall Φ) (hs : Saturated Φ)
    (ha : AxiomA Φ) (hb : B1 Φ K) (data : ArityHypotheses Φ I) :
    (restriction I data.presentable data.preservesColimits).Full := by
  constructor
  intro E F t
  let G := extendTriangleFunctor I data.presentable data.preservesColimits t hl hs ha hb data
  have hp (a b : Ar) :
      HEq ((labelledArity E).map a b ≫ G.map a b) ((labelledArity F).map a b) :=
    heq_of_eq (extendHom_pure I data.presentable data.preservesColimits t hl hs ha hb data a b)
  let f := theoryTriangle G (fun _ ↦ rfl) hp
  refine ⟨f, ?_⟩
  apply ObjectProperty.hom_ext
  apply Extension.Triangle.ext
  refine @functor_ext_of_heq V _ _ (Label A₀)ᵒᵖ (Label A₀)ᵒᵖ
    (restrictedEnrichment I data.presentable E) (restrictedEnrichment I data.presentable F)
    _ _ ?_ ?_
  · funext x
    exact ((restriction I data.presentable data.preservesColimits).map f).hom.onLabels x |>.trans
      (t.hom.onLabels x).symm
  · intro x y
    obtain ⟨a, rfl⟩ := (opLabelEquiv A₀).surjective x
    obtain ⟨b, rfl⟩ := (opLabelEquiv A₀).surjective y
    let sa := smallArity I data.presentable a.unop
    let sb := smallArity I data.presentable b.unop
    have hsml : G.map sb sa = smallMap I data.presentable data.preservesColimits t b.unop a.unop :=
      (extendHom_small_source I data.presentable data.preservesColimits t hl hs ha hb data b.unop sa).trans
        (extendRight_small I data.presentable data.preservesColimits t hl hs ha hb data b.unop a.unop)
    refine (restrictedArrow_map I data.presentable f (opLabelEquiv A₀ a) (opLabelEquiv A₀ b)).trans ?_
    refine (onTheory_map G sb sa).trans ?_
    exact (heq_of_eq hsml).trans (normalizedArrow_hom t b.unop a.unop)

end ExtendTriangles

end Normalized


end Restriction

/-- Conditional on the comparison on the chosen small arities, restriction
along their inclusion is an equivalence on the full categories of theories. -/
theorem fullTheoryRestriction_conditional :
    SmallWeightedTheoryEquivalenceSpec.SmallComparison.{w,v,i,u} →
      FullTheoryRestriction.{w,v,i,u} := by
  intro comparison V _ _ _ A₀ _ K _ Φ I hl hs ha hb data
  let R := restriction I data.presentable data.preservesColimits
  letI : R.IsEquivalence :=
    ⟨restriction_faithful I hl hs ha hb data,
      restriction_full I hl hs ha hb data,
      restriction_essSurj I comparison hl hs ha hb data⟩
  exact ⟨R.asEquivalence, restriction_spec I data.presentable data.preservesColimits⟩

end TopicsUA.FullWeightedTheoryRestriction

universe v8_closure_69c5a772f950a91d_u0 v8_closure_69c5a772f950a91d_u1 v8_closure_69c5a772f950a91d_u2 v8_closure_69c5a772f950a91d_u3
theorem _root_.«TopicsUA».«FullWeightedTheoryRestriction».«fullTheoryRestriction» : _root_.«TopicsUA».«FullWeightedTheoryRestrictionSpec».«FullTheoryRestriction».{v8_closure_69c5a772f950a91d_u0, v8_closure_69c5a772f950a91d_u1, v8_closure_69c5a772f950a91d_u2, v8_closure_69c5a772f950a91d_u3} :=
  @_root_.«TopicsUA».«FullWeightedTheoryRestriction».«fullTheoryRestriction_conditional».{v8_closure_69c5a772f950a91d_u0, v8_closure_69c5a772f950a91d_u1, v8_closure_69c5a772f950a91d_u2, v8_closure_69c5a772f950a91d_u3} (@_root_.«TopicsUA».«SmallWeightedTheoryEquivalence».«smallComparison».{v8_closure_69c5a772f950a91d_u0, v8_closure_69c5a772f950a91d_u1, v8_closure_69c5a772f950a91d_u2, v8_closure_69c5a772f950a91d_u3})

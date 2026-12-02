import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedLawvereComparison
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedPresentableArityTheorem
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadToTheory
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.AbsoluteWeightedArityPresentations
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.FullWeightedModelRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.FullWeightedTheoryRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.SmallWeightedTheoryEquivalence
/-! Assemble the small and full weighted comparisons. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace TopicsUA.EnrichedLawvereComparison

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalClosed
open EnrichedTheorySpec WeightedArityNerveSpec AbsoluteWeightedArityPresentationsSpec
open FullWeightedModelRestrictionSpec SmallWeightedTheoryEquivalenceSpec
open FullWeightedTheoryRestrictionSpec
open WeightedMonadRecoverySpec (FreeTheory)
open EnrichedMonadSpec (MonadData HomData)
open EnrichedLawvereComparisonSpec
open WeightClassSpec (Class Operations LocallySmall Saturated AxiomA B1 Presentable)
open WeightedLimitsSpec (opposite)

universe w v i u a

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {K : Type u} [EnrichedCategory V K] {A : Type i} [EnrichedCategory V A]
  {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A K}

local notation "Ar" => AllArities (K := K) Φ
local notation "Monads" => ObjectProperty.FullSubcategory (accessibleMonad (K := K) Φ)
local notation "inc" => fullInclusion (K := K) (Presentable Φ)

private theorem labelEq (E : Lawvere (A := A) Φ) (a : Aᵒᵖ) :
    E.lawvereArity.obj a = op (Label.mk a.unop) := E.obj.onLabels a

private theorem restricted_continuous (hI : ArityHypotheses Φ I)
    (R : Lawvere (A := Ar) Φ ⥤ Lawvere (A := A) Φ) (hR : IsRestriction I hI.presentable R)
    (E : Lawvere (A := Ar) Φ) :
    let Q := restrictedExtension I hI.presentable E
    @WeightClassSpec.Continuous V _ _ _ Aᵒᵖ _ _ Q.enrichment Φ Q.arities :=
  hR.1 E ▸ (R.obj E).property

private def smallTheoryOfRestriction (hI : ArityHypotheses Φ I)
    (R : Lawvere (A := Ar) Φ ⥤ Lawvere (A := A) Φ) (hR : IsRestriction I hI.presentable R)
    (E : Lawvere (A := Ar) Φ) : SmallTheory (smallInclusion hI) E where
  theory := ⟨restrictedExtension I hI.presentable E, restricted_continuous hI R hR E⟩
  incl := by
    change @EnrichedFunctor V _ _ (Label A)ᵒᵖ (restrictedEnrichment I hI.presentable E) E.L _
    exact @EnrichedFunctor.mk V _ _ (Label A)ᵒᵖ (restrictedEnrichment I hI.presentable E)
      E.L _ (imageLabel I hI.presentable E) (fun _ _ ↦ 𝟙 _)
      (fun _ ↦ Category.comp_id _) (fun _ _ _ ↦ by
        simp only [Category.comp_id, MonoidalCategory.tensorHom_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp]
        rfl)
  full := fun _ _ ↦ by
    change IsIso (𝟙 _)
    infer_instance
  square := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    change ((opposite (smallInclusion hI)).map x y ≫ E.lawvereArity.map _ _) ≫ eqToHom _ =
      ((opposite (smallInclusion hI)).map x y ≫ E.lawvereArity.map _ _) ≫ 𝟙 _
    exact congrArg (_ ≫ ·) (eqToHom_refl _ _)

private theorem smallTheory_eq (hI : ArityHypotheses Φ I)
    (R : Lawvere (A := Ar) Φ ⥤ Lawvere (A := A) Φ) (hR : IsRestriction I hI.presentable R)
    (E : Lawvere (A := Ar) Φ) : (smallTheoryOfRestriction hI R hR E).theory = R.obj E :=
  ObjectProperty.FullSubcategory.ext (hR.1 E).symm

omit [MonoidalCategory V] [EnrichedBase V] in
private theorem comp_eqToHom_of_heq {X Y Z : V} {f : X ⟶ Y} {g : X ⟶ Z}
    (h : Y = Z) (hf : HEq f g) : f ≫ eqToHom h = g := by
  subst Z
  rw [eqToHom_refl, Category.comp_id]
  exact eq_of_heq hf

private theorem triangle_ext {E F : Lawvere (A := A) Φ} {f g : E ⟶ F}
    (hm : ∀ x y, HEq ((triangleFunctor f).map x y) ((triangleFunctor g).map x y)) : f = g := by
  apply ObjectProperty.hom_ext
  apply Extension.Triangle.ext
  refine @EnrichedFunctor.ext V _ _ (Label A)ᵒᵖ (Label A)ᵒᵖ
    E.obj.enrichment F.obj.enrichment _ _
    (fun x ↦ (f.hom.onLabels x).trans (g.hom.onLabels x).symm) ?_
  intro x y
  exact comp_eqToHom_of_heq _ (hm x y)

private theorem dependent_congr {X : Sort*} {Y : X → Sort*}
    (f : (x : X) → Y x) {x y : X} (h : x = y) : HEq (f x) (f y) := by
  cases h
  rfl

private theorem transported_triangle_map {D : Type a} [EnrichedCategory V D]
    {E F E' F' : Lawvere (A := D) Φ}
    (e : E' = E) (d : F = F') (f : E ⟶ F) (x y : (Label D)ᵒᵖ) :
    HEq ((triangleFunctor (eqToHom e ≫ f ≫ eqToHom d)).map x y)
      ((triangleFunctor f).map x y) := by
  subst E'
  subst F'
  apply dependent_congr (fun f ↦ (triangleFunctor f).map x y)
  rw [eqToHom_refl, eqToHom_refl]
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem restricted_triangle_eq (hI : ArityHypotheses Φ I)
    (R : Lawvere (A := Ar) Φ ⥤ Lawvere (A := A) Φ) (hR : IsRestriction I hI.presentable R)
    {E F : Lawvere (A := Ar) Φ} (f : E ⟶ F)
    (g : (smallTheoryOfRestriction hI R hR E).theory ⟶
      (smallTheoryOfRestriction hI R hR F).theory)
    (hg : (smallTheoryOfRestriction hI R hR E).incl.comp V (triangleFunctor f) =
      (triangleFunctor g).comp V (smallTheoryOfRestriction hI R hR F).incl) :
    g = eqToHom (smallTheory_eq hI R hR E) ≫ R.map f ≫
      eqToHom (smallTheory_eq hI R hR F).symm := by
  apply triangle_ext
  intro x y
  refine HEq.trans ?_ ((transported_triangle_map _ _ (R.map f) x y).trans (hR.2 E F f x y)).symm
  have he := dependent_congr (fun J ↦ J.map x y) hg
  change HEq ((𝟙 _) ≫ (triangleFunctor f).map (imageLabel I hI.presentable E x)
    (imageLabel I hI.presentable E y)) ((triangleFunctor g).map x y ≫
      𝟙 (imageLabel I hI.presentable F ((triangleFunctor g).obj x) ⟶[V]
        imageLabel I hI.presentable F ((triangleFunctor g).obj y))) at he
  have hr := (heq_of_eq (Category.comp_id ((triangleFunctor g).map x y))).symm
  exact hr.trans (he.symm.trans (heq_of_eq (Category.id_comp _)))

private theorem modelRestrictions (fullModels : FullModelRestriction.{w,v,i,u})
    (hsm : LocallySmall Φ) (hsat : Saturated Φ) (hax : AxiomA Φ) (hB : B1 Φ K)
    (hI : ArityHypotheses Φ I)
    (R : Lawvere (A := Ar) Φ ⥤ Lawvere (A := A) Φ) (hR : IsRestriction I hI.presentable R) :
    Nonempty (ModelRestrictions hI R) := by
  classical
  obtain ⟨RA, _, existsModel, triangles⟩ := fullModels Φ I hsm hsat hax hB hI
  let S := smallTheoryOfRestriction hI R hR
  choose test RB model using fun E ↦ existsModel E (S E)
  refine ⟨⟨RA, S, smallTheory_eq hI R hR, test, RB, fun E ↦ (model E).some, ?_⟩⟩
  intro E F f
  obtain ⟨g, H, H₀, hg, hH, hH₀, iso⟩ := triangles (S E) (S F) (test E) (test F) f
  exact ⟨g, H, H₀, restricted_triangle_eq hI R hR f g hg, hg, hH, hH₀, iso⟩

private theorem smallResult (smallProof : SmallComparison.{w,v,i,u})
    (opsA : Operations V Aᵒᵖ) (hsm : LocallySmall Φ) (hsat : Saturated Φ) (hax : AxiomA Φ)
    (hK : SmallWeightedCocomplete (V := V) K) (hI : ArityHypotheses Φ I) :
    ∃ (cat : Category.{max w u} (MonadData V K)),
      letI := cat
      ∃ arrows : MonadArrows (V := V) (K := K), Nonempty (SmallResult (Φ := Φ) I opsA arrows) := by
  obtain ⟨cat, hom, N, hN, opsB, T, B, e, hid, hcomp, ho, hi, hm, him, hr, hs⟩ :=
    smallProof Φ I opsA hsm hsat hax hK hI
  letI := cat
  exact ⟨cat, ⟨hom, hid, hcomp⟩, ⟨N, hN, opsB, T, B, e, ho, hi, hm, him, hr, hs⟩⟩

section Nerves

open EnrichedNaturalHomSpec (Presheaf proj)
open WeightedLimitsSpec (homFrom)
open WeightedTheoryToMonadSpec (IsOrdinaryNerve)

private theorem eq_conj_of_heq {C : Type*} [Category C] {X Y X' Y' : C}
    (hx : X = X') (hy : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'} (h : HEq f g) :
    f = eqToHom hx ≫ g ≫ eqToHom hy.symm := by
  subst X'
  subst Y'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact eq_of_heq h

private theorem strict_heq_of_app {D : Type a} [EnrichedCategory V D]
    {F G F' G' : StrictEnrichedFunctor V D V} (hF : F = F') (hG : G = G')
    {f : F ⟶ G} {g : F' ⟶ G'} (h : ∀ d, HEq (f.app d) (g.app d)) : HEq f g := by
  subst F'
  subst G'
  exact heq_of_eq (StrictNatTrans.ext (funext fun d ↦ eq_of_heq (h d)))

private theorem isNerve_ext {D : Type a} [EnrichedCategory V D]
    (J : EnrichedFunctor V D K)
    {N N' : ForgetEnrichment V K ⥤ StrictEnrichedFunctor V Dᵒᵖ V}
    (hN : IsNerve J N) (hN' : IsNerve J N') : N = N' := by
  have ho x : N.obj x = N'.obj x := (hN.1 x).trans (hN'.1 x).symm
  refine CategoryTheory.Functor.ext ho (fun x y f ↦ eq_conj_of_heq (ho x) (ho y) ?_)
  exact strict_heq_of_app (ho x) (ho y) (fun d ↦ (hN.2 f d).trans (hN'.2 f d).symm)

private theorem semantic_isNerve {opsA : Operations V Aᵒᵖ}
    {N : letI := EnrichedPointwiseSpec.enrichment opsA; EnrichedFunctor V K (Presheaf V A)}
    (hN : HasNerveAction opsA I N) {N₀ : ForgetEnrichment V K ⥤ Presheaf V A}
    (hN₀ : IsOrdinaryNerve N N₀) : IsNerve I N₀ := by
  letI := EnrichedPointwiseSpec.enrichment opsA
  refine ⟨fun x ↦ ?_, ?_⟩
  · exact (congrArg StrictEnrichedFunctor.toEnrichedFunctor
      (hN₀.1 (ForgetEnrichment.to V x))).trans (hN.1 (ForgetEnrichment.to V x))
  · intro x y f d
    refine (@hN₀.2 (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) f d).trans ?_
    have h := hN.2 (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) d
    let pre := ForgetEnrichment.homTo V f
    -- Postcomposing a unit-shaped map respects transport of the codomain.
    have aux {D E : V} {p : (ForgetEnrichment.to V x ⟶[V] ForgetEnrichment.to V y) ⟶ D}
        {q : (ForgetEnrichment.to V x ⟶[V] ForgetEnrichment.to V y) ⟶ E}
        (he : HEq p q) (e : D = E) : HEq (pre ≫ p) (pre ≫ q) := by
      subst E
      rw [eq_of_heq he]
    have hc := congrArg₂ (fun a b : V ↦ (ihom a).obj b)
      (congrArg (fun F : EnrichedFunctor V Aᵒᵖ V ↦ F.obj d) (hN.1 (ForgetEnrichment.to V x)))
      (congrArg (fun F : EnrichedFunctor V Aᵒᵖ V ↦ F.obj d) (hN.1 (ForgetEnrichment.to V y)))
    simpa only [pre] using aux h hc

open EnrichedMonadSpec (AlgebraData AlgebraOperations)
open WeightedTheoryToMonadSpec (SemanticComparison Realization)

omit [MonoidalCategory V] [EnrichedBase V] in
private theorem comp_eqToHom_heq_aux {D E F : V} (h : E = F) (f : D ⟶ E) :
    HEq f (f ≫ eqToHom h) := by
  subst F
  exact heq_of_eq ((congrArg (f ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)).symm

omit [EnrichedBase V] in
private theorem heq_of_homEquiv {C : Type*} [Category C] [EnrichedOrdinaryCategory V C]
    {X Y X' Y' : C} (hx : X = X') (hy : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : HEq (eHomEquiv V f) (eHomEquiv V g)) : HEq f g := by
  subst X'
  subst Y'
  exact heq_of_eq ((eHomEquiv V).injective (eq_of_heq h))

private theorem smallOrdinarySemantics {opsA : Operations V Aᵒᵖ}
    {N : letI := EnrichedPointwiseSpec.enrichment opsA; EnrichedFunctor V K (Presheaf V A)}
    (hN : HasNerveAction opsA I N) {E : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
    (T : Realization E opsA opsB N) (hs : SemanticComparison T)
    {N' : ForgetEnrichment V K ⥤ Presheaf V A} (hN' : IsNerve I N') :
    letI := EnrichedPointwiseSpec.enrichment opsA
    ∃ ops : AlgebraOperations T.lift.monad,
      letI := ops.enrichment
      ∃ e : ForgetEnrichment V (AlgebraData T.lift.monad) ≌ Concrete E N',
        e.functor ⋙ carrier = (EnrichedFreeArityAlgebrasSpec.forget T.lift.monad ops).forget ∧
        (modelProjection (F := E) (N := N')).IsEquivalence := by
  letI := EnrichedPointwiseSpec.enrichment opsA
  letI : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V
  obtain ⟨N₀, hN₀, eA, eM, hA, hM, huA, huM, f, n, ec, hf, hn, hc, hcomp,
    ops, e, d, hcar, hmodel, hmap, hAction, hProj⟩ := hs
  have h := isNerve_ext I (semantic_isNerve hN hN₀) hN'
  subst N'
  letI := eA
  letI := eM
  letI := ec
  letI := ops.enrichment
  let ee : ForgetEnrichment V (AlgebraData T.lift.monad) ≌ Concrete E N₀ :=
    e.forget.trans (ForgetEnrichment.equiv V)
  let dd : Concrete E N₀ ≌ Model E :=
    (ForgetEnrichment.equiv V).symm.trans (d.forget.trans (ForgetEnrichment.equiv V))
  refine ⟨ops, ee, ?_, ?_⟩
  · have ho (X : ForgetEnrichment V (AlgebraData T.lift.monad)) :
        (ee.functor ⋙ carrier).obj X = ((EnrichedFreeArityAlgebrasSpec.forget T.lift.monad ops).forget).obj X :=
      congrArg (ForgetEnrichment.of V) (hcar (ForgetEnrichment.to V X))
    refine CategoryTheory.Functor.ext ho (fun X Y u ↦ eq_conj_of_heq (ho X) (ho Y) ?_)
    apply heq_of_homEquiv (V := V) (ho X) (ho Y)
    let X' := ForgetEnrichment.to V X
    let Y' := ForgetEnrichment.to V Y
    have hm := (hcomp _ _ (ee.functor.map u)).2
    have hu : eHomEquiv V (ee.functor.map u) =
        ForgetEnrichment.homTo V u ≫ e.functor.map X' Y' :=
      (eHomEquiv V).apply_symm_apply _
    rw [hu] at hm
    have hp := congrArg (ForgetEnrichment.homTo V u ≫ ·) (hmap X' Y')
    simp only [Category.assoc] at hm hp
    change HEq (eHomEquiv V (ee.functor.map u).hom.right)
      (ForgetEnrichment.homTo V u ≫ EnrichedMonadSpec.proj X' Y')
    rw [← hm]
    let q := ForgetEnrichment.homTo V u ≫ e.functor.map X' Y' ≫ eqToHom (hc _ _) ≫
      concreteCarrierProjection f n (e.functor.obj X').obj (e.functor.obj Y').obj
    refine (comp_eqToHom_heq_aux
      (congrArg₂ (fun x y : K ↦ x ⟶[V] y) (hcar X') (hcar Y')) q).trans ?_
    exact heq_of_eq (by simpa only [q, Category.assoc] using hp)
  · have obj_eq (X : Concrete E N₀) : dd.functor.obj X = X.obj.left := hmodel X
    have hd : dd.functor = modelProjection (F := E) (N := N₀) := by
      refine CategoryTheory.Functor.ext obj_eq (fun X Y g ↦ eq_conj_of_heq (obj_eq X) (obj_eq Y) ?_)
      apply heq_of_homEquiv (V := V) (obj_eq X) (obj_eq Y)
      have hp := congrArg (eHomEquiv V g ≫ ·) (hProj X Y)
      have hu := (hcomp X Y g).1
      have hl : eHomEquiv V (dd.functor.map g) = eHomEquiv V g ≫ d.functor.map X Y :=
        (eHomEquiv V).apply_symm_apply _
      -- The projection is the ordinary model map on unit-shaped arrows.
      change HEq (eHomEquiv V (dd.functor.map g)) (eHomEquiv V g.hom.left)
      rw [hl]
      refine (comp_eqToHom_heq_aux
        (congrArg₂ (fun M Q : Model E ↦ M ⟶[V] Q) (hmodel X) (hmodel Y)) _).trans ?_
      exact heq_of_eq (by
        simpa only [Category.assoc] using
          ((Category.assoc _ _ _).trans (hp.trans ((Category.assoc _ _ _).symm.trans
            ((Category.assoc _ _ _).trans hu)))))
    exact hd ▸ dd.isEquivalence_functor

private theorem ordinaryFullFromSmall {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    (S : SmallTheory (smallInclusion hI) E) (h : modelTest S)
    (RA : PresheafRestriction (opposite (smallInclusion hI))) (RB : PresheafRestriction S.incl)
    (M : ModelRestriction (E := E) inc I S h RA RB)
    {opsA : Operations V Aᵒᵖ}
    {N : letI := EnrichedPointwiseSpec.enrichment opsA; EnrichedFunctor V K (Presheaf V A)}
    (hN : HasNerveAction opsA I N) {opsB : Operations V S.theory.Lᵒᵖᵒᵖ}
    (T : Realization S.theory opsA opsB N) (hs : SemanticComparison T) :
    OrdinarySemantics (E := E) M.nerveFunctor (letI := EnrichedPointwiseSpec.enrichment opsA; T.lift.monad) := by
  letI := EnrichedPointwiseSpec.enrichment opsA
  obtain ⟨ops, e, hc, hd⟩ := smallOrdinarySemantics hN T hs M.isSmallNerve
  letI := ops.enrichment
  letI := M.fullConcrete
  letI := M.smallConcrete
  letI := M.fullModel
  letI := M.smallModel
  letI : M.concrete.IsEquivalence := M.concreteEnriched.ordinary
  let r := M.concrete.asEquivalence
  have iso : r.inverse ⋙ carrier (F := E) (N := M.nerveFunctor) ≅
      carrier (F := S.theory) (N := M.smallNerveFunctor) :=
    CategoryTheory.Iso.inverseCompIso (G := r) (eqToIso M.overCarrier.symm)
  refine ⟨ops, e.trans r.symm, ⟨?_⟩, ?_⟩
  · exact CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ iso ≪≫ eqToIso hc
  · letI : (restrictModels S h).IsEquivalence := M.models.ordinary
    letI : (modelProjection (F := S.theory) (N := M.smallNerveFunctor)).IsEquivalence := hd
    have he : (modelProjection (F := E) (N := M.nerveFunctor) ⋙ restrictModels S h).IsEquivalence :=
      M.overModel ▸ (inferInstance : (M.concrete ⋙ modelProjection
        (F := S.theory) (N := M.smallNerveFunctor)).IsEquivalence)
    exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (restrictModels S h)

end Nerves

section PresheafEnrichment

open EnrichedNaturalHomSpec (Presheaf proj)
open EnrichedPointwiseSpec (enrichment)
open CategoryTheory.Category MonoidalCategory

variable {D : Type i} [EnrichedCategory V D] {C : Type a} [EnrichedCategory V C]
    {J : EnrichedFunctor V D C}

/-- The represented full families restrict to the pointwise enrichment on the
small domain, preserving the given component of every hom map. -/
private def enrichedRestriction (R : PresheafRestriction J) (ops : Operations V D) :
    letI := R.fullEnrichment; letI := enrichment ops
    EnrichedFunctor V (StrictEnrichedFunctor V C V) (StrictEnrichedFunctor V D V) := by
  letI := R.fullEnrichment
  letI := enrichment ops
  let r := precompose (U := V) J
  let p (X Y : StrictEnrichedFunctor V C V) (d : D) :=
    proj (r.obj X).toEnrichedFunctor (r.obj Y).toEnrichedFunctor d
  let c (X Y : StrictEnrichedFunctor V C V) (d : D) := R.families.component X Y (J.obj d)
  let f (X Y : StrictEnrichedFunctor V C V) := (R.families.comparison X Y).hom
  have h (X Y : StrictEnrichedFunctor V C V) (d : D) : f X Y ≫ p X Y d = c X Y d :=
    (R.families.restrict_component X Y d).symm
  refine ⟨r.obj, f, ?_, ?_⟩
  · intro X
    apply NaturalHom.hom_ext
    intro d
    change (eId V X ≫ f X X) ≫ p X X d = ops.identity (r.obj X) ≫ p X X d
    exact (Category.assoc _ _ _).trans
      ((congrArg (eId V X ≫ ·) (h X X d)).trans
        ((R.families.identity_component X (J.obj d)).trans (ops.identity_proj (r.obj X) d).symm))
  · intro X Y Z
    apply NaturalHom.hom_ext
    intro d
    let comp := eComp V (X.toEnrichedFunctor.obj (J.obj d))
      (Y.toEnrichedFunctor.obj (J.obj d)) (Z.toEnrichedFunctor.obj (J.obj d))
    change (eComp V X Y Z ≫ f X Z) ≫ p X Z d =
      ((f X Y ⊗ₘ f Y Z) ≫ ops.compose _ _ _) ≫ p X Z d
    calc
      _ = eComp V X Y Z ≫ c X Z d :=
        (Category.assoc _ _ _).trans (congrArg (eComp V X Y Z ≫ ·) (h X Z d))
      _ = (c X Y d ⊗ₘ c Y Z d) ≫ comp := R.families.composition_component X Y Z (J.obj d)
      _ = (f X Y ⊗ₘ f Y Z) ≫ (p X Y d ⊗ₘ p Y Z d) ≫ comp :=
        (congrArg (· ≫ comp) (congrArg₂ (fun f g ↦ f ⊗ₘ g)
          (h X Y d).symm (h Y Z d).symm)).trans (tensorHom_comp_tensorHom_assoc _ _ _ _ _).symm
      _ = _ := (congrArg ((f X Y ⊗ₘ f Y Z) ≫ ·) (ops.compose_proj _ _ _ d).symm).trans
        (Category.assoc _ _ _).symm

private theorem enrichedRestriction_proj (R : PresheafRestriction J) (ops : Operations V D)
    (X Y : StrictEnrichedFunctor V C V) (d : D) :
    letI := R.fullEnrichment; letI := enrichment ops
    (enrichedRestriction R ops).map X Y ≫
      proj (J.comp V X.toEnrichedFunctor) (J.comp V Y.toEnrichedFunctor) d =
      R.families.component X Y (J.obj d) :=
  (R.families.restrict_component X Y d).symm

private theorem map_heq_of_proj {F G F' G' : StrictEnrichedFunctor V D V}
    {Z : V} (hF : F = F') (hG : G = G')
    {p : Z ⟶ EnrichedNaturalHomSpec.homObj F.toEnrichedFunctor G.toEnrichedFunctor}
    {q : Z ⟶ EnrichedNaturalHomSpec.homObj F'.toEnrichedFunctor G'.toEnrichedFunctor}
    (h : ∀ d, HEq (p ≫ proj F.toEnrichedFunctor G.toEnrichedFunctor d)
      (q ≫ proj F'.toEnrichedFunctor G'.toEnrichedFunctor d)) :
    HEq p q := by
  subst F'
  subst G'
  exact heq_of_eq (NaturalHom.hom_ext (fun d ↦ eq_of_heq (h d)))

end PresheafEnrichment

section ModelEnrichment

open EnrichedNaturalHomSpec (proj)
open CategoryTheory.Category MonoidalCategory
open private equivalenceOfFullyFaithful from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

private def enrichedAction {C D : Type*} [Category C] [Category D]
    [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D] {F : C ⥤ D}
    (H : HomAction (V := V) F) :
    EnrichedFunctor V C D :=
  ⟨F.obj, H.map, H.map_id, H.map_comp⟩

private def comparisonOfAction {C D : Type*} [Category C] [Category D]
    [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D]
    (F : C ⥤ D) [F.IsEquivalence] (H : HomAction (V := V) F)
    (hH : ∀ X Y, IsIso (H.map X Y)) :
    EnrichedEquivalence V C D :=
  equivalenceOfFullyFaithful (enrichedAction H) hH F.asEquivalence.inverse.obj
    (fun x ↦ (ForgetEnrichment.equivInverse V D).mapIso (F.asEquivalence.counitIso.app x))

private theorem fullModelProjection {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB)
    (ho : (modelProjection (F := E) (N := M.nerveFunctor)).IsEquivalence) :
    letI := M.fullConcrete
    letI := M.fullModel
    ∃ d : EnrichedEquivalence V (Concrete E M.nerveFunctor) (Model E),
      d.functor = enrichedAction M.modelAction := by
  letI := M.fullConcrete
  letI := M.fullModel
  letI := ho
  exact ⟨comparisonOfAction _ M.modelAction M.modelAction_fullyFaithful, rfl⟩

private def restrictionToSmallModels {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB) :
    letI := M.fullModel
    EnrichedFunctor V (Model E) (Model S.theory) := by
  letI := M.fullModel
  letI := RB.fullEnrichment
  let Q := (enrichedAction M.fullForget).comp V (enrichedRestriction RB NaturalHom.pointwiseOperations)
  exact
    { obj := (restrictModels S h).obj
      map := Q.map
      map_id := Q.map_id
      map_comp := Q.map_comp }

private theorem restrictionToSmallModels_proj {E : Lawvere (A := Ar) Φ}
    {hI : ArityHypotheses Φ I} {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction inc I S h RA RB) (X Y : Model E) (d : S.theory.L) :
    letI : EnrichedOrdinaryCategory V (Model E) := M.fullModel
    letI : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V E.L V) := RB.fullEnrichment
    (restrictionToSmallModels M).map X Y ≫ proj
      (modelFunctor ((restrictModels S h).obj X)) (modelFunctor ((restrictModels S h).obj Y)) d =
      (@HomAction.map V _ _ (Model E) (StrictEnrichedFunctor V E.L V) _ _ M.fullModel
        RB.fullEnrichment (ObjectProperty.ι _) M.fullForget X Y) ≫
          RB.families.component X.obj Y.obj (S.incl.obj d) := by
  letI := M.fullModel
  letI := RB.fullEnrichment
  exact (Category.assoc _ _ _).trans
    (congrArg (M.fullForget.map X Y ≫ ·) (RB.families.restrict_component X.obj Y.obj d).symm)

private theorem restrictionToSmallModels_isIso {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB) :
    letI := M.fullModel
    ∀ X Y, IsIso ((restrictionToSmallModels M).map X Y) := by
  letI := M.fullModel
  letI := RB.fullEnrichment
  intro X Y
  letI := M.fullForget_fullyFaithful X Y
  change IsIso (M.fullForget.map X Y ≫ (RB.families.comparison X.obj Y.obj).hom)
  infer_instance

private def fullModelEquivalence {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB) :
    letI := M.fullModel
    EnrichedEquivalence V (Model E) (Model S.theory) := by
  letI := M.fullModel
  letI := M.smallModel
  haveI : (restrictModels S h).IsEquivalence := M.models.ordinary
  let R := (restrictModels S h).asEquivalence
  -- Use the canonical small natural homs in the codomain.
  letI eSmall : EnrichedOrdinaryCategory V (Model S.theory) :=
    TopicsUA.modelEnrichedOrdinaryCategory S.theory
  exact equivalenceOfFullyFaithful (restrictionToSmallModels M)
    (restrictionToSmallModels_isIso M) R.inverse.obj
    (fun x ↦ (ForgetEnrichment.equivInverse V (Model S.theory)).mapIso (R.counitIso.app x))

end ModelEnrichment

section AlgebraLifting

open EnrichedMonadSpec (AlgebraData AlgebraOperations)
open EnrichedMonadRestrictionSpec (Lift)
open EnrichedFreeArityAlgebrasSpec (forget)
open CategoryTheory.Category
open private liftFunctor liftFunctorIso homIso homIso_hom compareMap_proj conjugateAlgebra algebraIso imageEnrichment
  map_pre map_post preimage map_preimage equivalenceOfFullyFaithful
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

local notation "⟪" X "⟫" => ForgetEnrichment.of V X

variable {D C : Type*} [EnrichedCategory V D] [EnrichedCategory V C]

omit [EnrichedBase V] in
private theorem homCongr_map (F : EnrichedFunctor V C D) {X X' Y Y' : C}
    (s : ⟪X⟫ ≅ ⟪X'⟫) (t : ⟪Y⟫ ≅ ⟪Y'⟫) :
    (Iso.eHomCongr V s t).inv ≫ F.map X Y =
      F.map X' Y' ≫ (Iso.eHomCongr V (F.forget.mapIso s) (F.forget.mapIso t)).inv := by
  simp only [Iso.eHomCongr_inv, Category.assoc, Functor.mapIso_hom, Functor.mapIso_inv]
  rw [map_post, ← Category.assoc, map_pre, Category.assoc]
  rfl

private theorem algebraIso_carrier {P : MonadData V D} (ops : AlgebraOperations P)
    {X Y : AlgebraData P} (a : ⟪X.carrier⟫ ≅ ⟪Y.carrier⟫)
    (h : X.action ≫ a.hom = P.functor.forget.map a.hom ≫ Y.action) :
    letI := ops.enrichment
    (forget P ops).forget.mapIso (algebraIso ops a h) = a := by
  letI := ops.enrichment
  apply Iso.ext
  change ForgetEnrichment.homOf V (EnrichedAlgebra.lift (ForgetEnrichment.homTo V a.hom) _ ≫
    EnrichedMonadSpec.proj X Y) = a.hom
  rw [EnrichedAlgebra.lift_π, ForgetEnrichment.homOf_homTo]

private def algebraComparison {N : EnrichedFunctor V K D} {P : MonadData V D} (L : Lift N P)
    (hN : EnrichedFullyFaithful N) (ops : AlgebraOperations L.monad)
    (ops' : AlgebraOperations P) :
    letI := ops.enrichment
    letI := ops'.enrichment
    EnrichedFunctor V (AlgebraData L.monad) (AlgebraData P) := by
  letI := ops.enrichment
  letI := ops'.enrichment
  letI := imageEnrichment (N := N) ops'
  exact (EnrichedMonadRestriction.compare L hN ops ops').comp V
    (EnrichedPresheafMonadSpec.includeFull (EnrichedMonadRestrictionSpec.InImage N ∘ AlgebraData.carrier))

private theorem algebraComparison_fullyFaithful {N : EnrichedFunctor V K D} {P : MonadData V D}
    (L : Lift N P) (hN : EnrichedFullyFaithful N) (ops : AlgebraOperations L.monad)
    (ops' : AlgebraOperations P) :
    letI := ops.enrichment
    letI := ops'.enrichment
    EnrichedFullyFaithful (algebraComparison L hN ops ops') := by
  letI := ops.enrichment
  letI := ops'.enrichment
  letI := imageEnrichment (N := N) ops'
  intro X Y
  change IsIso ((EnrichedMonadRestriction.compare L hN ops ops').map X Y ≫ 𝟙 _)
  rw [Category.comp_id]
  exact EnrichedMonadRestriction.compare_fullyFaithful L hN ops ops' X Y

/-- Lift an enriched comparison through the algebra comparison on a fully
faithful nerve. The algebras have the specified carriers and all hom maps
commute with the carrier projections. -/
private theorem liftComparison {N : EnrichedFunctor V K D} {P : MonadData V D} (L : Lift N P)
    (hN : EnrichedFullyFaithful N) (ops' : AlgebraOperations P)
    (F : letI := ops'.enrichment; EnrichedFunctor V C (AlgebraData P))
    (hF : letI := ops'.enrichment; EnrichedFullyFaithful F)
    (U : EnrichedFunctor V C K)
    (k : letI := ops'.enrichment; ∀ X, ⟪N.obj (U.obj X)⟫ ≅ ⟪(F.obj X).carrier⟫)
    (hk : letI := ops'.enrichment; ∀ X Y, F.map X Y ≫ EnrichedMonadSpec.proj (F.obj X) (F.obj Y) ≫
      (Iso.eHomCongr V (k X) (k Y)).inv =
        U.map X Y ≫ N.map (U.obj X) (U.obj Y))
    (ess : letI := ops'.enrichment
      ∀ X : AlgebraData L.monad, ∃ Y : C,
        Nonempty (⟪F.obj Y⟫ ≅ ⟪EnrichedMonadRestriction.compareObj L X⟫)) :
    ∃ ops : AlgebraOperations L.monad, letI := ops.enrichment
      ∃ e : EnrichedEquivalence V C (AlgebraData L.monad),
        e.functor.comp V (forget L.monad ops) = U ∧
        letI := ops'.enrichment
        ∃ G : EnrichedFunctor V (AlgebraData L.monad) (AlgebraData P),
          IsAlgebraLift L ops ops' G ∧ Nonempty (StrictNatIso (e.functor.comp V G) F) := by
  classical
  letI := ops'.enrichment
  let ops := EnrichedAlgebra.operations L.monad
  letI := ops.enrichment
  letI := imageEnrichment (N := N) ops'
  let G := algebraComparison L hN ops ops'
  have hG := algebraComparison_fullyFaithful L hN ops ops'
  let B (X : C) := conjugateAlgebra (F.obj X) (k X)
  let f (X : C) := EnrichedMonadRestriction.liftAlgebra L hN (X := U.obj X)
    (B X).action (B X).unit (B X).assoc
  have hconj (X : C) :
      (G.obj (f X)).action ≫ (k X).hom = P.functor.forget.map (k X).hom ≫ (F.obj X).action := by
    change (EnrichedMonadRestriction.compareObj L (f X)).action ≫ _ = _
    rw [EnrichedMonadRestriction.compareObj_liftAlgebra_action]
    change (P.functor.forget.map (k X).hom ≫ (F.obj X).action ≫ (k X).inv) ≫ (k X).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let a (X : C) : ⟪G.obj (f X)⟫ ≅ ⟪F.obj X⟫ :=
    algebraIso ops' (k X) (hconj X)
  let J := liftFunctor hG F f a
  have hJ : EnrichedFullyFaithful J := by
    intro X Y
    haveI := hF X Y
    change IsIso (F.map X Y ≫ (Iso.eHomCongr V (a X) (a Y)).inv ≫ (homIso hG _ _).inv)
    infer_instance
  choose j b using ess
  have b' (X : AlgebraData L.monad) : ⟪G.obj (J.obj (j X))⟫ ≅ ⟪G.obj X⟫ :=
    a (j X) ≪≫ (b X).some
  letI : G.forget.Full := by
    constructor
    intro X Y p
    exact ⟨preimage hG p, map_preimage hG p⟩
  letI : G.forget.Faithful := by
    constructor
    intro X Y p q hp
    haveI := hG X Y
    exact congrArg (ForgetEnrichment.homOf V)
      ((cancel_mono (G.map X Y)).mp (congrArg (ForgetEnrichment.homTo V) hp))
  let e := equivalenceOfFullyFaithful J hJ j (fun X ↦ G.forget.preimageIso (b' X))
  refine ⟨ops, e, ?_, G, ⟨fun _ ↦ rfl, fun _ ↦ HEq.rfl, ?_⟩,
    ⟨liftFunctorIso hG F f a⟩⟩
  swap
  · intro X Y
    apply heq_of_eq
    change ((EnrichedMonadRestriction.compare L hN ops ops').map X Y ≫ 𝟙 _) ≫ _ = _
    exact (congrArg (· ≫ EnrichedMonadSpec.proj (G.obj X) (G.obj Y))
      (Category.comp_id _)).trans (compareMap_proj L hN X Y)
  refine EnrichedFunctor.ext V (fun X ↦ rfl) ?_
  intro X Y
  apply comp_eqToHom_of_heq _
  apply heq_of_eq
  haveI := hN (U.obj X) (U.obj Y)
  apply (cancel_mono (N.map (U.obj X) (U.obj Y))).mp
  change (J.map X Y ≫ EnrichedMonadSpec.proj (f X) (f Y)) ≫ _ = _
  have hcarrier := compareMap_proj L hN (f X) (f Y)
  have hj : J.map X Y ≫ G.map (f X) (f Y) =
      F.map X Y ≫ (Iso.eHomCongr V (a X) (a Y)).inv := by
    change (F.map X Y ≫ _ ≫ (homIso hG _ _).inv) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← homIso_hom hG, Iso.inv_hom_id, Category.comp_id]
  have hcomp : G.map (f X) (f Y) ≫ EnrichedMonadSpec.proj (G.obj (f X)) (G.obj (f Y)) =
      EnrichedMonadSpec.proj (f X) (f Y) ≫ N.map (U.obj X) (U.obj Y) := by
    change ((EnrichedMonadRestriction.compare L hN ops ops').map (f X) (f Y) ≫ 𝟙 _) ≫ _ = _
    exact (congrArg (· ≫ EnrichedMonadSpec.proj (G.obj (f X)) (G.obj (f Y)))
      (Category.comp_id _)).trans hcarrier
  calc
    _ = J.map X Y ≫ G.map (f X) (f Y) ≫ EnrichedMonadSpec.proj (G.obj (f X)) (G.obj (f Y)) :=
      (Category.assoc _ _ _).trans (congrArg (J.map X Y ≫ ·) hcomp.symm)
    _ = (F.map X Y ≫ (Iso.eHomCongr V (a X) (a Y)).inv) ≫
          EnrichedMonadSpec.proj (G.obj (f X)) (G.obj (f Y)) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hj)
    _ = U.map X Y ≫ N.map (U.obj X) (U.obj Y) := by
      refine (Category.assoc _ _ _).trans ?_
      have h := homCongr_map (forget P ops') (a X) (a Y)
      change _ ≫ EnrichedMonadSpec.proj (G.obj (f X)) (G.obj (f Y)) =
        EnrichedMonadSpec.proj (F.obj X) (F.obj Y) ≫ _ at h
      have hx : (forget P ops').forget.mapIso (a X) = k X := algebraIso_carrier ops' _ _
      have hy : (forget P ops').forget.mapIso (a Y) = k Y := algebraIso_carrier ops' _ _
      exact (congrArg (F.map X Y ≫ ·) h).trans
        ((congrArg₂ (fun x y ↦ F.map X Y ≫ EnrichedMonadSpec.proj (F.obj X) (F.obj Y) ≫
          (Iso.eHomCongr V x y).inv) hx hy).trans (hk X Y))

end AlgebraLifting

section OppositeModels

open EnrichedNaturalHomSpec (Presheaf proj)
open EnrichedPointwiseSpec (enrichment)
open WeightedTheoryToMonadSpec (arity Realization)
open EnrichedPresheafMonadSpec (Presentation)
open private onDoubleSource precompositionMap_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open CategoryTheory.Category
open scoped MonoidalClosed

variable {D : Type i} [EnrichedCategory V D]

private abbrev removeDouble : EnrichedFunctor V Dᵒᵖᵒᵖ D :=
  onDoubleSource (EnrichedFunctor.id V D)

private abbrev addDouble : EnrichedFunctor V D Dᵒᵖᵒᵖ :=
  WeightedLimitsSpec.doubleOpposite (EnrichedFunctor.id V D)

private def doubleModelFunctor (E : Lawvere (A := A) Φ) :
    EnrichedFunctor V (Model E) (Presheaf V E.Lᵒᵖ) :=
  (enrichedAction (show HomAction (V := V)
    (ObjectProperty.ι _ : Model E ⥤ StrictEnrichedFunctor V E.L V) from
      { map := fun _ _ ↦ 𝟙 _
        map_id := fun _ ↦ Category.comp_id _
        map_comp := by
          intro X Y Z
          simp only [Category.comp_id, MonoidalCategory.tensorHom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
          rfl
        map_unit := fun f ↦ Category.comp_id _ })).comp V
    (enrichedAction (precompositionAction (removeDouble (D := E.L))))

private def doubleModelFunctorAt (E : Lawvere (A := A) Φ) (ops : Operations V E.Lᵒᵖᵒᵖ) :
    letI := enrichment ops
    EnrichedFunctor V (Model E) (Presheaf V E.Lᵒᵖ) := by
  obtain rfl := ops_unique ops
  exact doubleModelFunctor E

private theorem doubleModelFunctor_map (E : Lawvere (A := A) Φ) (X Y : Model E)
    (d : E.Lᵒᵖᵒᵖ) :
    (doubleModelFunctor E).map X Y ≫ proj
      ((doubleModelFunctor E).obj X).toEnrichedFunctor
      ((doubleModelFunctor E).obj Y).toEnrichedFunctor d =
        proj (modelFunctor X) (modelFunctor Y) d.unop.unop := by
  change (𝟙 _ ≫ (precompositionAction (removeDouble (D := E.L))).map X.obj Y.obj) ≫ _ = _
  rw [Category.id_comp]
  exact precompositionMap_π _ X.obj Y.obj d

private theorem doubleModelFunctor_fullyFaithful (E : Lawvere (A := A) Φ) :
    EnrichedFullyFaithful (doubleModelFunctor E) := by
  intro X Y
  let Q := doubleModelFunctor E
  have ox (Z : Model E) :
      (precompose (addDouble (D := E.L))).obj (Q.obj Z) = Z.obj := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro d e
    change (𝟙 _ ≫ 𝟙 _ ≫ Z.obj.toEnrichedFunctor.map d e) ≫ eqToHom _ =
      Z.obj.toEnrichedFunctor.map d e
    rw [eqToHom_refl, Category.comp_id, Category.id_comp, Category.id_comp]
  let b := (precompositionAction (addDouble (D := E.L))).map (Q.obj X) (Q.obj Y)
  let b' : (Q.obj X ⟶[V] Q.obj Y) ⟶ (X ⟶[V] Y) :=
    b ≫ eqToHom (congrArg₂ (fun F G : StrictEnrichedFunctor V E.L V ↦
      F ⟶[V] G) (ox X) (ox Y))
  have h (d : E.L) : b' ≫ proj (modelFunctor X) (modelFunctor Y) d =
      proj (Q.obj X).toEnrichedFunctor (Q.obj Y).toEnrichedFunctor (op (op d)) := by
    have hp (F G F' G' : StrictEnrichedFunctor V E.L V) (hf : F = F') (hg : G = G') :
        HEq (eqToHom (congrArg₂ (fun U W : StrictEnrichedFunctor V E.L V ↦ U ⟶[V] W) hf hg) ≫
          proj F'.toEnrichedFunctor G'.toEnrichedFunctor d)
          (proj F.toEnrichedFunctor G.toEnrichedFunctor d) := by
      subst F'
      subst G'
      exact heq_of_eq (Category.id_comp _)
    have hh := eq_of_heq (hp _ _ _ _ (ox X) (ox Y))
    change (b ≫ eqToHom _) ≫ _ = _
    exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) hh).trans
      (precompositionMap_π _ _ _ d))
  refine ⟨⟨b', ?_, ?_⟩⟩
  · apply NaturalHom.hom_ext
    intro d
    exact (Category.assoc _ _ _).trans ((congrArg (Q.map X Y ≫ ·) (h d)).trans
      ((doubleModelFunctor_map E X Y (op (op d))).trans (Category.id_comp _).symm))
  · apply NaturalHom.hom_ext
    intro d
    exact (Category.assoc _ _ _).trans
      ((congrArg (b' ≫ ·) (doubleModelFunctor_map E X Y d)).trans
        ((h d.unop.unop).trans (Category.id_comp _).symm))

private theorem nerve_unique (ops : Operations V Aᵒᵖ)
    (N N' : letI := enrichment ops; EnrichedFunctor V K (Presheaf V A))
    (hN : HasNerveAction ops I N) (hN' : HasNerveAction ops I N') : N = N' := by
  letI := enrichment ops
  have ho (X : K) : N.obj X = N'.obj X := (hN.1 X).trans (hN'.1 X).symm
  refine EnrichedFunctor.ext V ho ?_
  intro X Y
  exact comp_eqToHom_of_heq _ (map_heq_of_proj (ho X) (ho Y) fun a ↦
    (hN.2 X Y a).trans (hN'.2 X Y a).symm)

private theorem unrestrictedModelObj (E : Lawvere (A := A) Φ)
    (M : StrictEnrichedFunctor V E.L V) :
    EnrichedChangeOfIndexSpec.restrict (arity E)
      ((removeDouble (D := E.L)).comp V M.toEnrichedFunctor) =
      E.lawvereArity.comp V M.toEnrichedFunctor := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  change (E.lawvereArity.map x y ≫ 𝟙 _ ≫ M.toEnrichedFunctor.map _ _) ≫ eqToHom _ =
    E.lawvereArity.map x y ≫ M.toEnrichedFunctor.map _ _
  rw [eqToHom_refl, Category.comp_id, Category.id_comp]

private theorem presheafToModelObj (E : Lawvere (A := A) Φ)
    (W : Presheaf V E.Lᵒᵖ) :
    EnrichedChangeOfIndexSpec.restrict (arity E) W.toEnrichedFunctor =
      E.lawvereArity.comp V (onOriginalSource W.toEnrichedFunctor) := rfl

end OppositeModels

section SemanticRestriction

open EnrichedNaturalHomSpec (Presheaf proj)
open EnrichedMonadSpec (AlgebraData AlgebraOperations)
open EnrichedPointwiseSpec (enrichment)
open EnrichedFreeArityAlgebrasSpec (forget)
open WeightedTheoryToMonadSpec (arity Realization)
open EnrichedPresheafMonadSpec (Presentation)
open EnrichedTheorySpec.Extension (enriched_assoc)
open CategoryTheory.Category
open private strictIsoOfComponents comparisonAt from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
open private whiskerIso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

local notation "⟪" X "⟫" => ForgetEnrichment.of V X

omit [MonoidalCategory V] [EnrichedBase V] in
private theorem precomp_heq {W X Y Y' : V} (p : W ⟶ X) (h : Y = Y')
    {f : X ⟶ Y} {g : X ⟶ Y'} (he : HEq f g) : HEq (p ≫ f) (p ≫ g) := by
  subst Y'
  exact heq_of_eq (congrArg (p ≫ ·) (eq_of_heq he))

private theorem restrictedFullNerve (hI : ArityHypotheses Φ I) (x : K) :
    (opposite (smallInclusion hI)).comp V (nerve inc x) = nerve I x := by
  have ei : (opposite (smallInclusion hI)).comp V (opposite inc) = opposite I := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro a b
    change (I.map b.unop a.unop ≫ 𝟙 _) ≫ eqToHom _ = I.map b.unop a.unop
    rw [eqToHom_refl, Category.comp_id, Category.comp_id]
  have eh := enriched_assoc (opposite (smallInclusion hI)) (opposite inc)
    (WeightedLimitsSpec.homTo x)
  exact eh.symm.trans (congrArg (fun G ↦ G.comp V (WeightedLimitsSpec.homTo x)) ei)

private def fullNerveAction {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB) :
    letI := RA.fullEnrichment
    EnrichedFunctor V K (StrictEnrichedFunctor V Arᵒᵖ V) := by
  letI := RA.fullEnrichment
  let n := enrichedAction M.nerveAction
  exact
    { obj := fun x ↦ n.obj ⟪x⟫
      map := fun x y ↦ n.map ⟪x⟫ ⟪y⟫
      map_id := fun x ↦ n.map_id ⟪x⟫
      map_comp := fun x y z ↦ n.map_comp ⟪x⟫ ⟪y⟫ ⟪z⟫ }

private theorem fullNerveAction_restrict {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB)
    (ops : Operations V Aᵒᵖ)
    (N : letI := enrichment ops; EnrichedFunctor V K (Presheaf V A))
    (hN : HasNerveAction ops I N) :
    letI := RA.fullEnrichment; letI := enrichment ops
    (fullNerveAction M).comp V (enrichedRestriction RA ops) = N := by
  letI := RA.fullEnrichment
  letI := enrichment ops
  let Q := (fullNerveAction M).comp V (enrichedRestriction RA ops)
  have ho (x : K) : Q.obj x = N.obj x := calc
    _ = (opposite (smallInclusion hI)).comp V (nerve inc x) :=
      congrArg (fun F ↦ (opposite (smallInclusion hI)).comp V F) (M.isNerve.1 ⟪x⟫)
    _ = _ := (restrictedFullNerve hI x).trans (hN.1 x).symm
  refine EnrichedFunctor.ext V ho ?_
  intro x y
  apply comp_eqToHom_of_heq _
  apply map_heq_of_proj (ho x) (ho y)
  intro d
  refine (heq_of_eq ?_).trans ((M.nerve_component ⟪x⟫ ⟪y⟫ ((opposite (smallInclusion hI)).obj d)).trans
    (hN.2 x y d).symm)
  exact (Category.assoc _ _ _).trans
    (congrArg (M.nerveAction.map ⟪x⟫ ⟪y⟫ ≫ ·) (enrichedRestriction_proj RA ops _ _ d))

private theorem presheafArityAction {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB)
    (opsA : Operations V Aᵒᵖ) (opsB : Operations V S.theory.Lᵒᵖᵒᵖ)
    (P : Presentation opsA opsB (arity S.theory)) :
    letI := M.fullModel; letI := RA.fullEnrichment
    letI := enrichment opsA; letI := enrichment opsB
    (enrichedAction M.arityAction).comp V (enrichedRestriction RA opsA) =
      (restrictionToSmallModels M).comp V ((doubleModelFunctorAt S.theory opsB).comp V P.right.functor) := by
  obtain rfl := ops_unique opsB
  letI := M.fullModel
  letI := RA.fullEnrichment
  letI := RB.fullEnrichment
  letI := enrichment opsA
  let L := (enrichedAction M.arityAction).comp V (enrichedRestriction RA opsA)
  let D := doubleModelFunctor S.theory
  let R := restrictionToSmallModels M
  let Q := R.comp V (D.comp V P.right.functor)
  have ho (X : Model E) : L.obj X = Q.obj X := calc
    _ = ((opposite (smallInclusion hI)).comp V E.lawvereArity).comp V (modelFunctor X) :=
      (enriched_assoc _ _ _).symm
    _ = (S.theory.lawvereArity.comp V S.incl).comp V (modelFunctor X) :=
      congrArg (fun F ↦ F.comp V (modelFunctor X)) S.square
    _ = S.theory.lawvereArity.comp V (modelFunctor (R.obj X)) := enriched_assoc _ _ _
    _ = _ := (unrestrictedModelObj S.theory (R.obj X).obj).symm.trans (P.right.obj_eq _).symm
  refine EnrichedFunctor.ext V ho ?_
  intro X Y
  apply comp_eqToHom_of_heq _
  apply map_heq_of_proj (ho X) (ho Y)
  intro d
  let a := (opposite (smallInclusion hI)).obj d
  let z := S.theory.lawvereArity.obj d
  let z' := E.lawvereArity.obj a
  have hz : S.incl.obj z = z' :=
    congrArg (fun F : EnrichedFunctor V Aᵒᵖ E.L ↦ F.obj d) S.square.symm
  have hL : L.map X Y ≫ proj (L.obj X).toEnrichedFunctor (L.obj Y).toEnrichedFunctor d =
      M.fullForget.map X Y ≫ RB.families.component X.obj Y.obj z' := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (M.arityAction.map X Y ≫ ·) (enrichedRestriction_proj RA opsA _ _ d)).trans
        (M.arity_component X Y a))
  have hQ : HEq (Q.map X Y ≫ proj (Q.obj X).toEnrichedFunctor (Q.obj Y).toEnrichedFunctor d)
      (M.fullForget.map X Y ≫ RB.families.component X.obj Y.obj (S.incl.obj z)) := by
    have hright := P.right.map_proj (D.obj (R.obj X)) (D.obj (R.obj Y)) d.unop
    have hh (W : Model E) :
        (Q.obj W).toEnrichedFunctor.obj d = (modelFunctor (R.obj W)).obj z :=
      (congrArg (fun F : EnrichedFunctor V Aᵒᵖ V ↦ F.obj d) (P.right.obj_eq _))
    let toD := R.map X Y ≫ D.map (R.obj X) (R.obj Y)
    refine (heq_of_eq ?_).trans ((precomp_heq toD
      (congrArg₂ (fun p q : V ↦ (ihom p).obj q) (hh X) (hh Y)) hright).trans (heq_of_eq ?_))
    · exact (congrArg (· ≫ proj (Q.obj X).toEnrichedFunctor (Q.obj Y).toEnrichedFunctor d)
        (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (R.map X Y ≫ ·) (doubleModelFunctor_map S.theory (R.obj X) (R.obj Y)
          (op ((arity S.theory).obj d.unop)))).trans (restrictionToSmallModels_proj M X Y z))
  exact (heq_of_eq hL).trans
    ((dependent_congr (fun b ↦ M.fullForget.map X Y ≫ RB.families.component X.obj Y.obj b)
      hz.symm).trans hQ.symm)

private def fullConcreteCarrier {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB) :
    letI := M.fullConcrete; EnrichedFunctor V (Concrete E M.nerveFunctor) K := by
  letI := M.fullConcrete
  let F := enrichedAction M.carrierAction
  exact
    { obj := fun X ↦ ForgetEnrichment.to V (F.obj X)
      map := F.map
      map_id := F.map_id
      map_comp := F.map_comp }

private def fullConcreteArityIso {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB) :
    letI := M.fullConcrete; letI := M.fullModel; letI := RA.fullEnrichment
    StrictNatIso ((enrichedAction M.modelAction).comp V (enrichedAction M.arityAction))
      ((fullConcreteCarrier M).comp V (fullNerveAction M)) := by
  letI := M.fullConcrete
  letI := M.fullModel
  letI := RA.fullEnrichment
  let L := (enrichedAction M.modelAction).comp V (enrichedAction M.arityAction)
  let R := (fullConcreteCarrier M).comp V (fullNerveAction M)
  let e (X : Concrete E M.nerveFunctor) : ⟪L.obj X⟫ ≅ ⟪R.obj X⟫ := by
    haveI : IsIso X.obj.hom := X.property
    exact (ForgetEnrichment.equivInverse V _).mapIso (asIso X.obj.hom)
  refine strictIsoOfComponents e ?_
  intro X Y
  exact (Category.assoc _ _ _).trans ((M.concrete_compatible X Y).trans (Category.assoc _ _ _).symm)

private theorem comparisonOverRestriction
    {J : Lawvere (A := A) Φ} {opsA : Operations V Aᵒᵖ}
    {opsB : Operations V J.Lᵒᵖᵒᵖ} {P : Presentation opsA opsB (arity J)}
    (ops : letI := enrichment opsA; AlgebraOperations P.monad) (c : P.Comparison ops) :
    letI := enrichment opsA; letI := enrichment opsB; letI := ops.enrichment
    c.equivalence.functor.comp V (forget P.monad ops) = P.right.functor := by
  letI := enrichment opsA
  letI := enrichment opsB
  letI := ops.enrichment
  refine EnrichedFunctor.ext V c.carrier_eq ?_
  intro X Y
  exact (Category.assoc _ _ _).trans (c.map_proj X Y)

end SemanticRestriction

section EnrichedSemantics

open EnrichedNaturalHomSpec (Presheaf)
open EnrichedMonadSpec (AlgebraData AlgebraOperations)
open EnrichedPointwiseSpec (enrichment)
open EnrichedFreeArityAlgebrasSpec (forget)
open WeightedTheoryToMonadSpec (arity Realization)
open EnrichedPresheafMonadSpec (Presentation)
open EnrichedTheorySpec.Extension (enriched_assoc)
open CategoryTheory.Category
open private comparisonAt from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
open private whiskerIso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private equivalenceMap_isIso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.ContinuousFunctorReflection

local notation "⟪" X "⟫" => ForgetEnrichment.of V X

omit [EnrichedBase V] in
private theorem comparisonIso_inv {C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    {F G : EnrichedFunctor V C D} (s : StrictNatIso F G) (X Y : C) :
    G.map X Y ≫ (Iso.eHomCongr V (comparisonAt s X) (comparisonAt s Y)).inv = F.map X Y := by
  have h := s.hom.naturality X Y
  let i := comparisonAt s Y
  change F.map X Y ≫ eHomWhiskerLeft V ⟪F.obj X⟫ i.hom =
    G.map X Y ≫ eHomWhiskerRight V (comparisonAt s X).hom ⟪G.obj Y⟫ at h
  change G.map X Y ≫ eHomWhiskerRight V (comparisonAt s X).hom ⟪G.obj Y⟫ ≫
    eHomWhiskerLeft V ⟪F.obj X⟫ i.inv = _
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ eHomWhiskerLeft V ⟪F.obj X⟫ i.inv) h.symm).trans ?_)
  rw [Category.assoc, ← eHomWhiskerLeft_comp, i.hom_inv_id]
  exact (congrArg (F.map X Y ≫ ·) (eHomWhiskerLeft_id V ⟪F.obj X⟫ ⟪F.obj Y⟫)).trans (comp_id _)

private theorem arity_bijective (J : Lawvere (A := A) Φ) : Function.Bijective (arity J).obj := by
  have h (x : A) : (arity J).obj x = op (op (Label.mk x)) := congrArg op (labelEq J (op x))
  constructor
  · intro x y eq
    have e := (h x).symm.trans (eq.trans (h y))
    exact congrArg (fun l : J.Lᵒᵖ ↦ l.unop.unop.arity) e
  · intro y
    exact ⟨y.unop.unop.arity, h _⟩

private theorem fullEnrichedSemantics {E : Lawvere (A := Ar) Φ} {hI : ArityHypotheses Φ I}
    {S : SmallTheory (smallInclusion hI) E} {h : modelTest S}
    {RA : PresheafRestriction (opposite (smallInclusion hI))} {RB : PresheafRestriction S.incl}
    (M : ModelRestriction (E := E) inc I S h RA RB)
    {opsA : Operations V Aᵒᵖ} {opsB : Operations V S.theory.Lᵒᵖᵒᵖ}
    {N : letI := enrichment opsA; EnrichedFunctor V K (Presheaf V A)}
    (hN : HasNerveAction opsA I N)
    (hff : letI := enrichment opsA; EnrichedFullyFaithful N)
    (hImage : letI := enrichment opsA; ∀ W : Presheaf V A, (∃ x : K, Nonempty (W ≅ N.obj x)) ↔
      WeightClassSpec.Continuous Φ W.toEnrichedFunctor)
    (T : Realization S.theory opsA opsB N)
    (ho : (modelProjection (F := E) (N := M.nerveFunctor)).IsEquivalence) :
    FullSemantics S h RA RB M T := by
  classical
  obtain rfl := ops_unique opsA
  obtain rfl := ops_unique opsB
  letI := enrichment (NaturalHom.pointwiseOperations (V := V) (D := Aᵒᵖ) (C := V))
  letI := enrichment (NaturalHom.pointwiseOperations (V := V) (D := S.theory.Lᵒᵖᵒᵖ) (C := V))
  letI := M.fullConcrete
  letI := M.fullModel
  letI := RA.fullEnrichment
  let P := T.presheaf
  obtain ⟨ops, ⟨c⟩⟩ := EnrichedPresheafMonad.algebraIdentification
    (arity_bijective S.theory) P T.formulas
  letI := ops.enrichment
  obtain ⟨d, hd⟩ := fullModelProjection M ho
  let U := fullConcreteCarrier M
  let R := restrictionToSmallModels M
  let D := doubleModelFunctor S.theory
  let H := enrichedAction M.modelAction
  let F := H.comp V (R.comp V (D.comp V c.equivalence.functor))
  have hF : EnrichedFullyFaithful F := by
    intro X Y
    change IsIso (H.map X Y ≫ R.map (H.obj X) (H.obj Y) ≫
      D.map (R.obj (H.obj X)) (R.obj (H.obj Y)) ≫
        c.equivalence.functor.map (D.obj (R.obj (H.obj X))) (D.obj (R.obj (H.obj Y))))
    letI : IsIso (H.map X Y) := M.modelAction_fullyFaithful X Y
    letI : IsIso (R.map (H.obj X) (H.obj Y)) := restrictionToSmallModels_isIso M _ _
    letI : IsIso (D.map (R.obj (H.obj X)) (R.obj (H.obj Y))) :=
      doubleModelFunctor_fullyFaithful S.theory _ _
    letI : IsIso (c.equivalence.functor.map (D.obj (R.obj (H.obj X))) (D.obj (R.obj (H.obj Y)))) :=
      equivalenceMap_isIso c.equivalence _ _
    infer_instance
  let r := enrichedRestriction RA NaturalHom.pointwiseOperations
  have hleft : (H.comp V (enrichedAction M.arityAction)).comp V r = F.comp V (forget P.monad ops) := by
    calc
      _ = H.comp V ((enrichedAction M.arityAction).comp V r) := enriched_assoc _ _ _
      _ = H.comp V (R.comp V (D.comp V P.right.functor)) :=
        congrArg (H.comp V ·) (presheafArityAction M _ _ P)
      _ = _ := by
        exact (congrArg (fun J ↦ H.comp V (R.comp V (D.comp V J)))
          (comparisonOverRestriction ops c).symm).trans (by
          simp only [F, enriched_assoc])
  have hright : (U.comp V (fullNerveAction M)).comp V r = U.comp V N :=
    (enriched_assoc _ _ _).trans (congrArg (U.comp V ·) (fullNerveAction_restrict M _ N hN))
  have e : StrictNatIso (F.comp V (forget P.monad ops)) (U.comp V N) :=
    hleft ▸ hright ▸ whiskerIso (fullConcreteArityIso M) r
  let es : StrictNatIso (U.comp V N) (F.comp V (forget P.monad ops)) :=
    ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩
  let k (X : Concrete E M.nerveFunctor) := comparisonAt es X
  have hk (X Y : Concrete E M.nerveFunctor) :
      F.map X Y ≫ EnrichedMonadSpec.proj (F.obj X) (F.obj Y) ≫
        (Iso.eHomCongr V (k X) (k Y)).inv = U.map X Y ≫ N.map (U.obj X) (U.obj Y) :=
    (Category.assoc _ _ _).symm.trans (comparisonIso_inv es X Y)
  have ess (X : AlgebraData T.lift.monad) :
      ∃ Y : Concrete E M.nerveFunctor,
        Nonempty (⟪F.obj Y⟫ ≅ ⟪EnrichedMonadRestriction.compareObj T.lift X⟫) := by
    let X' := EnrichedMonadRestriction.compareObj T.lift X
    let W := c.equivalence.inverse.obj X'
    let i := c.equivalence.counitIso.forget.app ⟪X'⟫
    have iw : (c.equivalence.functor.obj W).carrier ≅ N.obj X.carrier := by
      apply (ForgetEnrichment.equivFunctor V (Presheaf V A)).mapIso
      exact ((forget P.monad ops).forget.mapIso i)
    have hp : P.right.functor.obj W ≅ N.obj X.carrier :=
      (eqToIso (c.carrier_eq W).symm) ≪≫ iw
    have hc : WeightClassSpec.Continuous Φ (P.right.functor.obj W).toEnrichedFunctor :=
      (hImage (P.right.functor.obj W)).mp ⟨X.carrier, ⟨hp⟩⟩
    let B : Model S.theory := ⟨onOriginalSource W.toEnrichedFunctor,
      (P.right.obj_eq W).trans (presheafToModelObj S.theory W) ▸ hc⟩
    have hW : D.obj B = W := by
      refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
      intro x y
      change (𝟙 _ ≫ W.toEnrichedFunctor.map x y) ≫ eqToHom _ = W.toEnrichedFunctor.map x y
      rw [eqToHom_refl, Category.comp_id, Category.id_comp]
    let eR := fullModelEquivalence M
    let T₁ := eR.inverse.obj B
    let Y := d.inverse.obj T₁
    have i₁ : ⟪H.obj Y⟫ ≅ ⟪T₁⟫ :=
      eqToIso (congrArg (fun (J : EnrichedFunctor V (Concrete E M.nerveFunctor) (Model E)) ↦
        ⟪J.obj Y⟫) hd.symm) ≪≫ d.counitIso.forget.app ⟪T₁⟫
    have i₂ : ⟪R.obj T₁⟫ ≅ ⟪B⟫ := eR.counitIso.forget.app ⟪B⟫
    have i₃ : ⟪D.obj (R.obj (H.obj Y))⟫ ≅ ⟪W⟫ :=
      D.forget.mapIso (R.forget.mapIso i₁ ≪≫ i₂) ≪≫ eqToIso (congrArg (ForgetEnrichment.of V) hW)
    exact ⟨Y, ⟨c.equivalence.functor.forget.mapIso i₃ ≪≫ i⟩⟩
  obtain ⟨opsP, eP, heP, G, hG, ⟨alpha⟩⟩ := liftComparison T.lift hff ops F hF U k hk ess
  letI := opsP.enrichment
  letI := RB.fullEnrichment
  let J := H.comp V (R.comp V D)
  refine ⟨opsP, eP, d,
    fun X ↦ congrArg (fun F : EnrichedFunctor V (Concrete E M.nerveFunctor) K ↦ F.obj X) heP,
    fun X Y ↦ dependent_congr (fun F ↦ F.map X Y) heP,
    fun X ↦ congrArg (fun F : EnrichedFunctor V (Concrete E M.nerveFunctor) (Model E) ↦
      F.obj X) hd,
    fun X Y ↦ dependent_congr (fun F ↦ F.map X Y) hd,
    ops, c, J, G, hG, ?_, ?_, ?_⟩
  · intro X
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    change (𝟙 _ ≫ (modelFunctor (R.obj (H.obj X))).map x y) ≫ eqToHom _ =
      (modelFunctor (R.obj (H.obj X))).map x y
    rw [eqToHom_refl, Category.comp_id, Category.id_comp]
  · intro X Y d
    apply heq_of_eq
    calc
      _ = H.map X Y ≫ (R.map (H.obj X) (H.obj Y) ≫ D.map _ _) ≫
        EnrichedNaturalHomSpec.proj _ _ d := Category.assoc _ _ _
      _ = H.map X Y ≫ R.map (H.obj X) (H.obj Y) ≫
          D.map _ _ ≫ EnrichedNaturalHomSpec.proj _ _ d :=
        congrArg (H.map X Y ≫ ·) (Category.assoc _ _ _)
      _ = _ := congrArg (H.map X Y ≫ ·)
        ((congrArg (R.map (H.obj X) (H.obj Y) ≫ ·)
          (doubleModelFunctor_map S.theory (R.obj (H.obj X)) (R.obj (H.obj Y)) d)).trans
          (restrictionToSmallModels_proj M (H.obj X) (H.obj Y) d.unop.unop))
  · have hF' : J.comp V c.equivalence.functor = F := by simp only [J, F, enriched_assoc]
    exact ⟨hF'.symm ▸ alpha⟩

end EnrichedSemantics

section FreeArity

open WeightedMonadToTheorySpec (extension labelEnrichment mapHom)
open EnrichedFreeArityAlgebrasSpec (FreeArity ArityLaws)
open private enrichment_ext enrichedFunctor_heq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions

private theorem extension_eq {E F : Extension (V := V) (opLabelEquiv A)}
    (hen : E.enrichment = F.enrichment)
    (hm : ∀ x y, HEq ((letI := E.enrichment; E.arities.map x y))
      ((letI := F.enrichment; F.arities.map x y))) : E = F := by
  have hf := enrichedFunctor_heq hen
    (f := E.arities) (g := F.arities) (funext fun x ↦ (E.onLabels x).trans (F.onLabels x).symm) hm
  cases E
  cases F
  dsimp at hen hf
  cases hen
  cases eq_of_heq hf
  rfl

private def fullFree (h : WeightClassSpec.Cocontinuous Φ inc) (P : MonadData V K) :
    FreeArityTheory (Φ := Φ) inc P where
  laws := TopicsUA.FreeArity.laws P inc (EnrichedAlgebra.operations P)
  pure := TopicsUA.FreeArity.pure P inc
  labels := rfl
  pure_homs := fun _ _ ↦ HEq.rfl
  continuous := (WeightedMonadToTheory.theory Φ inc h P).property

private theorem restricted_free_extension (hI : ArityHypotheses Φ I)
    (h : WeightClassSpec.Cocontinuous Φ inc) (P : MonadData V K) (B : FreeTheory Φ I P) :
    restrictedExtension I hI.presentable (fullFree h P).theory = B.theory.obj := by
  apply extension_eq
  · exact enrichment_ext rfl HEq.rfl HEq.rfl
  · intro x y
    change HEq ((I.map y.unop x.unop ≫
      (WeightedMonadToTheory.theory Φ inc h P).lawvereArity.map
        (op ⟨I.obj x.unop, hI.presentable x.unop⟩) (op ⟨I.obj y.unop, hI.presentable y.unop⟩)))
      (B.pure.map y.unop x.unop ≫ 𝟙 _)
    rw [Category.comp_id]
    refine HEq.trans ?_ (B.pure_homs y.unop x.unop).symm
    change HEq (I.map y.unop x.unop ≫
      (EnrichedFreeArityAlgebrasSpec.pureMap P inc
        ⟨I.obj y.unop, hI.presentable y.unop⟩ ⟨I.obj x.unop, hI.presentable x.unop⟩ ≫ 𝟙 _))
      (EnrichedFreeArityAlgebrasSpec.pureMap P I y.unop x.unop)
    simp [EnrichedFreeArityAlgebrasSpec.pureMap, fullInclusion]
    exact congrArg (I.map y.unop x.unop ≫ ·) (Category.id_comp _)

private abbrev fullFreeMap (h : WeightClassSpec.Cocontinuous Φ inc)
    {P Q : MonadData V K} (p : HomData P Q) :
    (fullFree h P).theory ⟶ (fullFree h Q).theory :=
  (WeightedMonadToTheory.functor Φ inc h).map p

private theorem fullFreeMap_id (h : WeightClassSpec.Cocontinuous Φ inc) (P : MonadData V K) :
    fullFreeMap h (EnrichedMonad.idHom P) = 𝟙 _ :=
  (WeightedMonadToTheory.functor Φ inc h).map_id P

private theorem fullFreeMap_comp (h : WeightClassSpec.Cocontinuous Φ inc)
    {P Q U : MonadData V K} (p : HomData P Q) (q : HomData Q U) :
    fullFreeMap h (EnrichedMonad.compHom p q) = fullFreeMap h p ≫ fullFreeMap h q :=
  (WeightedMonadToTheory.functor Φ inc h).map_comp p q

private theorem fullFreeMap_hom (h : WeightClassSpec.Cocontinuous Φ inc)
    {P Q : MonadData V K} (p : HomData P Q) (a b : Ar) :
    HEq ((triangleFunctor (fullFreeMap h p)).map (op (Label.mk b)) (op (Label.mk a)))
      (mapHom p inc a b) :=
  WeightedMonadToTheory.functor_map_hom Φ inc h p a b

variable [cat : Category.{max w u} (MonadData V K)]

private def fullFreeFunctor (arrows : MonadArrows (V := V) (K := K))
    (h : WeightClassSpec.Cocontinuous Φ inc) : Monads ⥤ Lawvere (A := Ar) Φ where
  obj P := (fullFree h P.obj).theory
  map p := fullFreeMap h (arrows.equiv _ _ p.hom)
  map_id P := calc
    _ = fullFreeMap h (EnrichedMonad.idHom P.obj) :=
      congrArg (fullFreeMap h) (EnrichedMonadSpec.HomData.ext (arrows.identity P.obj))
    _ = _ := fullFreeMap_id h P.obj
  map_comp {P Q U} p q := calc
    _ = fullFreeMap h (EnrichedMonad.compHom (arrows.equiv _ _ p.hom) (arrows.equiv _ _ q.hom)) :=
      congrArg (fullFreeMap h) (EnrichedMonadSpec.HomData.ext
        (arrows.composition P.obj Q.obj U.obj p.hom q.hom))
    _ = _ := fullFreeMap_comp h _ _

private theorem fullFreeFunctor_map (arrows : MonadArrows (V := V) (K := K))
    (h : WeightClassSpec.Cocontinuous Φ inc) {P Q : Monads} (p : P ⟶ Q) (a b : Ar) :
    HEq ((triangleFunctor ((fullFreeFunctor arrows h).map p)).map (op (Label.mk b)) (op (Label.mk a)))
      (mapHom (arrows.equiv _ _ p.hom) inc a b) :=
  fullFreeMap_hom h (arrows.equiv _ _ p.hom) a b

private theorem fullFreeFunctor_restrict (hI : ArityHypotheses Φ I)
    (h : WeightClassSpec.Cocontinuous Φ inc) {opsA : Operations V Aᵒᵖ}
    {arrows : MonadArrows (V := V) (K := K)} (s : SmallResult (Φ := Φ) I opsA arrows)
    (r : Lawvere (A := Ar) Φ ≌ Lawvere (A := A) Φ)
    (hr : IsRestriction I hI.presentable r.functor) :
    Nonempty (s.equivalence.inverse ≅ fullFreeFunctor arrows h ⋙ r.functor) := by
  have hrB (P : Monads) :
      r.functor.obj ((fullFreeFunctor arrows h).obj P) = (s.free P.obj).theory :=
    ObjectProperty.FullSubcategory.ext
      ((hr.1 ((fullFreeFunctor arrows h).obj P)).trans (restricted_free_extension hI h P.obj _))
  let e (P : Monads) := (s.inverse_obj P).trans (hrB P).symm
  refine ⟨NatIso.ofComponents (fun P ↦ eqToIso (e P)) ?_⟩
  intro P Q p
  apply triangle_ext
  intro x y
  have hs := s.inverse_map P Q p y.unop.arity x.unop.arity
  have hm := transported_triangle_map (s.inverse_obj P).symm (s.inverse_obj Q)
    (s.equivalence.inverse.map p) x y
  have hp := (hr.2 _ _ ((fullFreeFunctor arrows h).map p) x y)
  have ht := fullFreeFunctor_map arrows h p
    ⟨I.obj y.unop.arity, hI.presentable y.unop.arity⟩
    ⟨I.obj x.unop.arity, hI.presentable x.unop.arity⟩
  have hl := (transported_triangle_map rfl (e Q) (s.equivalence.inverse.map p) x y)
  have hh := (transported_triangle_map (e P) rfl (r.functor.map ((fullFreeFunctor arrows h).map p)) x y)
  change HEq _ _ 
  have hleft : HEq ((triangleFunctor (s.equivalence.inverse.map p ≫ eqToHom (e Q))).map x y)
      ((triangleFunctor (s.equivalence.inverse.map p)).map x y) := by
    refine (dependent_congr (fun t ↦ (triangleFunctor t).map x y) ?_).trans hl
    symm
    exact Category.id_comp _
  refine hleft.trans ?_
  refine hm.symm.trans (hs.trans ?_)
  refine ht.symm.trans (hp.symm.trans ?_)
  refine hh.symm.trans (dependent_congr (fun t ↦ (triangleFunctor t).map x y) ?_)
  exact congrArg (eqToHom (e P) ≫ ·) (Category.comp_id _)

private theorem reindexing_transport {opsA : Operations V Aᵒᵖ}
    {arrows : MonadArrows (V := V) (K := K)} (s : SmallResult (Φ := Φ) I opsA arrows)
    {X Y X' Y' : Lawvere (A := A) Φ} (hx : X' = X) (hy : Y' = Y) (g : X ⟶ Y) :
    letI := EnrichedPointwiseSpec.enrichment opsA
    let F (Z : Lawvere (A := A) Φ) : Monads :=
      ⟨(s.realize Z).lift.monad, (s.realize Z).accessible⟩
    let eX := (s.forward_obj X).trans (congrArg F hx.symm)
    let eY := (s.forward_obj Y).trans (congrArg F hy.symm)
    Reindexing (s.realize X') (s.realize Y') (eqToHom hx ≫ g ≫ eqToHom hy.symm)
      (arrows.equiv _ _ ((eqToHom eX.symm ≫ s.equivalence.functor.map g ≫ eqToHom eY).hom)) := by
  subst X'
  subst Y'
  have hg : eqToHom (rfl : X = X) ≫ g ≫ eqToHom (rfl : Y = Y).symm = g := by
    rw [eqToHom_refl, eqToHom_refl]
    exact (Category.id_comp _).trans (Category.comp_id _)
  change Reindexing (s.realize X) (s.realize Y) (eqToHom rfl ≫ g ≫ eqToHom rfl)
    (arrows.equiv _ _ ((eqToHom (s.forward_obj X).symm ≫ s.equivalence.functor.map g ≫
      eqToHom (s.forward_obj Y)).hom))
  rw [hg]
  exact s.forward_map X Y g

private theorem fullResult (fullModels : FullModelRestriction.{w,v,i,u})
    (fullTheories : FullTheoryRestriction.{w,v,i,u}) (hsm : LocallySmall Φ) (hsat : Saturated Φ)
    (hax : AxiomA Φ) (hB : B1 Φ K) (hI : ArityHypotheses Φ I)
    {opsA : Operations V Aᵒᵖ} {arrows : MonadArrows (V := V) (K := K)}
    (s : SmallResult (Φ := Φ) I opsA arrows) : Nonempty (FullResult hI s) := by
  obtain ⟨r, hr⟩ := fullTheories Φ I hsm hsat hax hB hI
  obtain ⟨models⟩ := modelRestrictions fullModels hsm hsat hax hB hI r.functor hr
  have hcol : PresentableColimits.{w,v,i,u} := AbsoluteWeightedArityPresentations.presentableColimits
  have hi : WeightClassSpec.Cocontinuous Φ inc := (hcol (K := K) Φ hsm hsat hax hB).2
  obtain ⟨iso⟩ := fullFreeFunctor_restrict hI hi s r hr
  let e := r.trans s.equivalence
  have i : e.inverse ⋙ r.functor ≅ fullFreeFunctor arrows hi ⋙ r.functor :=
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ r.counitIso ≪≫ Functor.rightUnitor _) ≪≫ iso
  let E := e.changeInverse (Functor.fullyFaithfulCancelRight _ i)
  letI := EnrichedPointwiseSpec.enrichment opsA
  let P (Z : Lawvere (A := A) Φ) : Monads :=
    ⟨(s.realize Z).lift.monad, (s.realize Z).accessible⟩
  have forward_obj (T : Lawvere (A := Ar) Φ) :
      E.functor.obj T = P (models.smallTheory T).theory :=
    (s.forward_obj (r.functor.obj T)).trans (congrArg P (models.theory_eq T).symm)
  refine ⟨⟨r, hr, E, rfl, fullFree hi, fun _ ↦ rfl, ?_, models, forward_obj, ?_, ?_⟩⟩
  · intro P Q p a b
    exact (transported_triangle_map rfl rfl ((fullFreeFunctor arrows hi).map p) _ _).trans
      (fullFreeFunctor_map arrows hi p a b)
  · intro X Y f g hg
    subst g
    exact reindexing_transport s (models.theory_eq X) (models.theory_eq Y) (r.functor.map f)
  · intro F
    let Q := models.smallTheory F
    have hQ := models.theory_eq F
    have htransport : ∀ (G : Lawvere (A := A) Φ), Q.theory = G →
        OrdinarySemantics (E := F) (models.models F).nerveFunctor
          (letI := EnrichedPointwiseSpec.enrichment opsA; (s.realize G).lift.monad) := by
      intro G hG
      subst G
      exact ordinaryFullFromSmall Q (models.test F) models.arities (models.presheaves F)
        (models.models F) s.nerve_action (s.realize Q.theory) (s.semantics Q.theory)
    exact htransport _ hQ

end FreeArity

/-- Assemble the full comparison from the three restriction and comparison results. -/
theorem lawvereTheoryComparison_conditional :
    FullModelRestriction.{w,v,i,u} →
    FullTheoryRestriction.{w,v,i,u} →
    SmallComparison.{w,v,i,u} →
    LawvereTheoryComparison.{w,v,i,u} := by
  intro fullModels fullTheories smallComparison V _ _ _ K _ Φ hsm hsat hax hB
  obtain ⟨hK, existsA, nerve⟩ :=
    WeightedPresentableArityTheorem.weightedPresentableArityTheorem Φ hsm hsat hax hB
  refine ⟨hK, existsA, ?_⟩
  intro A _ I hI
  obtain ⟨opsA, _⟩ := nerve I hI
  obtain ⟨cat, arrows, ⟨small⟩⟩ := smallResult smallComparison opsA hsm hsat hax hK hI
  letI := cat
  exact ⟨cat, opsA, arrows, small, fullResult fullModels fullTheories hsm hsat hax hB hI small⟩

/-- The complete comparison from the specified three conditional premises. -/
theorem lawvereComparison_conditional :
    FullModelRestriction.{w,v,i,u} →
    FullTheoryRestriction.{w,v,i,u} →
    SmallComparison.{w,v,i,u} →
    LawvereComparison.{w,v,i,u} := by
  intro fullModels fullTheories smallComparison V _ _ _ K _ Φ hsm hsat hax hb
  obtain ⟨hK, hA, compare⟩ :=
    lawvereTheoryComparison_conditional fullModels fullTheories smallComparison Φ hsm hsat hax hb
  refine ⟨hK, hA, ?_⟩
  intro A _ I hI
  obtain ⟨cat, opsA, arrows, small, ⟨full⟩⟩ := compare I hI
  letI := cat
  letI := EnrichedPointwiseSpec.enrichment opsA
  obtain ⟨N, hN, _, hff, _, hImage, _⟩ :=
    WeightedArityNerve.weightedNerve Φ opsA I hsm hsat hax hK hI
  have hN_eq := nerve_unique opsA small.nerve N small.nerve_action hN
  have hff' : EnrichedFullyFaithful small.nerve := hN_eq.symm ▸ hff
  have hImage' : ∀ W : EnrichedNaturalHomSpec.Presheaf V A,
      (∃ x : K, Nonempty (W ≅ small.nerve.obj x)) ↔
        WeightClassSpec.Continuous Φ W.toEnrichedFunctor := hN_eq.symm ▸ hImage
  refine ⟨cat, opsA, arrows, small, full, ?_⟩
  intro E
  let S := full.models.smallTheory E
  let M := full.models.models E
  obtain ⟨ops, e, hc, ho⟩ := full.ordinary_semantics E
  exact fullEnrichedSemantics M small.nerve_action hff' hImage' (small.realize S.theory) ho

end TopicsUA.EnrichedLawvereComparison

universe v8_closure_089000b87494f222_u0 v8_closure_089000b87494f222_u1 v8_closure_089000b87494f222_u2 v8_closure_089000b87494f222_u3
theorem _root_.«TopicsUA».«EnrichedLawvereComparison».«lawvereComparison» : _root_.«TopicsUA».«EnrichedLawvereComparisonSpec».«LawvereComparison».{v8_closure_089000b87494f222_u0, v8_closure_089000b87494f222_u1, v8_closure_089000b87494f222_u2, v8_closure_089000b87494f222_u3} :=
  @_root_.«TopicsUA».«EnrichedLawvereComparison».«lawvereComparison_conditional».{v8_closure_089000b87494f222_u0, v8_closure_089000b87494f222_u1, v8_closure_089000b87494f222_u2, v8_closure_089000b87494f222_u3} (@_root_.«TopicsUA».«FullWeightedModelRestriction».«fullModelRestriction».{v8_closure_089000b87494f222_u0, v8_closure_089000b87494f222_u1, v8_closure_089000b87494f222_u2, v8_closure_089000b87494f222_u3}) (@_root_.«TopicsUA».«FullWeightedTheoryRestriction».«fullTheoryRestriction».{v8_closure_089000b87494f222_u0, v8_closure_089000b87494f222_u1, v8_closure_089000b87494f222_u2, v8_closure_089000b87494f222_u3}) (@_root_.«TopicsUA».«SmallWeightedTheoryEquivalence».«smallComparison».{v8_closure_089000b87494f222_u0, v8_closure_089000b87494f222_u1, v8_closure_089000b87494f222_u2, v8_closure_089000b87494f222_u3})

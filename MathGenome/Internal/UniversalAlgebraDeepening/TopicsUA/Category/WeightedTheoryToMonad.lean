import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedTheoryToMonad
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad
import Batteries.Tactic.OpenPrivate

/-! Accessible monads induced by theories on small weighted arities. -/

noncomputable section

namespace TopicsUA.WeightedTheoryToMonad

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory BraidedCategory
open Opposite
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry)
open WeightedLimits WeightedLimitsSpec
open EnrichedNaturalHomSpec (Presheaf PointwiseOperations proj)
open WeightedTheoryToMonadSpec WeightedArityNerveSpec
open EnrichedPresheafMonadSpec (Presentation)
open EnrichedMonadSpec (appHom)
open EnrichedMonadRestrictionSpec (InImage Stable Lift)

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open private ops_unique ι_colimitAction isUniversal_of_diagram_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private colimitAction_ι functor_eq_of_uncurry from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
open private preservesLimit_comp isUniversal_of_image from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {J D A : Type i} [EnrichedCategory V J] [EnrichedCategory V D] [EnrichedCategory V A]
  {K : Type u} [EnrichedCategory V K] {Φ : WeightClass.{w,v,i} V}

section ContinuousColimit

open EnrichedPointwise (transpose transpose_map_π colimitFunctor)

private theorem transpose_continuous (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))
    (h : ∀ j, WeightClass.Continuous Φ (H.obj j).toEnrichedFunctor) :
    WeightClass.Continuous Φ (transpose H) := by
  intro I _ W hW G
  apply (preservesLimit_iff _ _ _).2
  intro x c hc
  apply (EnrichedPointwise.isLimit_iff_evaluation _).2
  intro j
  let E := NaturalHom.evaluation (V := V) (C := V) j
  have he : (G.comp V (transpose H)).comp V E = G.comp V (H.obj j).toEnrichedFunctor := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro a b
    rw [eqToHom_refl, Category.comp_id]
    change (G.map a b ≫ (transpose H).map _ _) ≫ E.map _ _ =
      G.map a b ≫ (H.obj j).toEnrichedFunctor.map _ _
    rw [Category.assoc]
    exact congrArg (G.map a b ≫ ·) (transpose_map_π H _ _ j)
  have hs := congrArg WeightedLimitsSpec.doubleOpposite he
  refine isUniversal_of_diagram_eq hs.symm
    (mapCone (H.obj j).toEnrichedFunctor c) (mapCone E (mapCone (transpose H) c)) ?_
    ((preservesLimit_iff _ W G).1 (h j W hW G) x c hc)
  intro d
  apply heq_of_eq
  rw [mapCone_leg, mapCone_leg, mapCone_leg, Category.assoc]
  exact congrArg (leg c d ≫ ·) ((transpose_map_π H x (G.obj d) j).symm)

private theorem colimitFunctor_eq (W : EnrichedFunctor V Jᵒᵖ V)
    (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V)) :
    colimitFunctor W H = (transpose H).comp V (WeightClass.colimitOperation W) := by
  refine functor_eq_of_uncurry (F := colimitFunctor W H)
    (G := (transpose H).comp V (WeightClass.colimitOperation W)) (fun _ ↦ rfl) ?_
  intro d e
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
  apply EnrichedTensorCoend.tensor_hom_ext
  intro j
  rw [EnrichedFunctor.comp_map, MonoidalClosed.uncurry_natural_left]
  change _ ≫ uncurry (curry _) =
    EnrichedTensorCoend.ι W (EnrichedPointwise.column H d) j ▷ (d ⟶[V] e) ≫
      EnrichedTensorCoend.coend W (EnrichedPointwise.column H d) ◁ (transpose H).map d e ≫
      uncurry (curry _)
  simp only [MonoidalClosed.uncurry_curry]
  rw [ι_colimitAction, ← whisker_exchange_assoc]
  let X := W.obj (op j)
  let Y := (H.obj j).toEnrichedFunctor.obj d
  let f := (X ⊗ Y) ◁ (transpose H).map d e
  refine Eq.trans ?_ (congrArg (f ≫ ·)
    (colimitAction_ι W ((transpose H).obj d) ((transpose H).obj e) j)).symm
  change _ = f ≫ (α_ X Y _).hom ≫ X ◁ uncurry
    (NaturalHom.π (EnrichedPointwise.column H d) (EnrichedPointwise.column H e) j) ≫ _
  dsimp only [f]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left, transpose_map_π]
  rfl

private theorem colimitFunctor_continuous (W : EnrichedFunctor V Jᵒᵖ V)
    (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))
    (hW : WeightClass.Flat Φ W)
    (hH : ∀ j, WeightClass.Continuous Φ (H.obj j).toEnrichedFunctor) :
    WeightClass.Continuous Φ (colimitFunctor W H) := by
  rw [colimitFunctor_eq]
  intro I _ U hU G
  exact preservesLimit_comp (transpose H) (WeightClass.colimitOperation W) U G
    (transpose_continuous H hH U hU G)
    ((WeightClass.presheafFlat_iff W Φ).mp hW U hU (G.comp V (transpose H)))

end ContinuousColimit

section Nerve

private theorem reflectsColimit {C : Type*} [EnrichedCategory V C]
    (N : EnrichedFunctor V K C) (hN : EnrichedFullyFaithful N)
    {W : EnrichedFunctor V Jᵒᵖ V} {G : EnrichedFunctor V J K} {x : K}
    (c : Cocone W G x) (h : IsColimit (mapCocone N c)) : IsColimit c :=
  isUniversal_of_image N hN c h

end Nerve

section Kernel

open EnrichedTheorySpec (Lawvere)
open EnrichedTensorCoendSpec (coend ι)
open EnrichedChangeOfIndexSpec (restrict PointwiseFormula)
open EnrichedPointwise (column colimitFunctor pointwiseCocone)
open private localColimitLeg from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

variable {B : Type i} [EnrichedCategory V B] (j : EnrichedFunctor V A B)

private abbrev kernelDiagram : EnrichedFunctor V A (Presheaf V A) :=
  j.comp V (WeightedArityNerve.nerve j)

private theorem kernelColumn_eq (a : A) :
    column (kernelDiagram j) (op a) = EnrichedChangeOfIndexSpec.kernel j (j.obj a) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro b c
  rw [eqToHom_refl, Category.comp_id]
  change (j.map b c ≫ (WeightedArityNerve.nerve j).map (j.obj b) (j.obj c)) ≫
    NaturalHom.π _ _ (op a) = _
  rw [Category.assoc]
  exact congrArg (j.map b c ≫ ·) (sectionsFunctor_map_π (opposite j) (j.obj b) (j.obj c) (op a))

private theorem kernel_coend_ι (W : EnrichedFunctor V Aᵒᵖ V)
    {G G' : EnrichedFunctor V A V} (h : G = G') (b : A) :
    ι W G b ≫ eqToHom (congrArg (coend W) h) =
      eqToHom (congrArg (fun H : EnrichedFunctor V A V => W.obj (op b) ⊗ H.obj b) h) ≫
        ι W G' b := by
  subst G'
  simp

variable (P : Presentation (V := V) NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations j)

private theorem presheafMonad_obj_restrict (W : Presheaf V A) :
    (P.monad.functor.obj W).toEnrichedFunctor = restrict j (P.left.obj W).toEnrichedFunctor := by
  rw [P.functor_eq]
  exact P.right.obj_eq (P.left.obj W)

private theorem colimitFunctor_restrict (W : Presheaf V A) :
    colimitFunctor W.toEnrichedFunctor (kernelDiagram j) =
      restrict j (P.left.obj W).toEnrichedFunctor := by
  let C := colimitFunctor W.toEnrichedFunctor (kernelDiagram j)
  let F := restrict j (P.left.obj W).toEnrichedFunctor
  let q := P.formula W
  let h (a : Aᵒᵖ) : C.obj a = F.obj a :=
    (congrArg (coend W.toEnrichedFunctor) (kernelColumn_eq j a.unop)).trans
      (q.obj_eq (j.obj a.unop)).symm
  refine (functor_eq_of_uncurry (F := F) (G := C) (fun a ↦ (h a).symm) ?_).symm
  intro a b
  let H := a ⟶[V] b
  have hin (d : Aᵒᵖ) (c : A) :
      ι W.toEnrichedFunctor (column (kernelDiagram j) d) c ≫ eqToHom (h d) =
        q.inclusion (j.obj d.unop) c := by
    unfold PointwiseFormula.inclusion
    let e := congrArg (coend W.toEnrichedFunctor) (kernelColumn_eq j d.unop)
    change ι W.toEnrichedFunctor (column (kernelDiagram j) d) c ≫
      eqToHom (e.trans (q.obj_eq (j.obj d.unop)).symm) = _
    rw [← eqToHom_trans e, ← Category.assoc,
      kernel_coend_ι W.toEnrichedFunctor (kernelColumn_eq j d.unop) c,
      eqToHom_refl, Category.id_comp]
  apply EnrichedTensorCoend.tensor_hom_ext
  intro c
  change ι W.toEnrichedFunctor (column (kernelDiagram j) a) c ▷ H ≫
      eqToHom (h a) ▷ H ≫ uncurry (F.map a b) ≫ eqToHom (h b).symm =
    ι W.toEnrichedFunctor (column (kernelDiagram j) a) c ▷ H ≫ uncurry (C.map a b)
  have hf : F.map a b = j.map b.unop a.unop ≫
      (P.left.obj W).toEnrichedFunctor.map (op (j.obj a.unop)) (op (j.obj b.unop)) := rfl
  simp only [C, colimitFunctor, MonoidalClosed.uncurry_curry]
  rw [ι_colimitAction, ← comp_whiskerRight_assoc, hin, hf,
    MonoidalClosed.uncurry_natural_left]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  have he := PointwiseFormula.action q (j.obj a.unop) (j.obj b.unop) c
  change q.inclusion (j.obj a.unop) c ▷ (j.obj b.unop ⟶[V] j.obj a.unop) ≫ uncurry _ =
    (α_ _ _ _).hom ≫ W.toEnrichedFunctor.obj (op c) ◁
      uncurry ((homTo (j.obj c)).map (op (j.obj a.unop)) (op (j.obj b.unop))) ≫
      q.inclusion (j.obj b.unop) c at he
  rw [reassoc_of% he, ← hin b c]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  let X := W.toEnrichedFunctor.obj (op c)
  let Y := j.obj a.unop ⟶[V] j.obj c
  change (X ⊗ Y) ◁ j.map b.unop a.unop ≫ (α_ X Y _).hom ≫ _ = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  rfl

private theorem monadObj_eq_colimit (W : Presheaf V A) :
    (P.monad.functor.obj W).toEnrichedFunctor =
      colimitFunctor W.toEnrichedFunctor (kernelDiagram j) :=
  (presheafMonad_obj_restrict j P W).trans (colimitFunctor_restrict j P W).symm

private theorem cocone_proj_transport {H : EnrichedFunctor V J (Presheaf V A)}
    {W : EnrichedFunctor V Jᵒᵖ V} {X Y : Presheaf V A}
    (e : X = Y) (c : Cocone W H X) (a : Aᵒᵖ) (b : Jᵒᵖ) :
    uncurry (leg (e ▸ c : Cocone W H Y) b ≫
      proj (H.obj b.unop).toEnrichedFunctor Y.toEnrichedFunctor a) =
    uncurry (leg c b ≫ proj (H.obj b.unop).toEnrichedFunctor X.toEnrichedFunctor a) ≫
      eqToHom (congrArg (fun L : Presheaf V A ↦ L.toEnrichedFunctor.obj a) e) := by
  subst Y
  simp

private theorem colimitPresentation (W : Presheaf V A) :
    ∃ c : Cocone W.toEnrichedFunctor (kernelDiagram j) (P.monad.functor.obj W),
      IsColimit c ∧ ∀ a b : A,
        uncurry (leg c (op b) ≫ proj ((kernelDiagram j).obj b).toEnrichedFunctor
          (P.monad.functor.obj W).toEnrichedFunctor (op a)) =
        (β_ (j.obj a ⟶[V] j.obj b) (W.toEnrichedFunctor.obj (op b))).hom ≫ P.inclusion W a b := by
  let H := kernelDiagram j
  let W' := W.toEnrichedFunctor
  let X := StrictEnrichedFunctor.of (colimitFunctor W' H)
  let Y := P.monad.functor.obj W
  let e : X = Y := congrArg StrictEnrichedFunctor.of (monadObj_eq_colimit j P W).symm
  let c := pointwiseCocone W' H
  have hc : IsColimit c := EnrichedPointwise.isColimit_pointwiseCocone W' H
  have castColimit {X Y : Presheaf V A} (e : X = Y) (c : Cocone W' H X)
      (hc : IsColimit c) : IsColimit (e ▸ c : Cocone W' H Y) := by
    subst Y
    exact hc
  let cY : Cocone W' H Y := e ▸ (show Cocone W' H X from c)
  refine ⟨cY, castColimit e c hc, fun a b ↦ ?_⟩
  dsimp only [cY]
  rw [cocone_proj_transport e c]
  change uncurry (leg c (op b) ≫ NaturalHom.π _ _ (op a)) ≫ _ = _
  rw [EnrichedPointwise.pointwiseCocone_leg]
  change uncurry (EnrichedPointwise.colimitLeg W' H (op b) ≫
    NaturalHom.π (H.obj b).toEnrichedFunctor (colimitFunctor W' H) (op a)) ≫ _ = _
  rw [EnrichedPointwise.colimitLeg_π W' H (op b) (op a)]
  simp only [localColimitLeg, MonoidalClosed.uncurry_curry, Category.assoc]
  unfold Presentation.inclusion
  let t := (β_ (j.obj a ⟶[V] j.obj b) (W'.obj (op b))).hom
  have hι := kernel_coend_ι W' (kernelColumn_eq j a) b
  rw [eqToHom_refl, Category.id_comp] at hι
  have hgoal :
      ι W' (column H (op a)) b ≫
          eqToHom (congrArg (fun L : Presheaf V A ↦ L.toEnrichedFunctor.obj (op a)) e) =
        ι W' (EnrichedChangeOfIndexSpec.kernel j (j.obj a)) b ≫
          eqToHom (P.obj_eq W a).symm := by
    rw [← hι, Category.assoc, eqToHom_trans]
  exact congrArg (t ≫ ·) hgoal

private theorem restrictionFunctor_eq :
    P.right.functor = EnrichedChangeOfIndex.restrictionFunctor j := by
  let F := P.right.functor
  let G := EnrichedChangeOfIndex.restrictionFunctor j
  have h : ∀ M, F.obj M = G.obj M :=
    fun M ↦ congrArg StrictEnrichedFunctor.of (P.right.obj_eq M)
  refine EnrichedFunctor.ext V h ?_
  intro M N
  apply NaturalHom.hom_ext
  intro a
  have he := P.right.map_proj M N a.unop
  have hg := EnrichedPointwise.restriction_map_π (opposite j) M N a
  have transport {X Y X' Y' : Presheaf V A} (eX : X = X') (eY : Y = Y')
      {Z : V} (f : Z ⟶ X ⟶[V] Y) :
      HEq ((f ≫ eqToHom (congrArg₂ (fun x y : Presheaf V A ↦ x ⟶[V] y) eX eY)) ≫
        NaturalHom.π X'.toEnrichedFunctor Y'.toEnrichedFunctor a)
        (f ≫ NaturalHom.π X.toEnrichedFunctor Y.toEnrichedFunctor a) := by
    subst X' Y'
    simp
  exact eq_of_heq ((transport (h M) (h N) (F.map M N)).trans
    (he.trans (heq_of_eq hg.symm)))

end Kernel


section Preservation

open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private oppositeIso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

variable {C C' : Type*} [EnrichedCategory V C] [EnrichedCategory V C']

private theorem mapCocone_comp_isColimit {F : EnrichedFunctor V K C}
    {G : EnrichedFunctor V C C'} {W : EnrichedFunctor V Jᵒᵖ V}
    {H : EnrichedFunctor V J K} {x : K} (c : Cocone W H x) :
    IsColimit (mapCocone (F.comp V G) c) ↔ IsColimit (mapCocone G (mapCocone F c)) := by
  have e : (H.comp V F).comp V G = H.comp V (F.comp V G) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro a b
    simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, Category.assoc]
    rfl
  have hleg (a : Jᵒᵖ) : HEq (leg (mapCocone (F.comp V G) c) a)
      (leg (mapCocone G (mapCocone F c)) a) := by
    rw [mapCocone_leg, mapCocone_leg, mapCocone_leg]
    exact heq_of_eq (Category.assoc _ _ _).symm
  exact ⟨isUniversal_of_diagram_eq (congrArg opposite e.symm) _ _ hleg,
    isUniversal_of_diagram_eq (congrArg opposite e) _ _ (fun a ↦ (hleg a).symm)⟩

private theorem mapCocone_isColimit_of_iso {D : Type*} [Category D] [EnrichedOrdinaryCategory V D]
    {F G : EnrichedFunctor V K D} (e : StrictNatIso F G)
    {W : EnrichedFunctor V Jᵒᵖ V} {H : EnrichedFunctor V J K} {x : K}
    (c : Cocone W H x) (hc : IsColimit (mapCocone F c)) :
    IsColimit (mapCocone G c) := by
  let v (x : K) := e.forget.app (ForgetEnrichment.of V x)
  let u (x : K) : G.obj x ≅ F.obj x :=
    (ForgetEnrichment.equivFunctor V D).mapIso (v x).symm
  have hu (x : K) : eHomEquiv V (u x).hom = e.inv.app x := by
    change eHomEquiv V (X := G.obj x) (Y := F.obj x) ((eHomEquiv V).symm
      (ForgetEnrichment.homTo V (appHom e.inv x))) = _
    rw [Equiv.apply_symm_apply]
    exact ForgetEnrichment.homTo_homOf V _
  have hn : StrictNaturality (H.comp V G) (H.comp V F)
      (fun a ↦ eHomEquiv V (u (H.obj a)).hom) := by
    intro a b
    change (H.map a b ≫ G.map _ _) ≫ enrichedPostcomp _ (eHomEquiv V (u (H.obj b)).hom) =
      (H.map a b ≫ F.map _ _) ≫ enrichedPrecomp (eHomEquiv V (u (H.obj a)).hom) _
    rw [hu, hu, Category.assoc, Category.assoc]
    exact congrArg (H.map a b ≫ ·) (e.inv.naturality (H.obj a) (H.obj b))
  let s := oppositeIso (F := H.comp V G) (G := H.comp V F) (fun a ↦ u (H.obj a)) hn
  have hs (a : Jᵒᵖ) : s.hom.app a = e.inv.app (H.obj a.unop) := hu _
  let c' := changeDiagram (mapCocone F c) s.hom
  let c'' := changeVertex c' (v x).hom
  have hc'' := isUniversal_changeVertex c' (v x) (isUniversal_changeDiagram _ s hc)
  have h : c'' = mapCocone G c := by
    apply family_ext
    intro a
    change leg (changeVertex (changeDiagram (mapCocone F c) s.hom) (v x).hom) a =
      leg (mapCocone G c) a
    rw [changeVertex_leg, changeDiagram_leg, mapCocone_leg, mapCocone_leg, hs]
    let y := H.obj a.unop
    let i := appHom e.inv y
    let f := appHom e.hom y
    let g := appHom e.hom x
    change ((leg c a ≫ F.map y x) ≫ eHomWhiskerRight V i (ForgetEnrichment.of V (F.obj x))) ≫
        eHomWhiskerLeft V (ForgetEnrichment.of V (G.obj y)) g = leg c a ≫ G.map y x
    simp only [Category.assoc]
    rw [← eHom_whisker_exchange, ← Category.assoc (F.map y x)]
    have hh := e.hom.naturality y x
    change F.map y x ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj y)) g =
      G.map y x ≫ eHomWhiskerRight V f (ForgetEnrichment.of V (G.obj x)) at hh
    rw [hh, Category.assoc, ← eHomWhiskerRight_comp]
    have hi : i ≫ f = 𝟙 _ := (v y).inv_hom_id
    rw [hi, eHomWhiskerRight_id]
    exact congrArg (leg c a ≫ ·) (Category.comp_id (G.map y x))
  exact h ▸ hc''

end Preservation

section Construction

open EnrichedTheorySpec (Lawvere)
open EnrichedAdjunction
open EnrichedMonadRestrictionSpec
open EnrichedPresheafMonadSpec (Presentation)

private theorem presheafMonad_preservesColimits
    {B : Type i} [EnrichedCategory V B] {j : EnrichedFunctor V A B}
    (P : Presentation NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations j)
    (W : EnrichedFunctor V Jᵒᵖ V) :
    PreservesColimitsOfWeight P.monad.functor W := by
  intro H
  apply (preservesColimit_iff _ W H).2
  intro x c hc
  rw [P.functor_eq]
  apply (mapCocone_comp_isColimit c).2
  have hm := (preservesColimit_iff P.left W H).1 (EnrichedAdjunction.preservesColimits P.adjunction W H) x c hc
  have hR : PreservesColimit P.right.functor W (H.comp V P.left) := by
    rw [restrictionFunctor_eq j P]
    exact EnrichedPointwise.restriction_preservesColimit (opposite j) (H.comp V P.left) W
  exact (preservesColimit_iff _ W _).1 hR (P.left.obj x) _ hm

private theorem lift_accessible
    {B : Type i} [EnrichedCategory V B] {j : EnrichedFunctor V A B}
    (P : Presentation NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations j)
    {N : EnrichedFunctor V K (Presheaf V A)}
    (hF : EnrichedFullyFaithful N) (hN : WeightClass.Accessible Φ N)
    (L : Lift N P.monad) :
    WeightClass.Accessible Φ L.monad.functor := by
  intro I _ W hW H
  apply (preservesColimit_iff _ _ _).2
  intro x c hc
  apply reflectsColimit N hF
  apply (mapCocone_comp_isColimit _).1
  let e := L.comparison
  apply mapCocone_isColimit_of_iso (⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩ :
    StrictNatIso (N.comp V P.monad.functor) (L.monad.functor.comp V N))
  apply (mapCocone_comp_isColimit _).2
  have hn := (preservesColimit_iff N W H).1 (hN W hW H) x c hc
  exact (preservesColimit_iff _ W _).1 (presheafMonad_preservesColimits P W _) _ _ hn

private theorem image_iff
    {N : EnrichedFunctor V K (Presheaf V A)} {W : Presheaf V A} :
    InImage N W ↔ ∃ x : K, Nonempty (W ≅ N.obj x) := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨x, ⟨((ForgetEnrichment.equivFunctor V (Presheaf V A)).mapIso e).symm⟩⟩
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨x, ⟨((ForgetEnrichment.equivInverse V (Presheaf V A)).mapIso e).symm⟩⟩

/-- The colimit of restricted representables stays in the weighted nerve
image, giving a compatible accessible restriction of the coend monad. -/
theorem smallTheoryMonad : SmallTheoryMonad.{w,v,i,u} := by
  intro V _ _ _ A _ K _ Φ incl opsA hsmall hsat hax hK hA
  cases ops_unique opsA
  obtain ⟨N, hNact, _, hff, hNacc, hNim, hNW⟩ :=
    WeightedArityNerve.weightedNerve Φ NaturalHom.pointwiseOperations incl
      hsmall hsat hax hK hA
  have him (F : Presheaf V A) := image_iff (N := N) (W := F) |>.trans (hNim F)
  refine ⟨N, hNact, hff, hNacc, him, ?_⟩
  intro E opsB
  cases ops_unique opsB
  let j := arity E
  obtain ⟨P, hP⟩ := EnrichedPresheafMonad.construction
    NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations j
  have hj : WeightClass.Cocontinuous Φ j :=
    (TopicsUA.dualArity_preserves Φ E.obj).mp E.property
  have hk (b : A) : WeightClass.Continuous Φ (kernelPresheaf E b) :=
    WeightedArityNerve.nerveContinuity Φ j hj (j.obj b)
  have hSN (x : K) : InImage N (P.monad.functor.obj (N.obj x)) := by
    apply (him _).2
    have hw := (hNW x).1
    rw [← hNact.1 x] at hw
    rw [monadObj_eq_colimit j P]
    intro I _ U hU
    exact colimitFunctor_continuous _ (kernelDiagram j) hw hk U hU
  have hstable : Stable N P.monad := by
    rintro W ⟨x, ⟨e⟩⟩
    obtain ⟨y, ⟨f⟩⟩ := hSN x
    exact ⟨y, ⟨f ≪≫ P.monad.functor.forget.mapIso e⟩⟩
  let L := EnrichedMonadRestriction.ofStable hff hstable
  refine ⟨{
    presheaf := P
    formulas := hP
    kernel := kernelDiagram j
    kernelAction := ⟨fun _ ↦ rfl, fun b c a ↦ ?_⟩
    continuous := hk
    colimits := fun W ↦ ?_
    lift := L
    accessible := lift_accessible P hff hNacc L }⟩
  · apply heq_of_eq
    change (j.map b c ≫ (WeightedArityNerve.nerve j).map (j.obj b) (j.obj c)) ≫
      NaturalHom.π (kernelPresheaf E b) (kernelPresheaf E c) a = _
    rw [Category.assoc]
    exact congrArg (j.map b c ≫ ·)
      (sectionsFunctor_map_π (opposite j) (j.obj b) (j.obj c) a)
  · obtain ⟨c, hc, hf⟩ := colimitPresentation j P W
    exact ⟨c, hc, fun a b ↦ heq_of_eq (hf a b)⟩

end Construction


section ConcreteModels

open EnrichedTheorySpec
open private equivalenceOfFullyFaithful from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

local instance : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V

variable (E : Lawvere (A := A) Φ) (N : EnrichedFunctor V K (Presheaf V A))

private abbrev ordinaryNerve : ForgetEnrichment V K ⥤ Presheaf V A :=
  N.forget ⋙ ForgetEnrichment.equivFunctor V (Presheaf V A)

private theorem ordinaryNerve_spec : IsOrdinaryNerve N (ordinaryNerve N) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro X Y f a
  apply heq_of_eq
  have h := NaturalHom.strictEquiv_π ((ordinaryNerve N).map f) a
  change eHomEquiv V ((ordinaryNerve N).map f) ≫ NaturalHom.π _ _ a = _ at h
  have hn : eHomEquiv V ((ordinaryNerve N).map f) = ForgetEnrichment.homTo V f ≫ N.map X Y := by
    change eHomEquiv V ((eHomEquiv V).symm (ForgetEnrichment.homTo V (N.forget.map f))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hn, Category.assoc] at h
  exact h.symm

private def nerveHomAction : HomAction (V := V) (ordinaryNerve N) where
  map X Y := N.map (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)
  map_id X := N.map_id (ForgetEnrichment.to V X)
  map_comp X Y Z := N.map_comp (ForgetEnrichment.to V X)
    (ForgetEnrichment.to V Y) (ForgetEnrichment.to V Z)
  map_unit f := by
    change _ = eHomEquiv V ((eHomEquiv V).symm (ForgetEnrichment.homTo V (N.forget.map f)))
    rw [Equiv.apply_symm_apply]
    rfl

private abbrev concreteEnrichment : EnrichedOrdinaryCategory V (Concrete E (ordinaryNerve N)) := by
  letI := EnrichedConcrete.ordinaryEnrichment (modelRestrictionAction E) (nerveHomAction N)
  exact inferInstanceAs (EnrichedOrdinaryCategory V (ObjectProperty.FullSubcategory _))

local instance : EnrichedOrdinaryCategory V (Concrete E (ordinaryNerve N)) :=
  concreteEnrichment E N

local notation "CM" => Concrete E (ordinaryNerve N)
local notation "modelAction" => modelRestrictionAction E
local notation "nerveAction" => nerveHomAction N
local notation "p₁" => concreteModelProjection modelAction nerveAction
local notation "p₂" => concreteCarrierProjection modelAction nerveAction

private def concreteModelProjectionFunctor : EnrichedFunctor V CM (Model E) where
  obj M := M.obj.left
  map M P := p₁ M.obj P.obj
  map_id M := EnrichedConcrete.id_model _ _ M.obj
  map_comp M P Q := EnrichedConcrete.comp_model _ _ M.obj P.obj Q.obj

private theorem concreteModelProjection_fullyFaithful (hN : EnrichedFullyFaithful N) :
    EnrichedFullyFaithful (concreteModelProjectionFunctor E N) := by
  intro X Y
  haveI : IsIso X.obj.hom := X.property
  haveI : IsIso ((nerveAction).map X.obj.right Y.obj.right) :=
    hN (ForgetEnrichment.to V X.obj.right) (ForgetEnrichment.to V Y.obj.right)
  let b := (modelAction).map X.obj.left Y.obj.left ≫
    eHomWhiskerLeft V _ Y.obj.hom ≫ eHomWhiskerRight V (inv X.obj.hom) _ ≫
      inv ((nerveAction).map X.obj.right Y.obj.right)
  have hb : (modelAction).map X.obj.left Y.obj.left ≫ eHomWhiskerLeft V _ Y.obj.hom =
      b ≫ (nerveAction).map X.obj.right Y.obj.right ≫ eHomWhiskerRight V X.obj.hom _ := by
    simp only [b, Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id, Category.comp_id]
  let q : (X.obj.left ⟶[V] Y.obj.left) ⟶ concreteHom modelAction nerveAction X.obj Y.obj :=
    EnrichedConcrete.lift modelAction nerveAction (𝟙 _) b (by simpa only [Category.id_comp] using hb)
  have hq₁ : q ≫ p₁ X.obj Y.obj = 𝟙 _ := EnrichedConcrete.lift_model _ _ _ _ _
  have hq₂ : q ≫ p₂ X.obj Y.obj = b := EnrichedConcrete.lift_carrier _ _ _ _ _
  change IsIso (p₁ X.obj Y.obj)
  refine ⟨⟨q, ?_, hq₁⟩⟩
  apply EnrichedConcrete.hom_ext modelAction nerveAction
  · simp only [Category.assoc, hq₁, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hq₂, Category.id_comp]
    haveI : IsIso (eHomWhiskerRight V X.obj.hom ((ordinaryNerve N).obj Y.obj.right)) := by
      change IsIso (((eHomFunctor V (Presheaf V A)).map X.obj.hom.op).app
        ((ordinaryNerve N).obj Y.obj.right))
      infer_instance
    apply (cancel_mono ((nerveAction).map X.obj.right Y.obj.right ≫
      eHomWhiskerRight V X.obj.hom ((ordinaryNerve N).obj Y.obj.right))).mp
    rw [Category.assoc, ← hb]
    exact EnrichedConcrete.condition modelAction nerveAction X.obj Y.obj

private def modelProjectionEquivalence (hN : EnrichedFullyFaithful N)
    (hIm : ∀ W : Presheaf V A, InImage N W ↔ WeightClass.Continuous Φ W.toEnrichedFunctor) :
    EnrichedEquivalence V CM (Model E) := by
  have hM (M : Model E) : ∃ X : K, Nonempty ((restriction E).obj M ≅ (ordinaryNerve N).obj
      (ForgetEnrichment.of V X)) :=
    (image_iff (N := N) (W := (restriction E).obj M)).1
      ((hIm ((restriction E).obj M)).2 M.property)
  let k (M : Model E) : CM :=
    let e := Classical.choice (hM M).choose_spec
    ⟨⟨M, ForgetEnrichment.of V (hM M).choose, e.hom⟩, inferInstance⟩
  refine equivalenceOfFullyFaithful (concreteModelProjectionFunctor E N)
    (concreteModelProjection_fullyFaithful E N hN) k fun M ↦ ?_
  exact Iso.refl _

end ConcreteModels


section Triangle

open EnrichedTheorySpec
open EnrichedMonadSpec (MonadData HomData AlgebraData)
open EnrichedMonadRestrictionSpec (IsInduced)
open EnrichedMonadRestriction (compareObj)
open EnrichedAlgebra (restrictObj)
open private comparisonAt from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
open private algebra_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

/-- Opposing a commuting theory triangle still gives a commuting triangle
on the original arity labels. -/
theorem covariantTriangle_commutes {E F : Lawvere (A := A) Φ} (t : E ⟶ F) :
    (arity E).comp V (WeightedTheoryToMonadSpec.covariantTriangle t) = arity F := by
  have h (H : EnrichedFunctor V Aᵒᵖ E.L) :
      onOriginalSource (opposite (H.comp V (triangleFunctor t))) =
        (onOriginalSource (opposite H)).comp V (WeightedTheoryToMonadSpec.covariantTriangle t) := by
    refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
    intro a b
    change (H.map (op b) (op a) ≫ (triangleFunctor t).map _ _) ≫ 𝟙 _ =
      H.map (op b) (op a) ≫ (triangleFunctor t).map _ _
    exact Category.comp_id _
  exact (h E.lawvereArity).symm.trans
    (congrArg (fun H : EnrichedFunctor V Aᵒᵖ F.L ↦ onOriginalSource (opposite H))
      t.hom.commutes)

/-- Transporting an algebra to the presheaf monad commutes with restriction
along a compatible lifted monad map. -/
theorem compareObj_restrict
    {C : Type*} [EnrichedCategory V C]
    {N : EnrichedFunctor V K C} {S T : MonadData V C}
    (L : Lift N S) (M : Lift N T) (p : HomData S T)
    (q : HomData L.monad M.monad) (h : IsInduced L M p q) (X : AlgebraData M.monad) :
    compareObj L (restrictObj q X) = restrictObj p (compareObj M X) := by
  refine algebra_ext (X := compareObj L (restrictObj q X))
    (Y := restrictObj p (compareObj M X)) rfl (heq_of_eq ?_)
  let κ := comparisonAt L.comparison X.carrier
  let ν := comparisonAt M.comparison X.carrier
  let pX := appHom p.toStrictNatTrans (N.obj X.carrier)
  let qX := appHom q.toStrictNatTrans X.carrier
  have hp : κ.inv ≫ N.forget.map qX = pX ≫ ν.inv := by
    apply (cancel_mono ν.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hh : N.forget.map qX ≫ ν.hom = κ.hom ≫ pX := h X.carrier
    rw [hh, Iso.inv_hom_id_assoc]
  change κ.inv ≫ N.forget.map (qX ≫ X.action) = pX ≫ ν.inv ≫ N.forget.map X.action
  rw [Functor.map_comp, ← Category.assoc, hp, Category.assoc]

end Triangle


section Recovery

open EnrichedTheorySpec
open EnrichedMonadSpec (AlgebraData)
open EnrichedPresheafMonadSpec (component)
open private recover compareObj compare_recover compare_action_heq summand_congr
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

private theorem arityBijective (E : Lawvere (A := A) Φ) : Function.Bijective (arity E).obj := by
  have h (a : A) : (arity E).obj a = op (op (⟨a⟩ : Label A)) :=
    congrArg op (E.obj.onLabels (op a))
  constructor
  · intro a b e
    have he := (h a).symm.trans (e.trans (h b))
    exact congrArg (fun d : (Label A)ᵒᵖᵒᵖ ↦ d.unop.unop.arity) he
  · intro b
    exact ⟨b.unop.unop.arity, h b.unop.unop.arity⟩

variable (E : Lawvere (A := A) Φ) (N : EnrichedFunctor V K (Presheaf V A))
  (T : Realization E NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations N)

private abbrev presheafAsModelFunctor (M : Presheaf V E.Lᵒᵖ) : EnrichedFunctor V E.L V :=
  onOriginalSource M.toEnrichedFunctor

private theorem modelRestriction_formula (M : Presheaf V E.Lᵒᵖ) :
    ((EnrichedTheorySpec.precompose E.lawvereArity).obj
      (StrictEnrichedFunctor.of (presheafAsModelFunctor E M))).toEnrichedFunctor =
      EnrichedChangeOfIndexSpec.restrict (arity E) M.toEnrichedFunctor := by
  rfl

private abbrev recoveredPresheaf (X : AlgebraData T.lift.monad) : Presheaf V E.Lᵒᵖ :=
  StrictEnrichedFunctor.of
    (recover T.presheaf T.formulas (arityBijective E)
      (EnrichedMonadRestriction.compareObj T.lift X))

private theorem recoveredAlgebra (X : AlgebraData T.lift.monad) :
    compareObj T.presheaf (recoveredPresheaf E N T X) =
      EnrichedMonadRestriction.compareObj T.lift X :=
  compare_recover T.presheaf T.formulas (arityBijective E) _

private def recoveredModel
    (hIm : ∀ W : Presheaf V A, InImage N W ↔ WeightClass.Continuous Φ W.toEnrichedFunctor)
    (X : AlgebraData T.lift.monad) : Model E := by
  let M := recoveredPresheaf E N T X
  have h : T.presheaf.right.functor.obj M = N.obj X.carrier :=
    congrArg AlgebraData.carrier (recoveredAlgebra E N T X)
  refine ⟨StrictEnrichedFunctor.of (presheafAsModelFunctor E M), ?_⟩
  change WeightClass.Continuous Φ (((EnrichedTheorySpec.precompose E.lawvereArity).obj
    (StrictEnrichedFunctor.of (presheafAsModelFunctor E M))).toEnrichedFunctor)
  rw [modelRestriction_formula, ← T.presheaf.right.obj_eq M, h]
  exact (hIm _).1 (EnrichedMonadRestriction.inImage_obj N X.carrier)

private theorem recoveredModelRestriction
    (hIm : ∀ W : Presheaf V A, InImage N W ↔ WeightClass.Continuous Φ W.toEnrichedFunctor)
    (X : AlgebraData T.lift.monad) :
    (restriction E).obj (recoveredModel E N T hIm X) = N.obj X.carrier := by
  let M := recoveredPresheaf E N T X
  calc
    _ = T.presheaf.right.functor.obj M :=
      congrArg StrictEnrichedFunctor.of
        ((modelRestriction_formula E M).trans (T.presheaf.right.obj_eq M).symm)
    _ = _ := congrArg AlgebraData.carrier (recoveredAlgebra E N T X)

private def concreteOfAlgebra
    (hIm : ∀ W : Presheaf V A, InImage N W ↔ WeightClass.Continuous Φ W.toEnrichedFunctor)
    (X : AlgebraData T.lift.monad) : Concrete E (ordinaryNerve N) :=
  ⟨⟨recoveredModel E N T hIm X, ForgetEnrichment.of V X.carrier,
    eqToHom (recoveredModelRestriction E N T hIm X)⟩, inferInstance⟩

private theorem uncurry_eqToHom_app {W U : Presheaf V A} (h : W = U) (d : Aᵒᵖ) :
    MonoidalClosed.uncurry' ((eqToHom h).app d) =
      eqToHom (congrArg (fun P : Presheaf V A ↦ P.toEnrichedFunctor.obj d) h) := by
  subst U
  change MonoidalClosed.uncurry' (eId V (W.toEnrichedFunctor.obj d)) = 𝟙 _
  exact (congrArg MonoidalClosed.uncurry' (MonoidalClosed.curry'_id _)).symm.trans
    (MonoidalClosed.uncurry'_curry' _)

private theorem concreteOfAlgebra_action
    (hIm : ∀ W : Presheaf V A, InImage N W ↔ WeightClass.Continuous Φ W.toEnrichedFunctor)
    (X : AlgebraData T.lift.monad) :
    ModelActionComparison T X (concreteOfAlgebra E N T hIm X).obj.left
      (concreteOfAlgebra E N T hIm X).obj.hom := by
  intro a b
  change _ ≫ T.presheaf.inclusion (N.obj X.carrier) a b ≫
    component _ (EnrichedMonadRestriction.compareObj T.lift X).action a =
      _ ≫ _
  have h := (summand_congr T.presheaf (recoveredAlgebra E N T X) a b).symm.trans
    (compare_action_heq T.presheaf T.formulas (recoveredPresheaf E N T X) a b)
  let p := recoveredModelRestriction E N T hIm X
  change MonoidalClosed.uncurry' ((eqToHom p).app (op b)) ▷ _ ≫ _ =
    _ ≫ MonoidalClosed.uncurry' ((eqToHom p).app (op a))
  rw [uncurry_eqToHom_app, uncurry_eqToHom_app]
  let H := (arity E).obj a ⟶[V] (arity E).obj b
  let e₁ := congrArg (fun W : Presheaf V A ↦ W.toEnrichedFunctor.obj (op b)) p
  let e₂ := congrArg (fun W : Presheaf V A ↦ W.toEnrichedFunctor.obj (op a)) p
  have he {P Q : V} (p : P = Q) :
      eqToHom p ▷ H = eqToHom (congrArg (fun Z : V ↦ Z ⊗ H) p) := by
    subst Q
    simp
  rw [he e₁]
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans
    (h.trans (comp_eqToHom_heq _ e₂).symm))

end Recovery


section RecoveryFunctor

open EnrichedTheorySpec (Lawvere)
open EnrichedMonadSpec (AlgebraData AlgebraOperations)
open EnrichedPresheafMonadSpec (includeFull)
open EnrichedMonadRestrictionSpec (AlgebraImage)
open private imageEnrichment compareMap_proj from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
open private comparisonFunctor compareMap_isIso presheafCompareMap_proj
  liftAlongEquality liftAlongEquality_map liftAlongEquality_fullyFaithful proj_congr
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

variable (E : Lawvere (A := A) Φ) (N : EnrichedFunctor V K (Presheaf V A))
  (T : Realization E NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations N)
  (hN : EnrichedFullyFaithful N)

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

local notation "opsK" => EnrichedAlgebra.operations T.lift.monad
local notation "opsA" => EnrichedAlgebra.operations T.presheaf.monad
local instance : EnrichedCategory V (AlgebraImage N T.presheaf.monad) :=
  imageEnrichment (EnrichedAlgebra.operations T.presheaf.monad)

private abbrev toPresheafAlgebra :
    EnrichedFunctor V (AlgebraData T.lift.monad) (AlgebraData T.presheaf.monad) :=
  (EnrichedMonadRestriction.compare T.lift hN opsK opsA).comp V
    (includeFull (fun Y : AlgebraData T.presheaf.monad ↦ InImage N Y.carrier))

private theorem toPresheafAlgebra_fullyFaithful :
    EnrichedFullyFaithful (toPresheafAlgebra E N T hN) := by
  intro X Y
  let c := EnrichedMonadRestriction.compare T.lift hN opsK opsA
  haveI := EnrichedMonadRestriction.compare_fullyFaithful T.lift hN opsK opsA X Y
  change IsIso (c.map X Y ≫ 𝟙 _)
  rw [Category.comp_id]
  infer_instance

private abbrev fromTheoryPresheaf :
    EnrichedFunctor V (Presheaf V E.Lᵒᵖ) (AlgebraData T.presheaf.monad) :=
  comparisonFunctor T.presheaf T.formulas (arityBijective E) opsA

private theorem fromTheoryPresheaf_fullyFaithful :
    EnrichedFullyFaithful (fromTheoryPresheaf E N T) := fun M P ↦
  compareMap_isIso T.presheaf T.formulas (arityBijective E) M P

private def recoveredPresheafFunctor :
    EnrichedFunctor V (AlgebraData T.lift.monad) (Presheaf V E.Lᵒᵖ) :=
  liftAlongEquality (fromTheoryPresheaf_fullyFaithful E N T)
    (toPresheafAlgebra E N T hN) (recoveredPresheaf E N T) (recoveredAlgebra E N T)

private theorem recoveredPresheafFunctor_fullyFaithful :
    EnrichedFullyFaithful (recoveredPresheafFunctor E N T hN) :=
  liftAlongEquality_fullyFaithful (fromTheoryPresheaf_fullyFaithful E N T)
    (toPresheafAlgebra E N T hN) (recoveredPresheaf E N T)
    (recoveredAlgebra E N T) (toPresheafAlgebra_fullyFaithful E N T hN)

private theorem recoveredPresheafFunctor_restrict_map (X Y : AlgebraData T.lift.monad) :
    let G := recoveredPresheafFunctor E N T hN
    HEq (G.map X Y ≫ T.presheaf.right.functor.map (G.obj X) (G.obj Y))
      (EnrichedMonadSpec.proj X Y ≫ N.map X.carrier Y.carrier) := by
  let G := recoveredPresheafFunctor E N T hN
  let C := toPresheafAlgebra E N T hN
  let B := fromTheoryPresheaf E N T
  let hx : B.obj (G.obj X) = C.obj X := recoveredAlgebra E N T X
  let hy : B.obj (G.obj Y) = C.obj Y := recoveredAlgebra E N T Y
  let h := congrArg₂ (fun X Y : AlgebraData T.presheaf.monad ↦ X ⟶[V] Y) hx hy
  have hm : G.map X Y ≫ B.map (G.obj X) (G.obj Y) ≫ eqToHom h = C.map X Y :=
    liftAlongEquality_map (fromTheoryPresheaf_fullyFaithful E N T)
      C (recoveredPresheaf E N T) (recoveredAlgebra E N T) X Y
  have hm' : HEq (G.map X Y ≫ B.map (G.obj X) (G.obj Y)) (C.map X Y) := by
    rw [← Category.assoc] at hm
    exact (comp_eqToHom_heq _ h).symm.trans (heq_of_eq hm)
  have hp := heq_comp (C := V) rfl h
    (congrArg₂ (fun u v : AlgebraData T.presheaf.monad ↦ u.carrier ⟶[V] v.carrier) hx hy)
    hm' (proj_congr hx hy)
  have hb : B.map (G.obj X) (G.obj Y) ≫
      EnrichedMonadSpec.proj (B.obj (G.obj X)) (B.obj (G.obj Y)) =
      T.presheaf.right.functor.map (G.obj X) (G.obj Y) :=
    presheafCompareMap_proj T.presheaf T.formulas (arityBijective E) (G.obj X) (G.obj Y)
  rw [Category.assoc, hb] at hp
  rw [show C.map X Y ≫ EnrichedMonadSpec.proj (C.obj X) (C.obj Y) =
      EnrichedMonadSpec.proj X Y ≫ N.map X.carrier Y.carrier by
    change (_ ≫ 𝟙 _) ≫ _ = _
    rw [Category.comp_id]
    exact compareMap_proj T.lift hN X Y] at hp
  exact hp

end RecoveryFunctor


section ModelMaps

open EnrichedTheorySpec
open EnrichedMonadSpec (AlgebraData)
open EnrichedNaturalHomSpec (homObj IsNatural)
open private precompositionMap_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions

local instance : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V

variable (E : Lawvere (A := A) Φ) (N : EnrichedFunctor V K (Presheaf V A))
  (T : Realization E NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations N)
  (hN : EnrichedFullyFaithful N)
  (hIm : ∀ W : Presheaf V A, InImage N W ↔ WeightClass.Continuous Φ W.toEnrichedFunctor)

local instance : EnrichedOrdinaryCategory V (Concrete E (ordinaryNerve N)) :=
  concreteEnrichment E N

local notation "CM" => Concrete E (ordinaryNerve N)
local notation "G" => recoveredPresheafFunctor E N T hN
local notation "k" => concreteOfAlgebra E N T hIm
local notation "f" => modelRestrictionAction E
local notation "n" => nerveHomAction N
local notation "p₁" => concreteModelProjection f n
local notation "p₂" => concreteCarrierProjection f n

private def relabelHom (M Q : Presheaf V E.Lᵒᵖ) :
    (M ⟶[V] Q) ⟶ homObj (presheafAsModelFunctor E M) (presheafAsModelFunctor E Q) :=
  NaturalHom.lift (fun d ↦ NaturalHom.π M.toEnrichedFunctor Q.toEnrichedFunctor (op (op d)))
    (fun d e ↦ NaturalHom.naturality M.toEnrichedFunctor Q.toEnrichedFunctor
      (op (op d)) (op (op e)))

private theorem relabelHom_π (M Q : Presheaf V E.Lᵒᵖ) (d : E.L) :
    relabelHom E M Q ≫ NaturalHom.π (presheafAsModelFunctor E M) (presheafAsModelFunctor E Q) d =
      NaturalHom.π M.toEnrichedFunctor Q.toEnrichedFunctor (op (op d)) :=
  NaturalHom.lift_π _ _ _

private theorem relabelHom_isIso (M Q : Presheaf V E.Lᵒᵖ) : IsIso (relabelHom E M Q) := by
  let h := relabelHom E M Q
  let b := fun d : E.Lᵒᵖᵒᵖ ↦ NaturalHom.π
    (presheafAsModelFunctor E M) (presheafAsModelFunctor E Q) d.unop.unop
  have hn : IsNatural M.toEnrichedFunctor Q.toEnrichedFunctor b := by
    intro x y
    exact NaturalHom.naturality (presheafAsModelFunctor E M) (presheafAsModelFunctor E Q)
      x.unop.unop y.unop.unop
  let g := NaturalHom.lift b hn
  refine ⟨⟨g, ?_, ?_⟩⟩ <;> apply NaturalHom.hom_ext <;> intro d
  · simp only [Category.assoc, g, NaturalHom.lift_π, Category.id_comp]
    exact relabelHom_π E M Q d.unop.unop
  · have hπ := relabelHom_π E M Q d
    change (g ≫ h) ≫ NaturalHom.π _ _ d = _
    rw [Category.assoc, hπ, NaturalHom.lift_π, Category.id_comp]

private theorem modelRestrictionAction_π (M Q : Model E) (a : Aᵒᵖ) :
    (f).map M Q ≫
      NaturalHom.π ((restriction E).obj M).toEnrichedFunctor ((restriction E).obj Q).toEnrichedFunctor a =
      NaturalHom.π (modelFunctor M) (modelFunctor Q) (E.lawvereArity.obj a) :=
  precompositionMap_π E.lawvereArity M.obj Q.obj a

private theorem relabelHom_restrict (X Y : AlgebraData T.lift.monad) :
    HEq (relabelHom E (recoveredPresheaf E N T X) (recoveredPresheaf E N T Y) ≫
      (f).map (recoveredModel E N T hIm X) (recoveredModel E N T hIm Y))
      (T.presheaf.right.functor.map (recoveredPresheaf E N T X) (recoveredPresheaf E N T Y)) := by
  let M := recoveredPresheaf E N T X
  let Q := recoveredPresheaf E N T Y
  let x := recoveredModel E N T hIm X
  let y := recoveredModel E N T hIm Y
  let F := ((restriction E).obj x).toEnrichedFunctor
  let H := ((restriction E).obj y).toEnrichedFunctor
  let F' := (T.presheaf.right.functor.obj M).toEnrichedFunctor
  let H' := (T.presheaf.right.functor.obj Q).toEnrichedFunctor
  let u := relabelHom E M Q ≫ (f).map x y
  let v := T.presheaf.right.functor.map M Q
  have hF : F = F' := (modelRestriction_formula E M).trans (T.presheaf.right.obj_eq M).symm
  have hH : H = H' := (modelRestriction_formula E Q).trans (T.presheaf.right.obj_eq Q).symm
  let e := congrArg₂ (fun x y : EnrichedFunctor V Aᵒᵖ V ↦ homObj x y) hF hH
  change HEq u v
  apply (comp_eqToHom_heq_iff u v e).mp
  apply heq_of_eq
  apply NaturalHom.hom_ext
  intro a
  have hp {F F' H H' : EnrichedFunctor V Aᵒᵖ V} (hF : F = F') (hH : H = H') :
      HEq (eqToHom (congrArg₂ (fun x y : EnrichedFunctor V Aᵒᵖ V ↦ homObj x y) hF hH) ≫
        NaturalHom.π F' H' a) (NaturalHom.π F H a) := by
    subst F' H'
    simp
  have ht := heq_comp (C := V) rfl rfl
    (congrArg₂ (fun x y : EnrichedFunctor V Aᵒᵖ V ↦ (ihom (x.obj a)).obj (y.obj a)) hF.symm hH.symm)
    (HEq.rfl (a := u)) (hp hF hH)
  have hprojection : u ≫ NaturalHom.π F H a =
      NaturalHom.π M.toEnrichedFunctor Q.toEnrichedFunctor (op (op (E.lawvereArity.obj a))) := by
    change (relabelHom E M Q ≫ (f).map x y) ≫ NaturalHom.π F H a = _
    rw [Category.assoc, modelRestrictionAction_π E x y a]
    exact relabelHom_π E M Q (E.lawvereArity.obj a)
  have hr := T.presheaf.right.map_proj M Q a.unop
  exact eq_of_heq ((heq_of_eq (Category.assoc _ _ _)).trans
    (ht.trans ((heq_of_eq hprojection).trans hr.symm)))

private def algebraModelFunctor : EnrichedFunctor V (AlgebraData T.lift.monad) (Model E) where
  obj := recoveredModel E N T hIm
  map X Y := (G).map X Y ≫ relabelHom E ((G).obj X) ((G).obj Y)
  map_id X := by
    apply NaturalHom.hom_ext
    intro d
    let M := (G).obj X
    let Y := recoveredModel E N T hIm X
    change (eId V X ≫ ((G).map X X ≫ relabelHom E M M)) ≫
      NaturalHom.π (presheafAsModelFunctor E M) (presheafAsModelFunctor E M) d =
        eId V Y ≫ NaturalHom.π (modelFunctor Y) (modelFunctor Y) d
    rw [← Category.assoc (eId V X), (G).map_id, Category.assoc, relabelHom_π]
    exact (EnrichedPointwise.eId_π M (op (op d))).trans (NaturalHom.identity_π Y.obj d).symm
  map_comp X Y Z := by
    apply NaturalHom.hom_ext
    intro d
    let M := (G).obj X
    let Q := (G).obj Y
    let R := (G).obj Z
    let x := recoveredModel E N T hIm X
    let y := recoveredModel E N T hIm Y
    let z := recoveredModel E N T hIm Z
    let u := (G).map X Y ≫ relabelHom E M Q
    let v := (G).map Y Z ≫ relabelHom E Q R
    change (eComp V X Y Z ≫ ((G).map X Z ≫ relabelHom E M R)) ≫
      NaturalHom.π (presheafAsModelFunctor E M) (presheafAsModelFunctor E R) d =
        ((u ⊗ₘ v) ≫ eComp V x y z) ≫ NaturalHom.π (modelFunctor x) (modelFunctor z) d
    rw [← Category.assoc (eComp V X Y Z), (G).map_comp]
    simp only [Category.assoc, relabelHom_π]
    rw [EnrichedPointwise.eComp_π]
    have h : eComp V x y z ≫ NaturalHom.π (modelFunctor x) (modelFunctor z) d =
        (NaturalHom.π (modelFunctor x) (modelFunctor y) d ⊗ₘ
          NaturalHom.π (modelFunctor y) (modelFunctor z) d) ≫ eComp V _ _ _ :=
      NaturalHom.compose_π x.obj y.obj z.obj d
    rw [h, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    dsimp only [u, v]
    rw [Category.assoc ((G).map X Y), Category.assoc ((G).map Y Z)]
    change _ = (((G).map X Y ≫
      relabelHom E M Q ≫ NaturalHom.π (presheafAsModelFunctor E M) (presheafAsModelFunctor E Q) d) ⊗ₘ
      ((G).map Y Z ≫
      relabelHom E Q R ≫ NaturalHom.π (presheafAsModelFunctor E Q) (presheafAsModelFunctor E R) d)) ≫ _
    rw [relabelHom_π, relabelHom_π]
    rfl

private theorem algebraModelFunctor_fullyFaithful :
    EnrichedFullyFaithful (algebraModelFunctor E N T hN hIm) := by
  intro X Y
  have := recoveredPresheafFunctor_fullyFaithful E N T hN X Y
  have := relabelHom_isIso E ((G).obj X) ((G).obj Y)
  change IsIso ((G).map X Y ≫ relabelHom E ((G).obj X) ((G).obj Y))
  infer_instance

private theorem compatible_of_heq {C : Type*} [Category C] [EnrichedOrdinaryCategory V C]
    {W : V} {U U' Z Z' : C} (hU : U = U') (hZ : Z = Z')
    {l : W ⟶ (U ⟶[V] Z)} {r : W ⟶ (U' ⟶[V] Z')} (h : HEq l r) :
    l ≫ eHomWhiskerLeft V U (eqToHom hZ) =
      r ≫ eHomWhiskerRight V (eqToHom hU) Z' := by
  subst U' Z'
  rw [eq_of_heq h]
  simp only [eqToHom_refl, eHomWhiskerLeft_id, eHomWhiskerRight_id]

private theorem algebraModel_compatibility (X Y : AlgebraData T.lift.monad) :
    (algebraModelFunctor E N T hN hIm).map X Y ≫ (f).map ((k) X).obj.left ((k) Y).obj.left ≫
      eHomWhiskerLeft V ((restriction E).obj ((k) X).obj.left) ((k) Y).obj.hom =
    EnrichedMonadSpec.proj X Y ≫ (n).map ((k) X).obj.right ((k) Y).obj.right ≫
      eHomWhiskerRight V ((k) X).obj.hom ((ordinaryNerve N).obj ((k) Y).obj.right) := by
  let U := ((restriction E).obj (recoveredModel E N T hIm X))
  let Z := ((restriction E).obj (recoveredModel E N T hIm Y))
  let hU := recoveredModelRestriction E N T hIm X
  let hZ := recoveredModelRestriction E N T hIm Y
  let l := (algebraModelFunctor E N T hN hIm).map X Y ≫ (f).map ((k) X).obj.left ((k) Y).obj.left
  let r := EnrichedMonadSpec.proj X Y ≫ N.map X.carrier Y.carrier
  have h : HEq l r := by
    let M := (G).obj X
    let Q := (G).obj Y
    let h₁ := (modelRestriction_formula E M).trans (T.presheaf.right.obj_eq M).symm
    let h₂ := (modelRestriction_formula E Q).trans (T.presheaf.right.obj_eq Q).symm
    have ht := heq_comp (C := V) rfl rfl
      (congrArg₂ (fun x y ↦ homObj x y) h₁ h₂)
      (HEq.rfl (a := (G).map X Y)) (relabelHom_restrict E N T hIm X Y)
    exact (heq_of_eq (Category.assoc _ _ _)).trans
      (ht.trans (recoveredPresheafFunctor_restrict_map E N T hN X Y))
  have ht := compatible_of_heq (V := V) hU hZ (l := l) (r := r) h
  exact (Category.assoc _ _ _).symm.trans (ht.trans (Category.assoc _ _ _))

private abbrev algebraConcreteMap (X Y : AlgebraData T.lift.monad) :
    (X ⟶[V] Y) ⟶ ((k) X ⟶[V] (k) Y) :=
  EnrichedConcrete.lift f n ((algebraModelFunctor E N T hN hIm).map X Y)
    (EnrichedMonadSpec.proj X Y) (algebraModel_compatibility E N T hN hIm X Y)

private theorem algebraConcreteMap_model (X Y : AlgebraData T.lift.monad) :
    algebraConcreteMap E N T hN hIm X Y ≫ p₁ ((k) X).obj ((k) Y).obj =
      (algebraModelFunctor E N T hN hIm).map X Y := EnrichedConcrete.lift_model _ _ _ _ _

private theorem algebraConcreteMap_carrier (X Y : AlgebraData T.lift.monad) :
    algebraConcreteMap E N T hN hIm X Y ≫ p₂ ((k) X).obj ((k) Y).obj =
      EnrichedMonadSpec.proj X Y := EnrichedConcrete.lift_carrier _ _ _ _ _

private def algebraConcreteFunctor : EnrichedFunctor V (AlgebraData T.lift.monad) CM where
  obj := k
  map := algebraConcreteMap E N T hN hIm
  map_id X := by
    apply EnrichedConcrete.hom_ext f n
    · change (_ ≫ algebraConcreteMap E N T hN hIm X X) ≫ _ =
        EnrichedConcrete.id f n ((k) X).obj ≫ p₁ ((k) X).obj ((k) X).obj
      rw [Category.assoc, algebraConcreteMap_model, EnrichedConcrete.id_model]
      exact (algebraModelFunctor E N T hN hIm).map_id X
    · change (_ ≫ algebraConcreteMap E N T hN hIm X X) ≫ _ =
        EnrichedConcrete.id f n ((k) X).obj ≫ p₂ ((k) X).obj ((k) X).obj
      rw [Category.assoc, algebraConcreteMap_carrier, EnrichedConcrete.id_carrier]
      exact (EnrichedAlgebra.operations T.lift.monad).identity_proj X
  map_comp X Y Z := by
    apply EnrichedConcrete.hom_ext f n
    · change (_ ≫ algebraConcreteMap E N T hN hIm X Z) ≫ _ =
        ((algebraConcreteMap E N T hN hIm X Y ⊗ₘ algebraConcreteMap E N T hN hIm Y Z) ≫
          EnrichedConcrete.comp f n ((k) X).obj ((k) Y).obj ((k) Z).obj) ≫ p₁ ((k) X).obj ((k) Z).obj
      rw [Category.assoc, algebraConcreteMap_model, Category.assoc, EnrichedConcrete.comp_model]
      rw [tensorHom_comp_tensorHom_assoc, algebraConcreteMap_model, algebraConcreteMap_model]
      exact (algebraModelFunctor E N T hN hIm).map_comp X Y Z
    · change (_ ≫ algebraConcreteMap E N T hN hIm X Z) ≫ _ =
        ((algebraConcreteMap E N T hN hIm X Y ⊗ₘ algebraConcreteMap E N T hN hIm Y Z) ≫
          EnrichedConcrete.comp f n ((k) X).obj ((k) Y).obj ((k) Z).obj) ≫ p₂ ((k) X).obj ((k) Z).obj
      rw [Category.assoc, algebraConcreteMap_carrier, Category.assoc, EnrichedConcrete.comp_carrier]
      rw [tensorHom_comp_tensorHom_assoc, algebraConcreteMap_carrier, algebraConcreteMap_carrier]
      exact (EnrichedAlgebra.operations T.lift.monad).compose_proj X Y Z

private theorem algebraConcreteFunctor_fullyFaithful :
    EnrichedFullyFaithful (algebraConcreteFunctor E N T hN hIm) := by
  intro X Y
  have : IsIso (p₁ ((k) X).obj ((k) Y).obj) :=
    concreteModelProjection_fullyFaithful E N hN ((k) X) ((k) Y)
  have hh := algebraModelFunctor_fullyFaithful E N T hN hIm X Y
  rw [← algebraConcreteMap_model] at hh
  have : IsIso ((algebraConcreteFunctor E N T hN hIm).map X Y ≫ p₁ ((k) X).obj ((k) Y).obj) := hh
  exact IsIso.of_isIso_comp_right _ (p₁ ((k) X).obj ((k) Y).obj)

open private underlyingFullyFaithful from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad
open private onDoubleSource from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
open private equivalenceOfFullyFaithful imageEnrichment from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

private def presheafIsoToModelIso {M P : Presheaf V E.Lᵒᵖ} (e : M ≅ P) :
    StrictEnrichedFunctor.of (presheafAsModelFunctor E M) ≅
      StrictEnrichedFunctor.of (presheafAsModelFunctor E P) where
  hom := ⟨fun x ↦ e.hom.app (op (op x)),
    fun x y ↦ e.hom.naturality (op (op x)) (op (op y))⟩
  inv := ⟨fun x ↦ e.inv.app (op (op x)),
    fun x y ↦ e.inv.naturality (op (op x)) (op (op y))⟩
  hom_inv_id := StrictNatTrans.ext (funext fun x ↦
    congrArg (fun t : M ⟶ M ↦ t.app (op (op x))) e.hom_inv_id)
  inv_hom_id := StrictNatTrans.ext (funext fun x ↦
    congrArg (fun t : P ⟶ P ↦ t.app (op (op x))) e.inv_hom_id)

include hN in
private theorem concreteModel_preimage (Y : CM) :
    ∃ X : AlgebraData T.lift.monad,
      Nonempty (ForgetEnrichment.of V ((k) X) ≅ ForgetEnrichment.of V Y) := by
  let R := onDoubleSource (modelFunctor Y.obj.left)
  let M : Presheaf V E.Lᵒᵖ := StrictEnrichedFunctor.of R
  have hM : StrictEnrichedFunctor.of (presheafAsModelFunctor E M) = Y.obj.left.obj := by
    apply congrArg StrictEnrichedFunctor.of
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  have hW : T.presheaf.right.functor.obj M = (restriction E).obj Y.obj.left := by
    calc
      _ = (EnrichedTheorySpec.precompose E.lawvereArity).obj
          (StrictEnrichedFunctor.of (presheafAsModelFunctor E M)) :=
        congrArg StrictEnrichedFunctor.of
          ((T.presheaf.right.obj_eq M).trans (modelRestriction_formula E M).symm)
      _ = _ := congrArg ((EnrichedTheorySpec.precompose E.lawvereArity).obj) hM
  let B := fromTheoryPresheaf E N T
  have hi : InImage N (B.obj M).carrier := by
    change InImage N (T.presheaf.right.functor.obj M)
    rw [hW]
    exact (hIm _).2 Y.obj.left.property
  let opK := EnrichedAlgebra.operations T.lift.monad
  let opP := EnrichedAlgebra.operations T.presheaf.monad
  letI := imageEnrichment (N := N) opP
  let J := EnrichedMonadRestriction.equivalence T.lift hN opK opP
  let b : EnrichedMonadRestrictionSpec.AlgebraImage N T.presheaf.monad := ⟨B.obj M, hi⟩
  let X := J.inverse.obj b
  let C : EnrichedFunctor V (EnrichedMonadRestrictionSpec.AlgebraImage N T.presheaf.monad)
      (AlgebraData T.presheaf.monad) :=
    EnrichedPresheafMonadSpec.includeFull (V := V) (fun Y : AlgebraData T.presheaf.monad ↦ InImage N Y.carrier)
  let iso := C.forget.mapIso (J.counitIso.forget.app (ForgetEnrichment.of V b))
  have hX : B.obj ((G).obj X) = C.obj (J.functor.obj X) := recoveredAlgebra E N T X
  let e : ForgetEnrichment.of V (B.obj ((G).obj X)) ≅ ForgetEnrichment.of V (B.obj M) :=
    eqToIso (congrArg (ForgetEnrichment.of V) hX) ≪≫ iso
  let isoP := (ForgetEnrichment.equivFunctor V (Presheaf V E.Lᵒᵖ)).mapIso
    ((underlyingFullyFaithful (fromTheoryPresheaf_fullyFaithful E N T)).preimageIso e)
  let isoM : (recoveredModel E N T hIm X) ≅ Y.obj.left :=
    ObjectProperty.isoMk _ (presheafIsoToModelIso E isoP ≪≫ eqToIso hM)
  let isoF := (ForgetEnrichment.equivInverse V (Model E)).mapIso isoM
  exact ⟨X, ⟨(underlyingFullyFaithful
    (concreteModelProjection_fullyFaithful E N hN)).preimageIso isoF⟩⟩

private def algebraConcreteEquivalence :
    EnrichedEquivalence V (AlgebraData T.lift.monad) CM := by
  have h := concreteModel_preimage E N T hN hIm
  exact equivalenceOfFullyFaithful (algebraConcreteFunctor E N T hN hIm)
    (algebraConcreteFunctor_fullyFaithful E N T hN hIm)
    (fun Y ↦ (h Y).choose) (fun Y ↦ Classical.choice (h Y).choose_spec)

end ModelMaps


section SemanticComparison

open EnrichedTheorySpec
open EnrichedMonadSpec (AlgebraData)

local instance : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V

/-- The lifted algebras are precisely the concrete models, with the carrier
projections and the action on coend summands given by the comparison. -/
theorem smallTheoryModels : SmallTheoryModels.{w,v,i,u} := by
  intro V _ _ _ A _ K _ Φ opsA E opsB N hN hIm T
  cases ops_unique opsA
  cases ops_unique opsB
  let e := algebraConcreteEquivalence E N T hN hIm
  let d := modelProjectionEquivalence E N hN hIm
  let f := modelRestrictionAction E
  let n := nerveHomAction N
  let ec := concreteEnrichment E N
  refine ⟨ordinaryNerve N, ordinaryNerve_spec N, NaturalHom.enrichedOrdinaryCategory,
    modelEnrichedOrdinaryCategory E, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    ?_, ?_, f, n, ec, ?_, ?_, fun _ _ ↦ rfl, ?_, EnrichedAlgebra.operations T.lift.monad,
    e, d, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro W U g a
    simp only [eqToHom_refl, Category.id_comp]
    exact NaturalHom.strictEquiv_π g a
  · intro M Q g b
    simp only [eqToHom_refl, Category.id_comp]
    exact NaturalHom.strictEquiv_π g.hom b
  · intro M Q a
    simp only [eqToHom_refl, Category.id_comp]
    exact modelRestrictionAction_π E M Q a
  · intro X Y
    apply heq_of_eq
    exact Category.comp_id _
  · intro M Q g
    change (EnrichedConcrete.unitMap f n g.hom ≫ 𝟙 _ ≫ concreteModelProjection f n M.obj Q.obj =
      eHomEquiv V g.hom.left) ∧
      (EnrichedConcrete.unitMap f n g.hom ≫ 𝟙 _ ≫ concreteCarrierProjection f n M.obj Q.obj =
        eHomEquiv V g.hom.right)
    simp only [Category.id_comp, EnrichedConcrete.unitMap, EnrichedConcrete.lift_model,
      EnrichedConcrete.lift_carrier, and_self]
  · intro X Y
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact algebraConcreteMap_carrier E N T hN hIm X Y
  · intro X
    dsimp only
    rw [show (e.functor.obj X).obj.hom ≫ eqToHom _ = (e.functor.obj X).obj.hom from Category.comp_id _]
    exact concreteOfAlgebra_action E N T hIm X
  · intro M Q
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl

end SemanticComparison


section AdjunctionMate

open EnrichedMonadSpec (HomData)
open private forget_comp_map forget_id_map app_natural from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
open EnrichedAdjunctionSpec (UnitCounitData)

variable {C D E : Type*} [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]
  {F : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
  {G : EnrichedFunctor V C E} (H : EnrichedFunctor V E D)
  (a : UnitCounitData F R) (b : UnitCounitData G (H.comp V R))

private theorem adjunct_postcomp (adj : EnrichedAdjunction F R)
    (x y : C) (z : D) (f : 𝟙_ V ⟶ F.obj y ⟶[V] z) :
    F.map x y ≫ enrichedPostcomp (F.obj x) f ≫ (adj.homIso x z).hom =
      enrichedPostcomp x (f ≫ (adj.homIso y z).hom) := by
  change F.map x y ≫ ((ρ_ _).inv ≫ _ ◁ f ≫ eComp V _ _ _) ≫ (adj.homIso x z).hom =
    (ρ_ _).inv ≫ _ ◁ (f ≫ (adj.homIso y z).hom) ≫ eComp V _ _ _
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, adj.naturality_left,
    whiskerLeft_comp_assoc]

private theorem adjunct_precomp (adj : EnrichedAdjunction F R)
    (x : C) (y z : D) (f : 𝟙_ V ⟶ F.obj x ⟶[V] y) :
    enrichedPrecomp f z ≫ (adj.homIso x z).hom =
      R.map y z ≫ enrichedPrecomp (f ≫ (adj.homIso x y).hom) (R.obj z) := by
  change ((λ_ _).inv ≫ f ▷ _ ≫ eComp V _ _ _) ≫ (adj.homIso x z).hom =
    R.map y z ≫ (λ_ _).inv ≫ (f ≫ (adj.homIso x y).hom) ▷ _ ≫ eComp V _ _ _
  simp only [Category.assoc]
  rw [adj.naturality_right, whiskerRight_comp_tensorHom_assoc, tensorHom_def'_assoc,
    ← leftUnitor_inv_naturality_assoc]

private def adjunctionMate : StrictNatTrans F (G.comp V H) where
  app X := b.unit.app X ≫ ((EnrichedAdjunctionUnitCounit.toAdjunction a).homIso X (H.obj (G.obj X))).inv
  naturality X Y := by
    let adj := (EnrichedAdjunctionUnitCounit.toAdjunction a)
    let m (X : C) := b.unit.app X ≫ (adj.homIso X (H.obj (G.obj X))).inv
    have hm (X : C) : m X ≫ (adj.homIso X (H.obj (G.obj X))).hom = b.unit.app X := by
      simp only [m, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change F.map X Y ≫ enrichedPostcomp (F.obj X) (m Y) =
      (G.map X Y ≫ H.map (G.obj X) (G.obj Y)) ≫ enrichedPrecomp (m X) (H.obj (G.obj Y))
    apply (cancel_mono (adj.homIso X (H.obj (G.obj Y))).hom).mp
    simp only [Category.assoc]
    rw [adjunct_postcomp adj X Y, adjunct_precomp adj X, hm, hm]
    have ht := b.unit.naturality X Y
    change 𝟙 _ ≫ enrichedPostcomp X (b.unit.app Y) =
      (G.map X Y ≫ H.map _ _ ≫ R.map _ _) ≫
        enrichedPrecomp (b.unit.app X) (R.obj (H.obj (G.obj Y))) at ht
    simpa only [Category.id_comp, Category.assoc] using ht

private theorem adjunctionMate_app (X : C) :
    appHom (adjunctionMate H a b) X =
      ((EnrichedAdjunctionUnitCounit.forgetAdjunction a).homEquiv (ForgetEnrichment.of V X)
        (ForgetEnrichment.of V (H.obj (G.obj X)))).symm (appHom b.unit X) := by
  rw [Adjunction.homEquiv_counit]
  let u := b.unit.app X ≫ F.map X (R.obj (H.obj (G.obj X)))
  let c := a.counit.app (H.obj (G.obj X))
  change ForgetEnrichment.homOf V (b.unit.app X ≫
      (F.map X _ ≫ enrichedPostcomp (F.obj X) c)) =
    ForgetEnrichment.homOf V (ForgetEnrichment.homTo V (appHom b.unit X) ≫ F.map X _) ≫
      ForgetEnrichment.homOf V c
  rw [ForgetEnrichment.homTo_homOf, ← Category.assoc, ← ForgetEnrichment.homOf_comp]
  congr 1
  change u ≫ ((ρ_ _).inv ≫ _ ◁ c ≫ eComp V _ _ _) =
    (λ_ (𝟙_ V)).inv ≫ (u ⊗ₘ c) ≫ eComp V _ _ _
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← unitors_inv_equal]

private theorem adjunctionMate_unit (X : C) :
    appHom a.unit X ≫ R.forget.map (appHom (adjunctionMate H a b) X) =
      appHom b.unit X := by
  have h := ((EnrichedAdjunctionUnitCounit.forgetAdjunction a).homEquiv (ForgetEnrichment.of V X)
    (ForgetEnrichment.of V (H.obj (G.obj X)))).apply_symm_apply (appHom b.unit X)
  rw [← adjunctionMate_app H a b, Adjunction.homEquiv_unit] at h
  exact h

private theorem adjunctionMate_counit (Y : E) :
    appHom (adjunctionMate H a b) (R.obj (H.obj Y)) ≫ H.forget.map (appHom b.counit Y) =
      appHom a.counit (H.obj Y) := by
  let X := R.obj (H.obj Y)
  let adj := EnrichedAdjunctionUnitCounit.forgetAdjunction a
  apply (adj.homEquiv (ForgetEnrichment.of V X) (ForgetEnrichment.of V (H.obj Y))).injective
  rw [Adjunction.homEquiv_naturality_right]
  have hm : (adj.homEquiv (ForgetEnrichment.of V X)
      (ForgetEnrichment.of V (H.obj (G.obj X)))) (appHom (adjunctionMate H a b) X) =
        appHom b.unit X := by
    rw [Adjunction.homEquiv_unit]
    exact adjunctionMate_unit H a b X
  change (adj.homEquiv (ForgetEnrichment.of V X)
    (ForgetEnrichment.of V (H.obj (G.obj X)))) (appHom (adjunctionMate H a b) X) ≫
      R.forget.map (H.forget.map (appHom b.counit Y)) = _
  rw [hm, Adjunction.homEquiv_unit]
  have h := (EnrichedAdjunctionUnitCounit.forgetAdjunction b).right_triangle_components (ForgetEnrichment.of V Y)
  change appHom b.unit X ≫ (H.comp V R).forget.map (appHom b.counit Y) = 𝟙 _ at h
  rw [forget_comp_map] at h
  have h' := adj.right_triangle_components (ForgetEnrichment.of V (H.obj Y))
  exact h.trans h'.symm

private def adjunctionMonadTrans :
    StrictNatTrans (EnrichedAdjunctionUnitCounit.toEnrichedMonad a).functor (EnrichedAdjunctionUnitCounit.toEnrichedMonad b).functor where
  app X := (adjunctionMate H a b).app X ≫ R.map (F.obj X) (H.obj (G.obj X))
  naturality X Y := by
    let m := adjunctionMate H a b
    let f (X : C) := m.app X ≫ R.map (F.obj X) (H.obj (G.obj X))
    have h := (StrictNatTrans.whiskerRight m R).naturality X Y
    change (F.map X Y ≫ R.map _ _) ≫ enrichedPostcomp (R.obj (F.obj X)) (f Y) =
      ((G.map X Y ≫ H.map _ _) ≫ R.map _ _) ≫ enrichedPrecomp (f X) (R.obj (H.obj (G.obj Y))) at h
    change (F.map X Y ≫ R.map _ _) ≫ enrichedPostcomp (R.obj (F.obj X)) (f Y) =
      (G.map X Y ≫ H.map _ _ ≫ R.map _ _) ≫ enrichedPrecomp (f X) (R.obj (H.obj (G.obj Y)))
    simpa only [Category.assoc] using h

private def adjunctionMonadMap : HomData (EnrichedAdjunctionUnitCounit.toEnrichedMonad a) (EnrichedAdjunctionUnitCounit.toEnrichedMonad b) where
  toStrictNatTrans := adjunctionMonadTrans H a b
  unit X := adjunctionMate_unit H a b X
  mul X := by
    let m := adjunctionMate H a b
    let p := appHom m X
    change R.forget.map (appHom a.counit (F.obj X)) ≫ R.forget.map p =
      (F.comp V R).forget.map (R.forget.map p) ≫
        R.forget.map (appHom m (R.obj (H.obj (G.obj X)))) ≫
          (H.comp V R).forget.map (appHom b.counit (G.obj X))
    rw [← Functor.map_comp, forget_comp_map, forget_comp_map,
      ← Functor.map_comp_assoc, ← Functor.map_comp]
    simp only [Category.assoc]
    have h := app_natural a.counit p
    rw [forget_comp_map, forget_id_map] at h
    exact congrArg (R.forget.map ·) (h.symm.trans
      (congrArg (F.forget.map (R.forget.map p) ≫ ·) (adjunctionMate_counit H a b (G.obj X)).symm))

end AdjunctionMate


section PresheafTriangle

open EnrichedMonadSpec (HomData MonadData)
open EnrichedAdjunctionSpec (UnitCounitData)
open EnrichedPresheafMonadSpec (component)
open EnrichedChangeOfIndexSpec (insertUnit)
open private monad_eq atImage inclusion_atImage restriction_component include_via_unit
  component_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

variable {B C : Type i} [EnrichedCategory V B] [EnrichedCategory V C]
  (j : EnrichedFunctor V A B) (t : EnrichedFunctor V B C)
  (P : Presentation NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations j)
  {s : EnrichedFunctor V A C}
  (Q : Presentation NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations s)

private abbrev precomposition : EnrichedFunctor V (Presheaf V C) (Presheaf V B) :=
  EnrichedPointwise.restriction (opposite t)

private theorem restrictComposite (hs : j.comp V t = s) :
    (precomposition t).comp V P.right.functor = Q.right.functor := by
  subst s
  rw [restrictionFunctor_eq j P, restrictionFunctor_eq (j.comp V t) Q]
  let F := (precomposition t).comp V (EnrichedChangeOfIndex.restrictionFunctor j)
  let G := EnrichedChangeOfIndex.restrictionFunctor (j.comp V t)
  have h (M : Presheaf V C) : F.obj M = G.obj M := by
    apply congrArg StrictEnrichedFunctor.of
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro a b
    simp only [eqToHom_refl, Category.comp_id]
    exact (Category.assoc _ _ _).symm
  refine EnrichedFunctor.ext V h ?_
  intro M N
  apply NaturalHom.hom_ext
  intro a
  have aux {W U W' U' : Presheaf V A} (hW : W = W') (hU : U = U')
      {X : V} (f : X ⟶ W ⟶[V] U) :
      HEq ((f ≫ eqToHom (congrArg₂ (fun W U : Presheaf V A ↦ W ⟶[V] U) hW hU)) ≫
        NaturalHom.π W'.toEnrichedFunctor U'.toEnrichedFunctor a)
        (f ≫ NaturalHom.π W.toEnrichedFunctor U.toEnrichedFunctor a) := by
    subst W' U'
    simp
  have hleft : F.map M N ≫ NaturalHom.π (F.obj M).toEnrichedFunctor (F.obj N).toEnrichedFunctor a =
      NaturalHom.π M.toEnrichedFunctor N.toEnrichedFunctor ((opposite (j.comp V t)).obj a) := by
    change ((precomposition t).map M N ≫ (EnrichedChangeOfIndex.restrictionFunctor j).map _ _) ≫
      NaturalHom.π _ _ a = _
    rw [Category.assoc]
    rw [EnrichedPointwise.restriction_map_π (opposite j) ((precomposition t).obj M) ((precomposition t).obj N) a]
    exact EnrichedPointwise.restriction_map_π (opposite t) M N ((opposite j).obj a)
  exact eq_of_heq ((aux (h M) (h N) (F.map M N)).trans
    ((heq_of_eq hleft).trans (heq_of_eq
      (EnrichedPointwise.restriction_map_π (opposite (j.comp V t)) M N a).symm)))

private theorem existsAdjunctionMonadMap {C D E : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] [EnrichedCategory V E]
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    {F : EnrichedFunctor V C E} {S : EnrichedFunctor V E C}
    (H : EnrichedFunctor V E D) (h : H.comp V R = S)
    (a : UnitCounitData L R) (b : UnitCounitData F S) :
    ∃ (α : StrictNatTrans L (F.comp V H))
      (p : HomData (EnrichedAdjunctionUnitCounit.toEnrichedMonad a)
        (EnrichedAdjunctionUnitCounit.toEnrichedMonad b)),
      ∀ X, HEq (appHom p.toStrictNatTrans X) (R.forget.map (appHom α X)) := by
  subst S
  exact ⟨adjunctionMate H a b, adjunctionMonadMap H a b, fun _ ↦ HEq.rfl⟩

private theorem monadMap_app_transport {S S' T T' : MonadData V (Presheaf V A)}
    (hS : S = S') (hT : T = T')
    (p : HomData S T) (W : Presheaf V A) :
    HEq (appHom (cast (congrArg₂ HomData hS hT) p).toStrictNatTrans W) (appHom p.toStrictNatTrans W) := by
  subst S' T'
  rfl

private theorem presheafMate (hs : j.comp V t = s) :
    ∃ (α : StrictNatTrans P.left (Q.left.comp V (precomposition t)))
      (p : HomData P.monad Q.monad),
      ∀ W, HEq (appHom p.toStrictNatTrans W) (P.right.functor.forget.map (appHom α W)) := by
  obtain ⟨α, q, hq⟩ := existsAdjunctionMonadMap (precomposition t) (restrictComposite j t P Q hs)
    P.unitCounit Q.unitCounit
  exact ⟨α, cast (congrArg₂ HomData (monad_eq P).symm (monad_eq Q).symm) q,
    fun W ↦ (monadMap_app_transport (monad_eq P).symm (monad_eq Q).symm q W).trans (hq W)⟩

private theorem component_congr {B : Type i} [EnrichedCategory V B]
    {W U W' U' : Presheaf V B} (hW : W = W') (hU : U = U')
    {f : ForgetEnrichment.of V W ⟶ ForgetEnrichment.of V U}
    {g : ForgetEnrichment.of V W' ⟶ ForgetEnrichment.of V U'}
    (h : HEq f g) (a : B) :
    HEq (component NaturalHom.pointwiseOperations f a)
      (component NaturalHom.pointwiseOperations g a) := by
  subst W' U'
  exact heq_of_eq (congrArg (fun x ↦ component NaturalHom.pointwiseOperations x a) (eq_of_heq h))

private theorem mateComponent
    (hs : j.comp V t = s)
    (α : StrictNatTrans P.left (Q.left.comp V (precomposition t)))
    (p : HomData P.monad Q.monad)
    (hp : ∀ W, HEq (appHom p.toStrictNatTrans W) (P.right.functor.forget.map (appHom α W)))
    (W : Presheaf V A) (a : A) :
    HEq (component NaturalHom.pointwiseOperations (appHom p.toStrictNatTrans W) a)
      (component NaturalHom.pointwiseOperations (appHom α W) (j.obj a)) := by
  have h₁ : P.monad.functor.obj W = P.right.functor.obj (P.left.obj W) :=
    congrArg (fun F : EnrichedFunctor V (Presheaf V A) (Presheaf V A) ↦ F.obj W) P.functor_eq
  have h₂ : Q.monad.functor.obj W = P.right.functor.obj ((precomposition t).obj (Q.left.obj W)) :=
    (congrArg (fun F : EnrichedFunctor V (Presheaf V A) (Presheaf V A) ↦ F.obj W) Q.functor_eq).trans
      (congrArg (fun F : EnrichedFunctor V (Presheaf V C) (Presheaf V A) ↦ F.obj (Q.left.obj W))
        (restrictComposite j t P Q hs).symm)
  have hcomp := restriction_component P.right (appHom α W) a
  exact (component_congr h₁ h₂ (hp W) a).trans
    ((comp_eqToHom_heq ..).symm.trans ((heq_of_eq hcomp).trans (eqToHom_comp_heq ..)))

open private component_natural from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

private theorem unitAtImage (W : Presheaf V A) (hP : P.MonadFormulas) (a : A) :
    component NaturalHom.pointwiseOperations (appHom P.monad.η W) a ≫
      eqToHom (atImage P W a) = insertUnit (P.formula W) a := by
  rw [hP.unit, Category.assoc, Category.assoc, inclusion_atImage]
  rfl

private def labelMap (hs : j.comp V t = s) (a b : A) :
    (j.obj a ⟶[V] j.obj b) ⟶ (s.obj a ⟶[V] s.obj b) :=
  t.map (j.obj a) (j.obj b) ≫ eqToHom
    (congrArg₂ (fun x y : C ↦ x ⟶[V] y)
      (congrArg (fun F : EnrichedFunctor V A C ↦ F.obj a) hs)
      (congrArg (fun F : EnrichedFunctor V A C ↦ F.obj b) hs))

private theorem mateSummand (hs : j.comp V t = s) (hP : P.MonadFormulas) (hQ : Q.MonadFormulas)
    (α : StrictNatTrans P.left (Q.left.comp V (precomposition t)))
    (p : HomData P.monad Q.monad)
    (hp : ∀ W, HEq (appHom p.toStrictNatTrans W) (P.right.functor.forget.map (appHom α W)))
    (W : Presheaf V A) (a b : A) :
    P.inclusion W a b ≫ component NaturalHom.pointwiseOperations (appHom p.toStrictNatTrans W) a =
      W.toEnrichedFunctor.obj (op b) ◁ labelMap j t hs a b ≫ Q.inclusion W a b := by
  subst s
  let m := P.left.obj W
  let q := Q.left.obj W
  let h := appHom α W
  let U := W.toEnrichedFunctor.obj (op b)
  let X := j.obj a ⟶[V] j.obj b
  let Y := t.obj (j.obj a) ⟶[V] t.obj (j.obj b)
  let tmap : X ⟶ Y := t.map (j.obj a) (j.obj b)
  have hc (a : A) : component NaturalHom.pointwiseOperations (appHom p.toStrictNatTrans W) a ≫
      eqToHom (atImage Q W a) =
      eqToHom (atImage P W a) ≫ component NaturalHom.pointwiseOperations h (j.obj a) := by
    apply (comp_eqToHom_iff (atImage Q W a) _ _).2
    rw [Category.assoc]
    exact (conj_eqToHom_iff_heq _ _ (atImage P W a) (atImage Q W a)).2
      (mateComponent j t P Q rfl α p hp W a)
  have hu : insertUnit (P.formula W) b ≫ component NaturalHom.pointwiseOperations h (j.obj b) =
      insertUnit (Q.formula W) b := by
    rw [← unitAtImage j P W hP b, Category.assoc, ← hc, ← Category.assoc,
      ← component_comp, p.unit, unitAtImage _ Q W hQ b]
  have hα := component_natural NaturalHom.pointwiseOperations (j.obj a) (j.obj b) h
  have hm : uncurry (((precomposition t).obj q).toEnrichedFunctor.map (op (j.obj b)) (op (j.obj a))) =
      q.toEnrichedFunctor.obj (op (t.obj (j.obj b))) ◁ tmap ≫
        uncurry (q.toEnrichedFunctor.map (op (t.obj (j.obj b))) (op (t.obj (j.obj a)))) :=
    MonoidalClosed.uncurry_natural_left tmap _
  apply (cancel_mono (eqToHom (atImage Q W a))).mp
  simp only [Category.assoc, hc, inclusion_atImage]
  change P.inclusion W a b ≫ eqToHom (atImage P W a) ≫
      component NaturalHom.pointwiseOperations h (j.obj a) =
    U ◁ labelMap j t rfl a b ≫ (Q.formula W).inclusion (t.obj (j.obj a)) b
  rw [← Category.assoc, inclusion_atImage]
  have hlabel : labelMap j t rfl a b = tmap := Category.comp_id _
  rw [hlabel]
  rw [← include_via_unit P W (j.obj a) b, Category.assoc]
  change insertUnit (P.formula W) b ▷ X ≫
    uncurry (m.toEnrichedFunctor.map (op (j.obj b)) (op (j.obj a))) ≫
      component NaturalHom.pointwiseOperations h (j.obj a) = _
  rw [hα]
  change insertUnit (P.formula W) b ▷ X ≫
    component NaturalHom.pointwiseOperations h (j.obj b) ▷ X ≫
      uncurry (((precomposition t).obj q).toEnrichedFunctor.map (op (j.obj b)) (op (j.obj a))) = _
  rw [hm, ← comp_whiskerRight_assoc, hu]
  let u : U ⟶ q.toEnrichedFunctor.obj (op (t.obj (j.obj b))) := insertUnit (Q.formula W) b
  exact (whisker_exchange_assoc u tmap _).symm.trans
    (congrArg (U ◁ tmap ≫ ·) (include_via_unit Q W (t.obj (j.obj a)) b))


open EnrichedMonadSpec (AlgebraData AlgebraOperations)
open private algebra_ext_of_summands actionOnSummand restrictObjEq
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

private theorem comparisonMap_proj_heq
    {B : Type i} [EnrichedCategory V B] {j : EnrichedFunctor V A B}
    {P : Presentation NaturalHom.pointwiseOperations NaturalHom.pointwiseOperations j}
    {ops : AlgebraOperations P.monad} (c : P.Comparison ops) (M N : Presheaf V B) :
    letI := ops.enrichment
    HEq (c.equivalence.functor.map M N ≫
      EnrichedMonadSpec.proj (c.equivalence.functor.obj M) (c.equivalence.functor.obj N))
      (P.right.functor.map M N) := by
  letI := ops.enrichment
  have h := c.map_proj M N
  rw [← Category.assoc] at h
  exact (comp_eqToHom_heq ..).symm.trans (heq_of_eq h)

private theorem restrictAlgebra_proj {S T : MonadData V (Presheaf V A)}
    (p : HomData S T) (opsS : AlgebraOperations S) (opsT : AlgebraOperations T)
    (X Y : AlgebraData T) :
    letI := opsS.enrichment
    letI := opsT.enrichment
    (EnrichedAlgebra.restrictWith p opsS opsT).map X Y ≫
      EnrichedMonadSpec.proj (EnrichedAlgebra.restrictObj p X) (EnrichedAlgebra.restrictObj p Y) =
        EnrichedMonadSpec.proj X Y :=
  EnrichedAlgebra.lift_π _ _

private theorem algebraHom_transport_eq {D : Type*} [EnrichedCategory V D] {S : MonadData V D}
    {X Y X' Y' : AlgebraData S} (hx : X = X') (hy : Y = Y')
    {Z : V} {f : Z ⟶ EnrichedMonadSpec.homObj X Y} {g : Z ⟶ EnrichedMonadSpec.homObj X' Y'}
    (h : HEq (f ≫ EnrichedMonadSpec.proj X Y) (g ≫ EnrichedMonadSpec.proj X' Y')) :
    f ≫ eqToHom (congrArg₂ EnrichedMonadSpec.homObj hx hy) = g := by
  subst X' Y'
  rw [eqToHom_refl, Category.comp_id]
  exact EnrichedAlgebra.hom_ext (eq_of_heq h)

private theorem compareRestricted
    (hs : j.comp V t = s) (p : HomData P.monad Q.monad)
    (hp : ∀ (W : Presheaf V A) (a b : A),
      P.inclusion W a b ≫ component NaturalHom.pointwiseOperations (appHom p.toStrictNatTrans W) a =
        W.toEnrichedFunctor.obj (op b) ◁ labelMap j t hs a b ≫ Q.inclusion W a b)
    (opsP : AlgebraOperations P.monad) (opsQ : AlgebraOperations Q.monad)
    (cP : P.Comparison opsP) (cQ : Q.Comparison opsQ) :
    letI := opsP.enrichment
    letI := opsQ.enrichment
    cQ.equivalence.functor.comp V (EnrichedAlgebra.restrictWith p opsP opsQ) =
      (precomposition t).comp V cP.equivalence.functor := by
  subst s
  letI := opsP.enrichment
  letI := opsQ.enrichment
  let H := precomposition t
  let R := EnrichedAlgebra.restrictWith p opsP opsQ
  let F := cQ.equivalence.functor
  let G := cP.equivalence.functor
  have hres : H.comp V P.right.functor = Q.right.functor := restrictComposite j t P Q rfl
  have hW (M : Presheaf V C) : (F.obj M).carrier = (G.obj (H.obj M)).carrier :=
    (cQ.carrier_eq M).trans
      ((congrArg (fun S : EnrichedFunctor V (Presheaf V C) (Presheaf V A) ↦ S.obj M) hres.symm).trans
        (cP.carrier_eq (H.obj M)).symm)
  have hObj (M : Presheaf V C) : R.obj (F.obj M) = G.obj (H.obj M) := by
    let X := F.obj M
    let W := X.carrier
    apply algebra_ext_of_summands P (X := R.obj X) (Y := G.obj (H.obj M)) (hW M)
    intro a b
    let Ma := M.toEnrichedFunctor.obj (op (t.obj (j.obj a)))
    let Mb := M.toEnrichedFunctor.obj (op (t.obj (j.obj b)))
    let Wa := W.toEnrichedFunctor.obj (op a)
    let Wb := W.toEnrichedFunctor.obj (op b)
    let d₁ := j.obj a ⟶[V] j.obj b
    let d₂ := t.obj (j.obj a) ⟶[V] t.obj (j.obj b)
    let u : d₁ ⟶ d₂ := t.map (j.obj a) (j.obj b)
    have hlabel : labelMap j t rfl a b = u := Category.comp_id _
    have h₁ : actionOnSummand P (R.obj X) a b = Wb ◁ u ≫ actionOnSummand Q X a b := by
      change P.inclusion W a b ≫
        component NaturalHom.pointwiseOperations (appHom p.toStrictNatTrans W ≫ X.action) a = _
      rw [component_comp, ← Category.assoc, hp, hlabel]
      exact Category.assoc _ _ _
    have h₂ (b : A) : W.toEnrichedFunctor.obj (op b) =
        M.toEnrichedFunctor.obj (op (t.obj (j.obj b))) :=
      (congrArg (fun U : Presheaf V A ↦ U.toEnrichedFunctor.obj (op b)) (cQ.carrier_eq M)).trans
        (restrictObjEq Q M b)
    have hh {U U' : V} (h : U = U') : HEq (U ◁ u) (U' ◁ u) := by cases h; rfl
    have h₃ := heq_comp (C := V)
      (congrArg (fun S : V ↦ S ⊗ d₁) (h₂ b)) (congrArg (fun S : V ↦ S ⊗ d₂) (h₂ b)) (h₂ a)
      (hh (h₂ b)) (cQ.action_summand M a b)
    have h₄ : uncurry ((H.obj M).toEnrichedFunctor.map (op (j.obj b)) (op (j.obj a))) =
        Mb ◁ u ≫ uncurry (M.toEnrichedFunctor.map (op (t.obj (j.obj b))) (op (t.obj (j.obj a)))) :=
      MonoidalClosed.uncurry_natural_left u _
    exact (heq_of_eq h₁).trans (h₃.trans ((heq_of_eq h₄.symm).trans (cP.action_summand (H.obj M) a b).symm))
  refine EnrichedFunctor.ext V (F := F.comp V R) (G := H.comp V G) hObj ?_
  intro M N
  apply algebraHom_transport_eq (hObj M) (hObj N)
  have h₁ : (F.map M N ≫ R.map (F.obj M) (F.obj N)) ≫
      EnrichedMonadSpec.proj (R.obj (F.obj M)) (R.obj (F.obj N)) =
      F.map M N ≫ EnrichedMonadSpec.proj (F.obj M) (F.obj N) := by
    rw [Category.assoc]
    exact congrArg (F.map M N ≫ ·) (restrictAlgebra_proj p opsP opsQ (F.obj M) (F.obj N))
  have h₂ := comparisonMap_proj_heq cQ M N
  have h₃ {S T : EnrichedFunctor V (Presheaf V C) (Presheaf V A)} (h : S = T) :
      HEq (S.map M N) (T.map M N) := by cases h; rfl
  have hcarrier (M : Presheaf V C) : (G.obj (H.obj M)).carrier = P.right.functor.obj (H.obj M) :=
    cP.carrier_eq (H.obj M)
  have h₄ := heq_comp (C := V) rfl rfl
    (congrArg₂ (fun X Y : Presheaf V A ↦ X ⟶[V] Y) (hcarrier M) (hcarrier N))
    (HEq.rfl (a := H.map M N)) (comparisonMap_proj_heq cP (H.obj M) (H.obj N))
  exact (heq_of_eq h₁).trans (h₂.trans ((h₃ hres.symm).trans
    (h₄.symm.trans (heq_of_eq (Category.assoc _ _ _).symm))))

end PresheafTriangle


section TheoryTriangles

open EnrichedTheorySpec (Lawvere)
open WeightedTheoryToMonadSpec (triangleHom)

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

/-- A commuting theory triangle acts by its maps on the coend hom factors.
Algebra restriction for this map is the precomposition of theory presheaves. -/
theorem theoryTriangle : TheoryTriangle.{w,v,i,u} := by
  intro V _ _ _ A _ K _ Φ opsA E F opsB opsC N hN T U t
  cases ops_unique opsA
  cases ops_unique opsB
  cases ops_unique opsC
  let j := arity E
  let k := arity F
  let f := WeightedTheoryToMonadSpec.covariantTriangle t
  have e : j.comp V f = k := covariantTriangle_commutes t
  let h (a : A) : f.obj (j.obj a) = k.obj a :=
    congrArg (fun J : EnrichedFunctor V A F.Lᵒᵖ ↦ J.obj a) e
  obtain ⟨α, p, hp⟩ := presheafMate j f T.presheaf U.presheaf e
  let q := EnrichedMonadRestriction.map hN T.lift U.lift p
  have hι := mateSummand j f T.presheaf U.presheaf e T.formulas U.formulas α p hp
  refine ⟨h, p, q, EnrichedMonadRestriction.map_isInduced hN T.lift U.lift p, ?_, ?_⟩
  · intro opsP opsQ cP cQ
    let R := EnrichedAlgebra.restrictWith p opsP opsQ
    let H := precomposition f
    refine ⟨R, H, fun _ ↦ ⟨rfl, HEq.rfl⟩, ?_, fun _ ↦ rfl, ?_,
      compareRestricted j f T.presheaf U.presheaf e p hι opsP opsQ cP cQ⟩
    · intro X Y
      exact heq_of_eq (restrictAlgebra_proj p opsP opsQ X Y)
    · intro M N b
      exact heq_of_eq (EnrichedPointwise.restriction_map_π (opposite f) M N b)
  · intro W a b
    exact hι W a b

end TheoryTriangles

section LiftComparison

open EnrichedMonadSpec (MonadData HomData AlgebraData AlgebraOperations)
open EnrichedMonadRestrictionSpec (AlgebraImage IsInduced)
open EnrichedPresheafMonadSpec (includeFull)
open private imageEnrichment compareMap_proj from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers

variable {C : Type*} [EnrichedCategory V C]
  {N : EnrichedFunctor V K C} {S T : MonadData V C}

/-- Transport an algebra on the carrier category to the original monad. -/
def compareAlgebras (L : Lift N S) (hN : EnrichedFullyFaithful N) :
    EnrichedFunctor V (AlgebraData L.monad) (AlgebraData S) := by
  letI : EnrichedCategory V (AlgebraImage N S) := imageEnrichment (EnrichedAlgebra.operations S)
  exact (EnrichedMonadRestriction.compare L hN (EnrichedAlgebra.operations L.monad)
    (EnrichedAlgebra.operations S)).comp V (includeFull (fun Y : AlgebraData S ↦ InImage N Y.carrier))

private theorem compareAlgebras_proj (L : Lift N S) (hN : EnrichedFullyFaithful N)
    (X Y : AlgebraData L.monad) :
    (compareAlgebras L hN).map X Y ≫
      EnrichedMonadSpec.proj ((compareAlgebras L hN).obj X) ((compareAlgebras L hN).obj Y) =
        EnrichedMonadSpec.proj X Y ≫ N.map X.carrier Y.carrier := by
  change (_ ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]
  exact compareMap_proj L hN X Y

/-- The comparison to algebras of the original monads commutes with restriction
along the lifted map, including its action on enriched hom-objects. -/
theorem compareAlgebras_restrict (L : Lift N S) (M : Lift N T)
    (hN : EnrichedFullyFaithful N) (p : HomData S T)
    (q : HomData L.monad M.monad) (h : IsInduced L M p q) :
    (EnrichedAlgebra.restrict q).comp V (compareAlgebras L hN) =
      (compareAlgebras M hN).comp V (EnrichedAlgebra.restrict p) := by
  let G := compareAlgebras L hN
  let F := compareAlgebras M hN
  let R := EnrichedAlgebra.restrict q
  let R' := EnrichedAlgebra.restrict p
  have hObj (X : AlgebraData M.monad) : G.obj (R.obj X) = R'.obj (F.obj X) :=
    compareObj_restrict L M p q h X
  refine EnrichedFunctor.ext V (F := R.comp V G) (G := F.comp V R') hObj ?_
  intro X Y
  apply algebraHom_transport_eq (hObj X) (hObj Y)
  apply heq_of_eq
  change (R.map X Y ≫ G.map (R.obj X) (R.obj Y)) ≫
        EnrichedMonadSpec.proj (G.obj (R.obj X)) (G.obj (R.obj Y)) =
    (F.map X Y ≫ R'.map (F.obj X) (F.obj Y)) ≫
        EnrichedMonadSpec.proj (R'.obj (F.obj X)) (R'.obj (F.obj Y))
  rw [Category.assoc, Category.assoc]
  have hl := compareAlgebras_proj L hN (R.obj X) (R.obj Y)
  have hr := compareAlgebras_proj M hN X Y
  change G.map (R.obj X) (R.obj Y) ≫
    EnrichedMonadSpec.proj (G.obj (R.obj X)) (G.obj (R.obj Y)) =
      EnrichedMonadSpec.proj (R.obj X) (R.obj Y) ≫ N.map X.carrier Y.carrier at hl
  have h₁ : R.map X Y ≫ EnrichedMonadSpec.proj (R.obj X) (R.obj Y) =
      EnrichedMonadSpec.proj X Y :=
    EnrichedAlgebra.restrict_map_π q X Y
  have h₂ : R'.map (F.obj X) (F.obj Y) ≫
      EnrichedMonadSpec.proj (R'.obj (F.obj X)) (R'.obj (F.obj Y)) =
        EnrichedMonadSpec.proj (F.obj X) (F.obj Y) :=
    EnrichedAlgebra.restrict_map_π p (F.obj X) (F.obj Y)
  rw [hl, ← Category.assoc, h₁, h₂]
  exact hr.symm

end LiftComparison

end TopicsUA.WeightedTheoryToMonad

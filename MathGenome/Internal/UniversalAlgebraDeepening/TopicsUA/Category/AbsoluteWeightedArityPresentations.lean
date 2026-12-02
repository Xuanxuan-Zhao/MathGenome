import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityExistence
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.AbsoluteWeightedArityPresentations

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityExistence
/-! Weighted presentations of presentable objects. -/

noncomputable section

namespace TopicsUA.AbsoluteWeightedArityPresentations

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry curry' uncurry')
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightedLimits
open WeightClassSpec WeightedArityNerveSpec AbsoluteWeightedArityPresentationsSpec

open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private leg_cast proj_cast from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

set_option backward.isDefEq.respectTransparency false

universe w v i u z

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]

local notation "ECoend" => EnrichedTensorCoend.coend
local notation "inj" => EnrichedTensorCoend.ι

open private changeVertex_bijective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

/-- The base morphism carrying the tensor-coend injections to the cocone legs. -/
private noncomputable def coendArrow {W : EnrichedFunctor V Aᵒᵖ V}
    {H : EnrichedFunctor V A V} {b : V} (c : Cocone W H b) : ECoend W H ⟶ b :=
  (ForgetEnrichment.equivFunctor V V).map
    ((changeVertex_bijective _ (EnrichedTensorCoend.isColimit_cocone W H) b).surjective c).choose

private theorem coendArrow_vertex {W : EnrichedFunctor V Aᵒᵖ V}
    {H : EnrichedFunctor V A V} {b : V} (c : Cocone W H b) :
    changeVertex (EnrichedTensorCoend.cocone W H)
      ((ForgetEnrichment.equivInverse V V).map (coendArrow c)) = c := by
  let f := ((changeVertex_bijective _ (EnrichedTensorCoend.isColimit_cocone W H) b).surjective c).choose
  have hf : changeVertex (EnrichedTensorCoend.cocone W H) f = c :=
    ((changeVertex_bijective _ (EnrichedTensorCoend.isColimit_cocone W H) b).surjective c).choose_spec
  have h : (ForgetEnrichment.equivInverse V V).map (coendArrow c) = f := by
    change ForgetEnrichment.homOf V (eHomEquiv V ((eHomEquiv V).symm
      (ForgetEnrichment.homTo V f))) = f
    rw [Equiv.apply_symm_apply, ForgetEnrichment.homOf_homTo]
  rw [h, hf]

@[reassoc]
private theorem coendArrow_ι {W : EnrichedFunctor V Aᵒᵖ V}
    {H : EnrichedFunctor V A V} {b : V} (c : Cocone W H b) (d : A) :
    inj W H d ≫ coendArrow c =
      (β_ (W.obj (op d)) (H.obj d)).hom ≫ uncurry (leg c (op d)) := by
  have h := congrArg (fun s : Cocone W H b ↦ leg s (op d)) (coendArrow_vertex c)
  change leg (changeVertex (EnrichedTensorCoend.cocone W H)
    ((ForgetEnrichment.equivInverse V V).map (coendArrow c))) (op d) = _ at h
  rw [changeVertex_leg, EnrichedTensorCoend.cocone_leg] at h
  change curry ((β_ (H.obj d) (W.obj (op d))).hom ≫ inj W H d) ≫
    eHomWhiskerLeft V (ForgetEnrichment.of V (H.obj d))
      ((ForgetEnrichment.equivInverse V V).map (coendArrow c)) = _ at h
  have hw : eHomWhiskerLeft V (ForgetEnrichment.of V (H.obj d))
      ((ForgetEnrichment.equivInverse V V).map (coendArrow c)) = (ihom (H.obj d)).map (coendArrow c) :=
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft V (H.obj d) (coendArrow c)
  rw [hw] at h
  rw [← h, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
  simp only [Category.assoc, SymmetricCategory.symmetry_assoc]

private theorem coendArrow_isIso_iff {W : EnrichedFunctor V Aᵒᵖ V}
    {H : EnrichedFunctor V A V} {b : V} (c : Cocone W H b) :
    IsIso (coendArrow c) ↔ IsColimit c := by
  let p := EnrichedTensorCoend.cocone W H
  have hp := EnrichedTensorCoend.isColimit_cocone W H
  constructor
  · intro h
    let e := (ForgetEnrichment.equivInverse V V).mapIso (asIso (coendArrow c))
    have hc : changeVertex p e.hom = c := coendArrow_vertex c
    exact hc ▸ isUniversal_changeVertex p e hp
  · intro hc
    obtain ⟨e, he⟩ := EnrichedPointwise.universalVertexIso p hp c hc
    have hh := (changeVertex_bijective p hp b).injective (he.trans (coendArrow_vertex c).symm)
    have hi : IsIso ((ForgetEnrichment.equivInverse V V).map (coendArrow c)) := by
      rw [← hh]
      infer_instance
    let E : ForgetEnrichment V V ≌ V := ForgetEnrichment.equiv V
    have : IsIso (E.inverse.map (coendArrow c)) := hi
    exact isIso_of_reflects_iso (coendArrow c) E.inverse

/-- The enrichment unit factors through the composition coend by presentability.
The factorization uses the coend comparison in the base category. -/
private theorem compositionCoendUnit (Φ : Class.{w,v,i} V)
    (I : EnrichedFunctor V A K) (a : K) (ha : Presentable Φ a)
    (hf : Flat Φ (nervePresheaf I a)) (hc : IsColimit (evaluationCocone I a)) :
    ∃ (q : ECoend (nervePresheaf I a) (I.comp V (homFrom a)) ⟶ (a ⟶[V] a))
      (k : 𝟙_ V ⟶ ECoend (nervePresheaf I a) (I.comp V (homFrom a))),
      IsIso q ∧ k ≫ q = eId V a ∧
      ∀ d : A, inj (nervePresheaf I a) (I.comp V (homFrom a)) d ≫ q =
        (β_ (I.obj d ⟶[V] a) (a ⟶[V] I.obj d)).hom ≫ eComp V a (I.obj d) a := by
  let c := mapCocone (homFrom a) (evaluationCocone I a)
  have h := (preservesColimit_iff (homFrom a) (nervePresheaf I a) I).1
    (ha _ hf I) a (evaluationCocone I a) hc
  have hq := (coendArrow_isIso_iff c).2 h
  refine ⟨coendArrow c, eId V a ≫ inv (coendArrow c), hq, by simp, fun d ↦ ?_⟩
  rw [coendArrow_ι]
  dsimp only [c]
  rw [mapCocone_leg, WeightedArityNerve.evaluationCocone_leg]
  change (β_ (I.obj d ⟶[V] a) (a ⟶[V] I.obj d)).hom ≫
    uncurry (𝟙 (I.obj d ⟶[V] a) ≫ curry (eComp V a (I.obj d) a)) = _
  rw [Category.id_comp]
  exact congrArg ((β_ (I.obj d ⟶[V] a) (a ⟶[V] I.obj d)).hom ≫ ·)
    (MonoidalClosed.uncurry_curry (eComp V a (I.obj d) a))

/-- The canonical covariant weight is enriched-functorial in the opposite vertex. -/
private theorem limitWeightAction (I : EnrichedFunctor V A K) (ops : Operations V A) :
    letI := EnrichedPointwiseSpec.enrichment ops
    ∃ N : EnrichedFunctor V Kᵒᵖ (FunctorCategory V A V), HasLimitWeightAction ops I N := by
  cases ops_unique ops
  exact ⟨coneDiagram I, fun _ ↦ rfl, fun a b d ↦
    heq_of_eq (sectionsFunctor_map_π (doubleOpposite I) a b d)⟩

/-- The B1 premise supplies the cocompleteness needed by the weighted nerve for
the fixed arity choice. -/
private theorem flatEvaluation
    (hExistence : WeightedArityExistenceSpec.ArityExistence.{w,v,i,u})
    (Φ : Class.{w,v,i} V) (I : EnrichedFunctor V A K)
    (hl : LocallySmall Φ) (hs : Saturated Φ) (ha : AxiomA Φ) (hb : B1 Φ K)
    (hI : ArityHypotheses Φ I) :
    ∀ a : K, Flat Φ (nervePresheaf I a) ∧ IsColimit (evaluationCocone I a) := by
  have hK : SmallWeightedCocomplete (V := V) K := (hExistence Φ hl hs ha hb).1
  obtain ⟨_, _, _, _, _, _, h⟩ := WeightedArityNerve.weightedNerve
    Φ NaturalHom.pointwiseOperations I hl hs ha hK hI
  exact h

section ColimitsInTheBase

open private doubleOpp_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

variable {W : EnrichedFunctor V Aᵒᵖ V} {H : EnrichedFunctor V A K} {x : K}
  (c : Cocone W H x)

/-- The two expressions for the diagram of arrows from a fixed vertex agree. -/
private theorem homColumn_eq (a : K) :
    ((coneDiagram H).obj (op a)).toEnrichedFunctor = H.comp V (homFrom a) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro j l
  rw [eqToHom_refl, Category.comp_id]
  change H.map j l ≫ curry (eComp V (op (op a)) (op (op (H.obj j))) (op (op (H.obj l)))) =
      H.map j l ≫ curry (eComp V a (H.obj j) (H.obj l))
  rw [doubleOpp_comp]

private theorem coend_cast_ι {B B' : EnrichedFunctor V A V} (h : B = B') (j : A) :
    HEq (inj W B j ≫ eqToHom (congrArg (ECoend W) h)) (inj W B' j) := by
  subst B'
  simp

/-- Composition with a cocone induces a map out of the coend of each hom-column. -/
private def homColimitMap (a : K) :
    ECoend W ((coneDiagram H).obj (op a)).toEnrichedFunctor ⟶ (a ⟶[V] x) :=
  eqToHom (congrArg (ECoend W) (homColumn_eq (H := H) a)) ≫ coendArrow (mapCocone (homFrom a) c)

set_option maxHeartbeats 800000 in
@[reassoc]
private theorem homColimitMap_ι (a : K) (j : A) :
    inj W ((coneDiagram H).obj (op a)).toEnrichedFunctor j ≫ homColimitMap c a =
      (β_ (W.obj (op j)) (a ⟶[V] H.obj j)).hom ≫
        (a ⟶[V] H.obj j) ◁ leg c (op j) ≫ eComp V a (H.obj j) x := by
  dsimp only [homColimitMap]
  rw [← Category.assoc, eq_of_heq (coend_cast_ι (W := W) (homColumn_eq (H := H) a) j), coendArrow_ι,
    mapCocone_leg]
  change (β_ (W.obj (op j)) (a ⟶[V] H.obj j)).hom ≫
    uncurry (leg c (op j) ≫ curry (eComp V a (H.obj j) x)) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

private theorem homColimitMap_isIso_iff (a : K) :
    IsIso (homColimitMap c a) ↔ IsColimit (mapCocone (homFrom a) c) := by
  rw [← coendArrow_isIso_iff]
  constructor
  · intro h
    let f := eqToHom (congrArg (ECoend W) (homColumn_eq (H := H) a))
    let g := coendArrow (mapCocone (homFrom a) c)
    have : IsIso (f ≫ g) := h
    exact IsIso.of_isIso_comp_left f g
  · intro h
    have : IsIso (coendArrow (mapCocone (homFrom a) c)) := h
    change IsIso (eqToHom (congrArg (ECoend W) (homColumn_eq (H := H) a)) ≫
      coendArrow (mapCocone (homFrom a) c))
    exact IsIso.comp_isIso

open private colimitAction colimitAction_ι colimitAction_ι_assoc from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
open private naturality_iff isoOfComponents from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private theorem rotateThree (P Q R : V) :
    (α_ P Q R).hom ≫ P ◁ (β_ Q R).hom ≫ (β_ P (R ⊗ Q)).hom =
      (β_ P Q).hom ▷ R ≫ (β_ (Q ⊗ P) R).hom ≫ (α_ R Q P).inv := by
  apply (cancel_epi (α_ P Q R).inv).mp
  apply (cancel_mono (α_ R Q P).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [braiding_tensor_right_hom P R Q, braiding_tensor_left_hom Q P R]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (yang_baxter P Q R).symm

private theorem composition_natural {a b d y : K} {P : V} (l : P ⟶ b ⟶[V] y) :
    (α_ P (a ⟶[V] b) (d ⟶[V] a)).hom ≫ P ◁
        ((β_ (a ⟶[V] b) (d ⟶[V] a)).hom ≫ eComp V d a b) ≫
      (β_ P (d ⟶[V] b)).hom ≫ (d ⟶[V] b) ◁ l ≫ eComp V d b y =
    ((β_ P (a ⟶[V] b)).hom ≫ (a ⟶[V] b) ◁ l ≫ eComp V a b y) ▷ (d ⟶[V] a) ≫
      (β_ (a ⟶[V] y) (d ⟶[V] a)).hom ≫ eComp V d a y := by
  let Q := a ⟶[V] b
  let R := d ⟶[V] a
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    braiding_naturality_right_assoc P (eComp V d a b)]
  rw [braiding_naturality_left_assoc (eComp V a b y) (d ⟶[V] a),
    braiding_naturality_left_assoc ((a ⟶[V] b) ◁ l) (d ⟶[V] a)]
  rw [← whisker_exchange_assoc, ← e_assoc V d a b y,
    associator_inv_naturality_right_assoc]
  simpa only [Category.assoc] using congrArg (fun f : (P ⊗ Q) ⊗ R ⟶ (R ⊗ Q) ⊗ P ↦
    f ≫ (R ⊗ Q) ◁ l ≫ eComp V d a b ▷ (b ⟶[V] y) ≫ eComp V d b y)
    (rotateThree P Q R)

private abbrev coendedHomDiagram (W : EnrichedFunctor V Aᵒᵖ V) (H : EnrichedFunctor V A K) :=
  (coneDiagram H).comp V (WeightClass.colimitOperation W)

set_option maxHeartbeats 1200000 in
/-- The coend comparisons are enriched natural in the source of the hom. -/
private theorem homColimitMap_natural :
    StrictNaturality (coendedHomDiagram W H) (homFrom (op x))
      (fun a ↦ curry' (homColimitMap c a.unop)) := by
  apply (naturality_iff _).2
  intro a b
  let G := coneDiagram H
  let S := a ⟶[V] b
  change uncurry (G.map a b ≫ curry (colimitAction W (G.obj a) (G.obj b))) ≫
      homColimitMap c b.unop =
    homColimitMap c a.unop ▷ S ≫ uncurry (curry (eComp V (op x) a b))
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  apply EnrichedTensorCoend.tensor_hom_ext
  intro d
  rw [Category.assoc, ← whisker_exchange_assoc, colimitAction_ι_assoc]
  let P := W.obj (op d)
  let F := (G.obj a).toEnrichedFunctor
  let R := (G.obj b).toEnrichedFunctor
  let g : S ⟶ NaturalHom.obj F R := G.map a b
  change ((P ⊗ F.obj d) ◁ g) ≫ (α_ P (F.obj d) (NaturalHom.obj F R)).hom ≫
      P ◁ uncurry (NaturalHom.π F R d) ≫ inj W R d ≫ homColimitMap c b.unop = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  let e := eComp V (op (H.obj d)) a b
  have he : g ≫ NaturalHom.π F R d = curry e :=
    sectionsFunctor_map_π (doubleOpposite H) a b d
  rw [he, MonoidalClosed.uncurry_curry]
  change _ ≫ P ◁ e ≫ inj W ((coneDiagram H).obj (op b.unop)).toEnrichedFunctor d ≫
      homColimitMap c b.unop =
    (inj W ((coneDiagram H).obj (op a.unop)).toEnrichedFunctor d ▷ S) ≫
      homColimitMap c a.unop ▷ S ≫ eComp V (op x) a b
  rw [homColimitMap_ι c b.unop d, ← comp_whiskerRight_assoc, homColimitMap_ι c a.unop d]
  change _ ≫ (W.obj (op d)) ◁ eComp V (op (H.obj d)) a b ≫ _ =
    _ ≫ eComp V (op x) a b
  simp only [eComp_op_eq]
  exact composition_natural (leg c (op d))

end ColimitsInTheBase

section LimitsInTheBase

open private op_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

variable {U : EnrichedFunctor V A V} {H : EnrichedFunctor V A V} {b : V}
  (c : Cone U H b)

/-- The base morphism to the object of weighted families, induced by a cone. -/
private def limitArrow : b ⟶ NaturalHom.obj U H :=
  ((ForgetEnrichment.equivFunctor V Vᵒᵖ).map <|
    ((changeVertex_bijective _ (EnrichedTensorCoend.isLimit_cone U H) (op b)).surjective c).choose).unop

private theorem limitArrow_vertex :
    changeVertex (EnrichedTensorCoend.cone U H)
      ((ForgetEnrichment.equivInverse V Vᵒᵖ).map (limitArrow c).op) = c := by
  let f := ((changeVertex_bijective _ (EnrichedTensorCoend.isLimit_cone U H) (op b)).surjective c).choose
  have hf : changeVertex (EnrichedTensorCoend.cone U H) f = c :=
    ((changeVertex_bijective _ (EnrichedTensorCoend.isLimit_cone U H) (op b)).surjective c).choose_spec
  have h : (ForgetEnrichment.equivInverse V Vᵒᵖ).map (limitArrow c).op = f := by
    change ForgetEnrichment.homOf V (eHomEquiv V ((eHomEquiv V).symm
      (ForgetEnrichment.homTo V f))) = f
    rw [Equiv.apply_symm_apply, ForgetEnrichment.homOf_homTo]
  rw [h, hf]

private theorem limitArrow_isIso (hc : IsLimit c) : IsIso (limitArrow c) := by
  let p := EnrichedTensorCoend.cone U H
  have hp := EnrichedTensorCoend.isLimit_cone U H
  obtain ⟨e, he⟩ := EnrichedPointwise.universalVertexIso p hp c hc
  have hh := (changeVertex_bijective p hp (op b)).injective (he.trans (limitArrow_vertex c).symm)
  let E : ForgetEnrichment V Vᵒᵖ ≌ Vᵒᵖ := ForgetEnrichment.equiv V
  have hi : IsIso (E.inverse.map (limitArrow c).op) := by
    change IsIso ((ForgetEnrichment.equivInverse V Vᵒᵖ).map (limitArrow c).op)
    rw [← hh]
    infer_instance
  have : IsIso (limitArrow c).op := isIso_of_reflects_iso (limitArrow c).op E.inverse
  exact isIso_of_op (limitArrow c)

@[reassoc]
private theorem limitArrow_π (d : A) :
    limitArrow c ≫ NaturalHom.π U H d =
      curry ((β_ (U.obj d) b).hom ≫ uncurry (leg c d)) := by
  let k := limitArrow c
  let l := NaturalHom.obj U H
  have h := congrArg (fun s : Cone U H b ↦ leg s d) (limitArrow_vertex c)
  change leg (changeVertex (EnrichedTensorCoend.cone U H)
    ((ForgetEnrichment.equivInverse V Vᵒᵖ).map k.op)) d = _ at h
  rw [changeVertex_leg, EnrichedTensorCoend.cone_leg] at h
  change curry ((β_ l (U.obj d)).hom ≫ uncurry (NaturalHom.π U H d)) ≫
    enrichedPostcomp (op (H.obj d)) (Y := op l) (Z := op b) (curry' k) = _ at h
  rw [op_postcomp] at h
  change curry ((β_ l (U.obj d)).hom ≫ uncurry (NaturalHom.π U H d)) ≫
    eHomWhiskerRight V k (H.obj d) = leg c d at h
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight] at h
  apply MonoidalClosed.uncurry_injective
  change uncurry (k ≫ NaturalHom.π U H d) = uncurry (curry ((β_ (U.obj d) b).hom ≫ uncurry (leg c d)))
  rw [MonoidalClosed.uncurry_curry, ← h]
  change uncurry (k ≫ NaturalHom.π U H d) = (β_ (U.obj d) b).hom ≫
    uncurry (A := b) (X := H.obj d) (Y := U.obj d)
      (curry ((β_ l (U.obj d)).hom ≫ uncurry (NaturalHom.π U H d)) ≫ (MonoidalClosed.pre k).app _)
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, ← braiding_naturality_right_assoc]
  simp only [SymmetricCategory.symmetry_assoc]

open private postcomp_π isoOfComponents naturality_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

set_option maxHeartbeats 900000 in
/-- A comparison of two limiting cones is invertible at the vertex if
its maps on all diagram objects are invertible. -/
private theorem isIso_of_limitMaps
    {T : EnrichedFunctor V A K} {x : K} (p : Cone U T x)
    {F G : EnrichedFunctor V K V} (f : ∀ x, F.obj x ⟶ G.obj x)
    (hn : StrictNaturality F G (fun x ↦ curry' (f x)))
    (hi : ∀ d, IsIso (f (T.obj d)))
    (hF : IsLimit (mapCone F p)) (hG : IsLimit (mapCone G p)) :
    IsIso (f x) := by
  let S : StrictNatTrans F G := ⟨_, hn⟩
  have hT : StrictNaturality (T.comp V F) (T.comp V G) (fun d ↦ curry' (f (T.obj d))) :=
    (S.whiskerLeft T).naturality
  let e := isoOfComponents (F := T.comp V F) (G := T.comp V G) (fun d ↦ f (T.obj d)) hT hi
  let e' : StrictEnrichedFunctor.of (T.comp V F) ≅ StrictEnrichedFunctor.of (T.comp V G) :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  let k := eHomWhiskerLeft V (StrictEnrichedFunctor.of U) e'.hom
  have hk : IsIso k := by
    refine ⟨⟨eHomWhiskerLeft V (StrictEnrichedFunctor.of U) e'.inv, ?_, ?_⟩⟩
    · change eHomWhiskerLeft V (StrictEnrichedFunctor.of U) e'.hom ≫ _ = _
      rw [← eHomWhiskerLeft_comp, e'.hom_inv_id, eHomWhiskerLeft_id]
    · change _ ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of U) e'.hom = _
      rw [← eHomWhiskerLeft_comp, e'.inv_hom_id, eHomWhiskerLeft_id]
  have he : f x ≫ limitArrow (mapCone G p) = limitArrow (mapCone F p) ≫ k := by
    apply NaturalHom.hom_ext
    intro d
    change (f x ≫ limitArrow (mapCone G p)) ≫ NaturalHom.π U (T.comp V G) d =
      (limitArrow (mapCone F p) ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of U) e'.hom) ≫
        NaturalHom.π U (T.comp V G) d
    simp only [Category.assoc]
    rw [postcomp_π, limitArrow_π_assoc, limitArrow_π, mapCone_leg, mapCone_leg]
    have hcomp : uncurry' (e'.hom.app d) = f (T.obj d) :=
      MonoidalClosed.uncurry'_curry' _
    rw [hcomp]
    apply MonoidalClosed.uncurry_injective
    let l : U.obj d ⟶ x ⟶[V] T.obj d := leg p d
    change uncurry (f x ≫ curry ((β_ (U.obj d) (G.obj x)).hom ≫
        uncurry (l ≫ G.map x (T.obj d)))) =
      uncurry (curry ((β_ (U.obj d) (F.obj x)).hom ≫
        uncurry (l ≫ F.map x (T.obj d))) ≫ (ihom (U.obj d)).map (f (T.obj d)))
    rw [MonoidalClosed.uncurry_natural_right]
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc]
    rw [braiding_naturality_right_assoc, ← whisker_exchange_assoc,
      ← (naturality_iff f).1 hn x (T.obj d)]
  have hf := limitArrow_isIso _ hF
  have hg := limitArrow_isIso _ hG
  have : IsIso (f x ≫ limitArrow (mapCone G p)) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right (f x) (limitArrow (mapCone G p))

end LimitsInTheBase

section Closure

open private homFrom_preservesLimit dualSections_eq dualLegs preservesLimit_comp
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

variable {J : Type i} [EnrichedCategory V J]
  {U : EnrichedFunctor V J V} {T : EnrichedFunctor V J Kᵒᵖ} {b : K}

private theorem isLimit_of_same_legs {M : Type*} [EnrichedCategory V M]
    {T₁ T₂ : EnrichedFunctor V J M} (h : T₁ = T₂) {x : M}
    (p₁ : Cone U T₁ x) (p₂ : Cone U T₂ x) (he : ∀ j, HEq (leg p₁ j) (leg p₂ j))
    (hp : IsLimit p₁) : IsLimit p₂ := by
  subst T₂
  have heq : p₁ = p₂ := family_ext (fun j ↦ eq_of_heq (he j))
  exact heq ▸ hp

private theorem coneDiagram_preservesLimit (H : EnrichedFunctor V A K) :
    PreservesLimit (coneDiagram H) U T := by
  apply (preservesLimit_iff _ _ _).2
  intro b p hp
  apply (EnrichedPointwise.isLimit_iff_evaluation _).2
  intro d
  let E := NaturalHom.evaluation (V := V) (C := V) d
  let R := homFrom (V := V) (op (H.obj d))
  have he : ((T.comp V (coneDiagram H)).comp V E) = T.comp V R := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    rw [eqToHom_refl, Category.comp_id]
    change (T.map j k ≫ (coneDiagram H).map (T.obj j) (T.obj k)) ≫
      NaturalHom.π _ _ d = T.map j k ≫ R.map (T.obj j) (T.obj k)
    rw [Category.assoc]
    exact congrArg (T.map j k ≫ ·) (sectionsFunctor_map_π (doubleOpposite H) (T.obj j) (T.obj k) d)
  let q := mapCone R p
  have hq : IsLimit q := (preservesLimit_iff R U T).1 (homFrom_preservesLimit _ U T) b p hp
  refine isLimit_of_same_legs he.symm q (mapCone E (mapCone (coneDiagram H) p)) (fun j ↦ ?_) hq
  apply heq_of_eq
  change leg (mapCone R p) j = leg (mapCone E (mapCone (coneDiagram H) p)) j
  rw [mapCone_leg, mapCone_leg, mapCone_leg]
  change leg p j ≫ R.map b (T.obj j) =
    (leg p j ≫ (coneDiagram H).map b (T.obj j)) ≫ NaturalHom.π _ _ d
  rw [Category.assoc]
  exact congrArg (fun m : (b ⟶[V] T.obj j) ⟶ ((ihom (R.obj b)).obj (R.obj (T.obj j))) ↦
    leg p j ≫ m) (sectionsFunctor_map_π (doubleOpposite H) b (T.obj j) d).symm

/-- A colimit with weight in the class, of presentables, is presentable. -/
private theorem presentable_of_colimit (Φ : Class.{w,v,i} V)
    (hU : Φ J U) (r : SectionCone U T b) (hr : IsUniversal r)
    (h : ∀ j, Presentable Φ (T.obj j).unop) : Presentable Φ b := by
  intro A _ W hW H
  apply (preservesColimit_iff _ _ _).2
  intro x c hc
  let p : Cone U T (op b) := by
    change StrictNatTrans U (sections (doubleOpposite T) (op (op b)))
    exact (dualSections_eq T b).symm ▸ r
  have hpr (j : J) : leg r j = leg p j :=
    (eq_of_heq (leg_cast (dualSections_eq T b).symm r j)).symm
  have hp := (dualLegs r p hpr).1 hr
  let F := coendedHomDiagram W H
  let G := homFrom (V := V) (op x)
  have hpF : IsLimit (mapCone F p) := by
    apply (preservesLimit_iff F U T).1 _ (op b) p hp
    exact preservesLimit_comp (coneDiagram H) (WeightClass.colimitOperation W) U T
      (coneDiagram_preservesLimit H) ((WeightClass.presheafFlat_iff W Φ).1 hW U hU _)
  have hpG : IsLimit (mapCone G p) :=
    (preservesLimit_iff G U T).1 (homFrom_preservesLimit _ U T) (op b) p hp
  apply (homColimitMap_isIso_iff c b).1
  apply isIso_of_limitMaps p (F := F) (G := G) (fun a ↦ homColimitMap c a.unop)
    (homColimitMap_natural c) _ hpF hpG
  intro j
  apply (homColimitMap_isIso_iff c (T.obj j).unop).2
  exact (preservesColimit_iff _ _ _).1 (h j W hW H) x c hc

end Closure

section FullSubcategory

open private mapFamily_isUniversal_of_reference from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

variable {P : K → Prop} {W : EnrichedFunctor V A V}
  {T : EnrichedFunctor V A {x : K // P x}ᵒᵖ}

private abbrev ambientDiagram (T : EnrichedFunctor V A {x : K // P x}ᵒᵖ) :=
  T.comp V (opposite (fullInclusion P))

private theorem fullSections_eq (x : {x : K // P x}) :
    sections T x = sections (ambientDiagram T) x.val := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro d e
  change _ ≫ eqToHom rfl =
    (T.map d e ≫ 𝟙 ((T.obj e).unop.val ⟶[V] (T.obj d).unop.val)) ≫
      (homTo (V := V) x.val).map (op (T.obj d).unop.val) (op (T.obj e).unop.val)
  rw [eqToHom_refl, Category.comp_id]
  exact (congrArg (fun f : (d ⟶[V] e) ⟶ ((T.obj e).unop.val ⟶[V] (T.obj d).unop.val) ↦
    f ≫ (homTo (V := V) x.val).map (op (T.obj d).unop.val) (op (T.obj e).unop.val))
    (Category.comp_id (T.map d e))).symm

private def fullFamily (x : {x : K // P x})
    (c : SectionCone W (ambientDiagram T) x.val) : SectionCone W T x := by
  change StrictNatTrans W (sections T x)
  exact (fullSections_eq (T := T) x).symm ▸ c

private theorem fullLeg_cast (x : {x : K // P x})
    (c : SectionCone W (ambientDiagram T) x.val) (d : A) :
    leg (fullFamily x c) d = leg c d := by
  exact eq_of_heq (leg_cast (fullSections_eq (T := T) x).symm c d)

private theorem fullUniversal (x : {x : K // P x})
    (c : SectionCone W (ambientDiagram T) x.val) (hc : IsUniversal c) :
    IsUniversal (fullFamily x c) := by
  intro y
  let c' : SectionCone W T x := fullFamily x c
  obtain ⟨f, hf, hi⟩ := hc y.val
  let h := congrArg (homObj W) (fullSections_eq (T := T) y).symm
  let f' : (x ⟶[V] y) ⟶ homObj W (sections T y) := f ≫ eqToHom h
  refine ⟨f', fun d ↦ ?_, inferInstance⟩
  change (f ≫ eqToHom h) ≫ proj W (sections T y) d = component c' y d
  rw [Category.assoc]
  change f ≫ eqToHom (congrArg (NaturalHom.obj W) (fullSections_eq (T := T) y).symm) ≫
    NaturalHom.π W (sections T y) d = _
  rw [eq_of_heq (proj_cast (U := W) (fullSections_eq (T := T) y).symm d)]
  change f ≫ proj W (sections (ambientDiagram T) y.val) d = _
  rw [hf d]
  change curry (leg c d ▷ (x.val ⟶[V] y.val) ≫ eComp V (T.obj d).unop.val x.val y.val) =
    curry (leg c' d ▷ (x.val ⟶[V] y.val) ≫ eComp V (T.obj d).unop.val x.val y.val)
  rw [fullLeg_cast x c]

/-- A full subcategory closed under ambient colimits has these colimits and
its inclusion preserves them. -/
private theorem fullCocomplete (Φ : Class.{w,v,i} V) (P : K → Prop)
    (h : ∀ {D : Type i} [EnrichedCategory V D] (U : EnrichedFunctor V D V),
      Φ D U → ∀ H : EnrichedFunctor V D {x : K // P x}ᵒᵖ,
      ∃ (x : K) (_hx : P x) (c : SectionCone U (ambientDiagram H) x), IsUniversal c) :
    Cocomplete Φ {x : K // P x} ∧ Cocontinuous Φ (fullInclusion P) := by
  have hex {D : Type i} [EnrichedCategory V D] (U : EnrichedFunctor V D V)
      (hU : Φ D U) (H : EnrichedFunctor V D {x : K // P x}ᵒᵖ) :
      ∃ (x : {x : K // P x}) (c : SectionCone U H x), IsUniversal c ∧
        IsUniversal (mapFamily (fullInclusion P) c) := by
    obtain ⟨x, hx, c, hc⟩ := h U hU H
    let x' : {x : K // P x} := ⟨x, hx⟩
    let c' : SectionCone U H x' := fullFamily x' c
    refine ⟨x', c', fullUniversal x' c hc, ?_⟩
    suffices he : mapFamily (fullInclusion P) c' = c by rw [he]; exact hc
    apply family_ext
    intro d
    change leg (mapFamily (fullInclusion P) c') d = leg c d
    rw [mapFamily_leg]
    change leg c' d ≫ 𝟙 _ = leg c d
    rw [Category.comp_id, fullLeg_cast x' c]
  constructor
  · intro D _ U hU H
    obtain ⟨x, c, hc, _⟩ := hex U hU H
    exact ⟨x, c, hc⟩
  · intro D _ U hU H y c hc
    obtain ⟨x, r, hr, hm⟩ := hex U hU H
    exact ⟨mapFamily (fullInclusion P) c,
      mapFamily_isUniversal_of_reference r (fullInclusion P) hr hm c hc,
      mapFamily_leg (fullInclusion P) c⟩

end FullSubcategory

open private unDoubleTarget contractIndex contractFamily contractFamily_universal
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

/-- Small presheaf-weighted colimits also give the section-form colimits. -/
private theorem smallSections (hK : SmallWeightedCocomplete (V := V) K)
    (U : EnrichedFunctor V A V) (T : EnrichedFunctor V A Kᵒᵖ) :
    ∃ (b : K) (p : SectionCone U T b), IsUniversal p := by
  let H := unDoubleTarget (opposite T)
  obtain ⟨b, c, hc⟩ := hK (liftWeight U) H
  have hU : contractIndex (liftWeight U) = U := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    rw [eqToHom_refl, Category.comp_id]
    rfl
  have hT : contractIndex (opposite H) = T := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    rw [eqToHom_refl, Category.comp_id]
    rfl
  have h : ∃ (b : K) (p : SectionCone (contractIndex (liftWeight U))
      (contractIndex (opposite H)) b), IsUniversal p :=
    ⟨b, contractFamily c, contractFamily_universal c hc⟩
  rw [hU, hT] at h
  exact h

/-- Closure of the full subcategory of presentables, conditional on the
small arity existence theorem. -/
theorem presentableColimits_conditional :
    WeightedArityExistenceSpec.ArityExistence.{w,v,i,u} →
      PresentableColimits.{w,v,i,u} := by
  intro hExistence V _ _ _ K _ Φ hl hs ha hb
  apply fullCocomplete Φ (Presentable Φ)
  intro J _ U hU T
  obtain ⟨b, p, hp⟩ := smallSections (hExistence Φ hl hs ha hb).1 U (ambientDiagram T)
  have hj (j : J) : Presentable Φ ((ambientDiagram T).obj j).unop :=
    (T.obj j).unop.property
  exact ⟨b, presentable_of_colimit Φ hU p hp hj, p, hp⟩

section AbsoluteComparison

variable {U : EnrichedFunctor V Aᵒᵖ V} {W : EnrichedFunctor V A V}

local notation "presentation" => EnrichedTensorCoendSpec.presentation

private theorem swappedInjections_balanced (c d : A) :
    (presentation U W).fst (c,d) ≫
      (β_ (U.obj (op c)) (W.obj c)).hom ≫ inj (liftWeight W) U (op c) =
    (presentation U W).snd (c,d) ≫
      (β_ (U.obj (op d)) (W.obj d)).hom ≫ inj (liftWeight W) U (op d) := by
  let P := U.obj (op d)
  let Q := U.obj (op c)
  let R := c ⟶[V] d
  let X := W.obj c
  let Y := W.obj d
  let f : P ⊗ R ⟶ Q := uncurry (U.map (op d) (op c))
  let g : X ⊗ R ⟶ Y := uncurry (W.map c d)
  let s : (P ⊗ R) ⊗ X ⟶ (X ⊗ R) ⊗ P :=
    (β_ (P ⊗ R) X).hom ≫ X ◁ (β_ P R).hom ≫ (α_ X R P).inv
  have h := EnrichedTensorCoend.condition (liftWeight W) U (op d, op c)
  change g ▷ P ≫ inj (liftWeight W) U (op d) =
    ((α_ X R P).hom ≫ X ◁ ((β_ R P).hom ≫ f)) ≫ inj (liftWeight W) U (op c) at h
  rw [Category.assoc] at h
  change f ▷ X ≫ (β_ Q X).hom ≫ inj (liftWeight W) U (op c) =
    ((α_ P R X).hom ≫ P ◁ ((β_ R X).hom ≫ g)) ≫ (β_ P Y).hom ≫ inj (liftWeight W) U (op d)
  rw [Category.assoc]
  calc
    _ = s ≫ (α_ X R P).hom ≫ X ◁ ((β_ R P).hom ≫ f) ≫ inj (liftWeight W) U (op c) := by
      dsimp only [s]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        SymmetricCategory.symmetry_assoc, braiding_naturality_left_assoc]
    _ = s ≫ g ▷ P ≫ inj (liftWeight W) U (op d) := by rw [← h]
    _ = _ := by
      simp only [s, Category.assoc, whiskerLeft_comp,
        braiding_naturality_right_assoc P g]
      have hs := rotateThree P R X
      rw [braiding_naturality_left_assoc] at hs
      simpa only [Category.assoc] using congrArg (fun f : (P ⊗ R) ⊗ X ⟶ (X ⊗ R) ⊗ P ↦
        f ≫ g ▷ P ≫ inj (liftWeight W) U (op d)) hs.symm

/-- Interchanging the weight with the diagram in the opposite indexing category. -/
private def swapCoend : ECoend U W ⟶ ECoend (liftWeight W) U :=
  EnrichedTensorCoend.desc
    (fun d ↦ (β_ (U.obj (op d)) (W.obj d)).hom ≫ inj (liftWeight W) U (op d))
    (fun p ↦ by simpa only [Category.assoc] using swappedInjections_balanced (U := U) (W := W) p.1 p.2)

@[reassoc]
private theorem swapCoend_ι (d : A) :
    inj U W d ≫ swapCoend (U := U) (W := W) =
      (β_ (U.obj (op d)) (W.obj d)).hom ≫ inj (liftWeight W) U (op d) :=
  EnrichedTensorCoend.ι_desc _ _ d

/-- The dual of a weighted cone on the opposite diagram, with reindexed weight. -/
private def oppositeCocone {H : EnrichedFunctor V A K} {x : K} (c : Cone W H x) :
    Cocone (liftWeight W) (opposite H) (op x) :=
  ofLegs (a := fun d ↦ leg c d.unop.unop) (fun d e ↦ leg_natural c d.unop.unop e.unop.unop)

private theorem oppositeCocone_leg {H : EnrichedFunctor V A K} {x : K}
    (c : Cone W H x) (d : A) : leg (oppositeCocone c) (op (op d)) = leg c d :=
  ofLegs_leg _ _

private theorem oppositeCocone_column {H : EnrichedFunctor V A K} (y : K) :
    (opposite H).comp V (homFrom (op y)) = nervePresheaf H y := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro d e
  rw [eqToHom_refl, Category.comp_id]
  rfl

private def coneCoendArrow {H : EnrichedFunctor V A K} {x : K} (c : Cone W H x) (y : K) :
    ECoend (liftWeight W) (nervePresheaf H y) ⟶ (x ⟶[V] y) :=
  eqToHom (congrArg (ECoend (liftWeight W)) (oppositeCocone_column (H := H) y).symm) ≫
    coendArrow (mapCocone (homFrom (op y)) (oppositeCocone c))

set_option maxHeartbeats 800000 in
@[reassoc]
private theorem coneCoendArrow_ι {H : EnrichedFunctor V A K} {x : K}
    (c : Cone W H x) (y : K) (d : A) :
    inj (liftWeight W) (nervePresheaf H y) (op d) ≫ coneCoendArrow c y =
      leg c d ▷ (H.obj d ⟶[V] y) ≫ eComp V x (H.obj d) y := by
  dsimp only [coneCoendArrow]
  rw [← Category.assoc, eq_of_heq (coend_cast_ι (oppositeCocone_column (H := H) y).symm (op d)),
    coendArrow_ι, mapCocone_leg, oppositeCocone_leg]
  let P := W.obj d
  let R := H.obj d ⟶[V] y
  let l : P ⟶ (x ⟶[V] H.obj d) := leg c d
  change (β_ P R).hom ≫ uncurry (l ≫ curry (eComp V (op y) (op (H.obj d)) (op x))) =
    l ▷ R ≫ eComp V x (H.obj d) y
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, eComp_op_eq]
  change (β_ P R).hom ≫ R ◁ l ≫ (β_ R (x ⟶[V] H.obj d)).hom ≫
    eComp V x (H.obj d) y = _
  rw [braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]

private theorem strictNaturality_isNatural {D : Type i} [EnrichedCategory V D]
    {P Q : EnrichedFunctor V D V} (a : StrictNatTrans P Q) :
    IsNatural P Q a.app := by
  have h := NaturalHom.naturality_of_hom (NaturalHom.strictEquiv P Q a)
  simpa only [NaturalHom.strictEquiv_π] using h

/-- The ordinary map on a coend induced by a strict transformation of diagrams. -/
private def coendMap {D : Type i} [EnrichedCategory V D] (T : EnrichedFunctor V Dᵒᵖ V)
    {P Q : EnrichedFunctor V D V} (a : StrictNatTrans P Q) :
    ECoend T P ⟶ ECoend T Q :=
  (ρ_ (ECoend T P)).inv ≫ EnrichedPointwise.coendTensorMap T a.app (strictNaturality_isNatural a)

@[reassoc]
private theorem coendMap_ι {D : Type i} [EnrichedCategory V D] (T : EnrichedFunctor V Dᵒᵖ V)
    {P Q : EnrichedFunctor V D V} (a : StrictNatTrans P Q) (d : D) :
    inj T P d ≫ coendMap T a = (T.obj (op d) ◁ uncurry' (a.app d)) ≫ inj T Q d := by
  let f : T.obj (op d) ⊗ P.obj d ⟶ ECoend T P := inj T P d
  change f ≫ (ρ_ (ECoend T P)).inv ≫
      EnrichedPointwise.coendTensorMap T a.app (strictNaturality_isNatural a) = _
  rw [rightUnitor_inv_naturality_assoc f]
  rw [EnrichedPointwise.ι_coendTensorMap T a.app (strictNaturality_isNatural a) d]
  rw [MonoidalClosed.uncurry', whiskerLeft_comp_assoc]
  monoidal

variable {L : Type z} [EnrichedCategory V L]

set_option maxHeartbeats 900000 in
/-- The composition arrow on the coend is compatible with the hom action
of any enriched functor. -/
private theorem mapCompositionCoend {H : EnrichedFunctor V A K} {a : K}
    (c : Cocone U H a) (p : Cone W H a) (F : EnrichedFunctor V K L) :
    coendMap (liftWeight W) (mapCocone F c) ≫ coneCoendArrow (mapCone F p) (F.obj a) =
      coendMap (liftWeight W) c ≫ coneCoendArrow p a ≫ F.map a a := by
  apply EnrichedTensorCoend.hom_ext
  intro d
  change inj (liftWeight W) U (op d.unop) ≫ _ = inj (liftWeight W) U (op d.unop) ≫ _
  simp only [coendMap_ι_assoc]
  rw [coneCoendArrow_ι, coneCoendArrow_ι_assoc]
  change (W.obj d.unop ◁ leg (mapCocone F c) (op d.unop)) ≫
      leg (mapCone F p) d.unop ▷ _ ≫ _ =
    (W.obj d.unop ◁ leg c (op d.unop)) ≫ leg p d.unop ▷ _ ≫ _ ≫ _
  rw [mapCocone_leg, mapCone_leg]
  let j := d.unop
  let r : W.obj j ⟶ a ⟶[V] H.obj j := leg p j
  let l : U.obj (op j) ⟶ H.obj j ⟶[V] a := leg c (op j)
  change W.obj j ◁ (l ≫ F.map (H.obj j) a) ≫ (r ≫ F.map a (H.obj j)) ▷ _ ≫
      eComp V (F.obj a) (F.obj (H.obj j)) (F.obj a) =
    W.obj j ◁ l ≫ r ▷ _ ≫ eComp V a (H.obj j) a ≫ F.map a a
  rw [F.map_comp]
  simp only [← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

private theorem evaluationCone_leg (I : EnrichedFunctor V A K) (a : K) (d : A) :
    leg (evaluationCone I a) d = 𝟙 (a ⟶[V] I.obj d) := by
  have h := MonoidalClosed.curry'_id (a ⟶[V] I.obj d)
  exact (congrArg uncurry' h).symm.trans (MonoidalClosed.uncurry'_curry' _)

private theorem identityCoendMap {D : Type i} [EnrichedCategory V D]
    (T : EnrichedFunctor V Dᵒᵖ V) (P : EnrichedFunctor V D V) :
    coendMap T (EnrichedBasicsSpec.id P) = 𝟙 (ECoend T P) := by
  apply EnrichedTensorCoend.hom_ext
  intro d
  rw [coendMap_ι, Category.comp_id]
  have h := MonoidalClosed.curry'_id (P.obj d)
  change T.obj (op d) ◁ uncurry' (MonoidalClosed.id (P.obj d)) ≫ inj T P d = _
  rw [← h, MonoidalClosed.uncurry'_curry', whiskerLeft_id, Category.id_comp]

/-- The unit as a map into the coend in the variance used by the comparison inverse. -/
private theorem oppositeCompositionUnit (Φ : Class.{w,v,i} V)
    (I : EnrichedFunctor V A K) (a : K) (ha : Presentable Φ a)
    (hf : Flat Φ (nervePresheaf I a)) (hc : IsColimit (evaluationCocone I a)) :
    ∃ k : 𝟙_ V ⟶ ECoend (liftWeight (limitWeight I a)) (nervePresheaf I a),
      k ≫ coneCoendArrow (evaluationCone I a) a = eId V a := by
  obtain ⟨q, k, _, hk, hq⟩ := compositionCoendUnit Φ I a ha hf hc
  let U := nervePresheaf I a
  let W := limitWeight I a
  let e : I.comp V (homFrom a) = W := (homColumn_eq (H := I) a).symm
  let f : ECoend U (I.comp V (homFrom a)) ⟶ ECoend U W := eqToHom (congrArg (ECoend U) e)
  let g : ECoend U W ⟶ ECoend (liftWeight W) U := swapCoend
  let r := evaluationCone I a
  have hh : f ≫ g ≫ coneCoendArrow r a = q := by
    apply EnrichedTensorCoend.hom_ext
    intro d
    change inj U (I.comp V (homFrom a)) d ≫ f ≫ g ≫ coneCoendArrow r a = _
    rw [← Category.assoc]
    change (inj U (I.comp V (homFrom a)) d ≫ eqToHom (congrArg (ECoend U) e)) ≫
      swapCoend (U := U) (W := W) ≫ coneCoendArrow r a = _
    rw [eq_of_heq (coend_cast_ι e d), swapCoend_ι_assoc, coneCoendArrow_ι, hq d]
    change (β_ (I.obj d ⟶[V] a) (a ⟶[V] I.obj d)).hom ≫
      leg (evaluationCone I a) d ▷ (I.obj d ⟶[V] a) ≫ eComp V a (I.obj d) a = _
    rw [evaluationCone_leg]
    change (β_ (I.obj d ⟶[V] a) (a ⟶[V] I.obj d)).hom ≫
      𝟙 (a ⟶[V] I.obj d) ▷ (I.obj d ⟶[V] a) ≫ eComp V a (I.obj d) a = _
    rw [id_whiskerRight, Category.id_comp]
  refine ⟨k ≫ f ≫ g, ?_⟩
  rw [Category.assoc, Category.assoc, hh, hk]

variable {H : EnrichedFunctor V A K} {a : K}

private abbrev comparisonObject (H : EnrichedFunctor V A K) (U : EnrichedFunctor V Aᵒᵖ V)
    (y : K) := NaturalHom.obj U (nervePresheaf H y)

/-- Evaluation using the opposite coend and the legs of the covariant cone. -/
private def coendEvaluation (p : Cone W H a) (y : K) :
    ECoend (liftWeight W) U ⊗ comparisonObject H U y ⟶ (a ⟶[V] y) :=
  EnrichedPointwise.coendTensorMap (liftWeight W) (NaturalHom.π U (nervePresheaf H y))
    (NaturalHom.naturality U (nervePresheaf H y)) ≫ coneCoendArrow p y

set_option maxHeartbeats 800000 in
@[reassoc]
private theorem coendEvaluation_ι (p : Cone W H a) (y : K) (d : A) :
    (inj (liftWeight W) U (op d) ▷ comparisonObject H U y) ≫ coendEvaluation p y =
      (α_ (W.obj d) (U.obj (op d)) (comparisonObject H U y)).hom ≫
        W.obj d ◁ uncurry (NaturalHom.π U (nervePresheaf H y) (op d)) ≫
        leg p d ▷ (H.obj d ⟶[V] y) ≫ eComp V a (H.obj d) y := by
  unfold coendEvaluation
  rw [← Category.assoc,
    EnrichedPointwise.ι_coendTensorMap (liftWeight W) _ _ (op d), Category.assoc, Category.assoc,
    coneCoendArrow_ι p y d]
  rfl

private abbrev compositionArrow (c : Cocone U H a) (p : Cone W H a) :=
  coendMap (liftWeight W) c ≫ coneCoendArrow p a

@[reassoc]
private theorem compositionArrow_ι (c : Cocone U H a) (p : Cone W H a) (d : A) :
    inj (liftWeight W) U (op d) ≫ compositionArrow c p =
      (leg p d ⊗ₘ leg c (op d)) ≫ eComp V a (H.obj d) a := by
  change inj (liftWeight W) U (op d) ≫ coendMap (liftWeight W) c ≫ coneCoendArrow p a = _
  rw [coendMap_ι_assoc (liftWeight W) c (op d), coneCoendArrow_ι p a d]
  change W.obj d ◁ leg c (op d) ≫ leg p d ▷ (H.obj d ⟶[V] a) ≫
    eComp V a (H.obj d) a = _
  rw [tensorHom_def', Category.assoc]
  rfl

set_option maxHeartbeats 1000000 in
private theorem evaluation_comparison (c : Cocone U H a) (p : Cone W H a) (y : K) :
    ECoend (liftWeight W) U ◁ comparison c y ≫ coendEvaluation p y =
      compositionArrow c p ▷ (a ⟶[V] y) ≫ eComp V a a y := by
  apply EnrichedTensorCoend.tensor_hom_ext
  intro d
  let j := d.unop
  let C := ECoend (liftWeight W) U
  let S := a ⟶[V] y
  let Z := comparisonObject H U y
  let P := W.obj j
  let Q := U.obj (op j)
  let ι : P ⊗ Q ⟶ C := inj (liftWeight W) U (op j)
  let t : S ⟶ Z := comparison c y
  change (ι ▷ S) ≫ C ◁ t ≫ coendEvaluation p y =
    (ι ▷ S) ≫ compositionArrow c p ▷ S ≫ eComp V a a y
  rw [← whisker_exchange_assoc, coendEvaluation_ι p y j, ← comp_whiskerRight_assoc,
    compositionArrow_ι c p j]
  change ((P ⊗ Q) ◁ t) ≫ (α_ P Q Z).hom ≫
      P ◁ uncurry (NaturalHom.π U (nervePresheaf H y) (op j)) ≫
      leg p j ▷ (H.obj j ⟶[V] y) ≫ eComp V a (H.obj j) y = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_natural_left]
  have ht : t ≫ NaturalHom.π U (nervePresheaf H y) (op j) =
      curry (leg c (op j) ▷ S ≫ eComp V (H.obj j) a y) := comparison_spec c y (op j)
  rw [ht, MonoidalClosed.uncurry_curry]
  let r : P ⟶ (a ⟶[V] H.obj j) := leg p j
  let l : Q ⟶ (H.obj j ⟶[V] a) := leg c (op j)
  let X := a ⟶[V] H.obj j
  let Y := H.obj j ⟶[V] a
  change (α_ P Q S).hom ≫ P ◁ (l ▷ S ≫ eComp V (H.obj j) a y) ≫
      r ▷ (H.obj j ⟶[V] y) ≫ eComp V a (H.obj j) y =
    (((r ⊗ₘ l) ≫ eComp V a (H.obj j) a) ▷ S) ≫ eComp V a a y
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, e_assoc' V a (H.obj j) a y]
  rw [tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc]
  rfl

/-- The unit gives a left inverse of the canonical hom comparison. -/
private def comparisonInverse (p : Cone W H a) (y : K)
    (k : 𝟙_ V ⟶ ECoend (liftWeight W) U) : comparisonObject H U y ⟶ (a ⟶[V] y) :=
  (λ_ (comparisonObject H U y)).inv ≫ k ▷ comparisonObject H U y ≫ coendEvaluation p y

private theorem comparison_inverse_left (c : Cocone U H a) (p : Cone W H a) (y : K)
    (k : 𝟙_ V ⟶ ECoend (liftWeight W) U) (hk : k ≫ compositionArrow c p = eId V a) :
    comparison c y ≫ comparisonInverse p y k = 𝟙 (a ⟶[V] y) := by
  unfold comparisonInverse
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, evaluation_comparison c p y,
    ← comp_whiskerRight_assoc, hk, e_id_comp]

open private naturality_uncurry swapLast swapLast_braid from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend

set_option maxHeartbeats 800000 in
/-- Naturality of the parameterized family after closed transposition. -/
private theorem comparisonFamily_action (y : K) (j d : A) :
    (β_ (j ⟶[V] d) (U.obj (op d))).hom ▷ comparisonObject H U y ≫
      uncurry (U.map (op d) (op j)) ▷ comparisonObject H U y ≫
      uncurry (NaturalHom.π U (nervePresheaf H y) (op j)) =
    (α_ (j ⟶[V] d) (U.obj (op d)) (comparisonObject H U y)).hom ≫
      (j ⟶[V] d) ◁ uncurry (NaturalHom.π U (nervePresheaf H y) (op d)) ≫
      H.map j d ▷ (H.obj d ⟶[V] y) ≫ eComp V (H.obj j) (H.obj d) y := by
  let G := nervePresheaf H y
  let P := U.obj (op d)
  let X := H.obj d ⟶[V] y
  let R := j ⟶[V] d
  let Z := comparisonObject H U y
  let f := NaturalHom.π U G (op d)
  let g := NaturalHom.π U G (op j)
  have hn := (naturality_uncurry (U.map (op d) (op j)) (G.map (op d) (op j)) f g).1
    (NaturalHom.naturality U G (op d) (op j))
  change (β_ R P).hom ▷ Z ≫ uncurry (U.map (op d) (op j)) ▷ Z ≫ uncurry g =
    (α_ R P Z).hom ≫ R ◁ uncurry f ≫ H.map j d ▷ X ≫ eComp V (H.obj j) (H.obj d) y
  rw [hn]
  have hmap : uncurry (G.map (op d) (op j)) =
      (β_ X R).hom ≫ H.map j d ▷ X ≫ eComp V (H.obj j) (H.obj d) y := by
    change uncurry (H.map j d ≫ curry (eComp V (op y) (op (H.obj d)) (op (H.obj j)))) = _
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, eComp_op_eq]
    change X ◁ H.map j d ≫ (β_ X (H.obj j ⟶[V] H.obj d)).hom ≫
      eComp V (H.obj j) (H.obj d) y = _
    rw [braiding_naturality_right_assoc]
  rw [hmap]
  let m : P ⊗ Z ⟶ X := uncurry f
  change (β_ R P).hom ▷ Z ≫ (swapLast P R Z).hom ≫
      m ▷ R ≫ (β_ X R).hom ≫ H.map j d ▷ X ≫ eComp V (H.obj j) (H.obj d) y =
    (α_ R P Z).hom ≫ R ◁ m ≫ H.map j d ▷ X ≫ eComp V (H.obj j) (H.obj d) y
  rw [braiding_naturality_left_assoc m R, ← Category.assoc (swapLast P R Z).hom,
    swapLast_braid, Category.assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry,
    id_whiskerRight, Category.id_comp]

/-- The hom-object pairing for the fully faithful arity inclusion. -/
private def arityPairing (I : EnrichedFunctor V A K) (a : K)
    (hI : EnrichedBasicsSpec.fullyFaithful I) (j d : A) :
    (I.obj j ⟶[V] a) ⊗ (a ⟶[V] I.obj d) ⟶ (j ⟶[V] d) :=
  have : IsIso (I.map j d) := hI j d
  eComp V (I.obj j) a (I.obj d) ≫ inv (I.map j d)

omit [EnrichedBase V] in
@[reassoc]
private theorem arityPairing_map (I : EnrichedFunctor V A K) (a : K)
    (hI : EnrichedBasicsSpec.fullyFaithful I) (j d : A) :
    arityPairing I a hI j d ≫ I.map j d = eComp V (I.obj j) a (I.obj d) := by
  have : IsIso (I.map j d) := hI j d
  simp only [arityPairing, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 600000 in
private theorem arityPairing_action (I : EnrichedFunctor V A K) (a : K)
    (hI : EnrichedBasicsSpec.fullyFaithful I) (j d : A) :
    arityPairing I a hI j d ▷ (I.obj d ⟶[V] a) ≫
      (β_ (j ⟶[V] d) (I.obj d ⟶[V] a)).hom ≫
      uncurry ((nervePresheaf I a).map (op d) (op j)) =
    (α_ (I.obj j ⟶[V] a) (a ⟶[V] I.obj d) (I.obj d ⟶[V] a)).hom ≫
      (I.obj j ⟶[V] a) ◁ eComp V a (I.obj d) a ≫ eComp V (I.obj j) a a := by
  let P := I.obj j ⟶[V] a
  let X := I.obj d ⟶[V] a
  let R := j ⟶[V] d
  let S := I.obj j ⟶[V] I.obj d
  let f := arityPairing I a hI j d
  change f ▷ X ≫ (β_ R X).hom ≫
    uncurry (I.map j d ≫ curry (eComp V (op a) (op (I.obj d)) (op (I.obj j)))) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, eComp_op_eq]
  change f ▷ X ≫ (β_ R X).hom ≫ X ◁ I.map j d ≫ (β_ X S).hom ≫
      eComp V (I.obj j) (I.obj d) a = _
  rw [braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc, ← comp_whiskerRight_assoc,
    arityPairing_map, e_assoc']

open private comp_three from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

set_option maxHeartbeats 1200000 in
/-- On one coend summand, the pairing through the vertex replaces the two
image legs. The naturality equation then moves evaluation to the tested arity. -/
private theorem evaluation_pairing (c : Cocone U H a) (p : Cone W H a) (y : K) (j d : A)
    (e : U.obj (op j) ⊗ W.obj d ⟶ (j ⟶[V] d))
    (he : e ≫ H.map j d = (leg c (op j) ⊗ₘ leg p d) ≫ eComp V (H.obj j) a (H.obj d)) :
    U.obj (op j) ◁ ((inj (liftWeight W) U (op d) ▷ comparisonObject H U y) ≫ coendEvaluation p y) ≫
      leg c (op j) ▷ (a ⟶[V] y) ≫ eComp V (H.obj j) a y =
    (α_ (U.obj (op j)) (W.obj d ⊗ U.obj (op d)) (comparisonObject H U y)).inv ≫
      (((α_ (U.obj (op j)) (W.obj d) (U.obj (op d))).inv ≫
        e ▷ U.obj (op d) ≫ (β_ (j ⟶[V] d) (U.obj (op d))).hom ≫
          uncurry (U.map (op d) (op j))) ▷ comparisonObject H U y) ≫
      uncurry (NaturalHom.π U (nervePresheaf H y) (op j)) := by
  let P := U.obj (op j)
  let B := W.obj d
  let Q := U.obj (op d)
  let R := j ⟶[V] d
  let Z := comparisonObject H U y
  let X := H.obj d ⟶[V] y
  let S := a ⟶[V] y
  let m : Q ⊗ Z ⟶ X := uncurry (NaturalHom.π U (nervePresheaf H y) (op d))
  let n : P ⊗ Z ⟶ (H.obj j ⟶[V] y) := uncurry (NaturalHom.π U (nervePresheaf H y) (op j))
  let f : P ⟶ (H.obj j ⟶[V] a) := leg c (op j)
  let g : B ⟶ (a ⟶[V] H.obj d) := leg p d
  rw [coendEvaluation_ι]
  change P ◁ ((α_ B Q Z).hom ≫ B ◁ m ≫ g ▷ X ≫ eComp V a (H.obj d) y) ≫
    f ▷ S ≫ eComp V (H.obj j) a y = _
  rw [← tensorHom_def'_assoc g m, whiskerLeft_comp_assoc,
    ← tensorHom_def'_assoc f ((g ⊗ₘ m) ≫ eComp V a (H.obj d) y)]
  calc
    _ = P ◁ (α_ B Q Z).hom ≫ (α_ P B (Q ⊗ Z)).inv ≫
        (((f ⊗ₘ g) ≫ eComp V (H.obj j) a (H.obj d)) ⊗ₘ m) ≫ eComp V (H.obj j) (H.obj d) y := by
      rw [← comp_three f g m, Iso.inv_hom_id_assoc]
    _ = P ◁ (α_ B Q Z).hom ≫ (α_ P B (Q ⊗ Z)).inv ≫
        e ▷ (Q ⊗ Z) ≫ R ◁ m ≫ H.map j d ▷ X ≫ eComp V (H.obj j) (H.obj d) y := by
      have he' : e ≫ H.map j d = (f ⊗ₘ g) ≫ eComp V (H.obj j) a (H.obj d) := he
      rw [← he', ← whiskerRight_comp_tensorHom_assoc, tensorHom_def', Category.assoc]
    _ = P ◁ (α_ B Q Z).hom ≫ (α_ P B (Q ⊗ Z)).inv ≫
        e ▷ (Q ⊗ Z) ≫ (α_ R Q Z).inv ≫ (β_ R Q).hom ▷ Z ≫
        uncurry (U.map (op d) (op j)) ▷ Z ≫ n := by
      have hn := comparisonFamily_action (H := H) (U := U) y j d
      change (β_ R Q).hom ▷ Z ≫ uncurry (U.map (op d) (op j)) ▷ Z ≫ n =
        (α_ R Q Z).hom ≫ R ◁ m ≫ H.map j d ▷ X ≫ eComp V (H.obj j) (H.obj d) y at hn
      rw [hn, Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [associator_inv_naturality_left_assoc e Q Z]
      simp only [comp_whiskerRight, Category.assoc]
      monoidal

set_option maxHeartbeats 1600000 in
/-- The identity relation for the weights identifies evaluation after comparison
with the action of the source hom-object on each leg. -/
private theorem evaluation_pairing_coend
    {L : Type z} [EnrichedCategory V L] {I : EnrichedFunctor V A K} {a : K}
    (hI : EnrichedBasicsSpec.fullyFaithful I)
    {H : EnrichedFunctor V A L} {b y : L}
    (c : Cocone (nervePresheaf I a) H b) (p : Cone (limitWeight I a) H b)
    (hpair : ∀ j d : A, arityPairing I a hI j d ≫ H.map j d =
      (leg c (op j) ⊗ₘ leg p d) ≫ eComp V (H.obj j) b (H.obj d))
    (j : A) :
    (I.obj j ⟶[V] a) ◁ coendEvaluation p y ≫
      leg c (op j) ▷ (b ⟶[V] y) ≫ eComp V (H.obj j) b y =
    (α_ (I.obj j ⟶[V] a) (ECoend (liftWeight (limitWeight I a)) (nervePresheaf I a))
      (comparisonObject H (nervePresheaf I a) y)).inv ≫
      (((I.obj j ⟶[V] a) ◁ coneCoendArrow (evaluationCone I a) a ≫
        eComp V (I.obj j) a a) ▷ comparisonObject H (nervePresheaf I a) y) ≫
      uncurry (NaturalHom.π (nervePresheaf I a) (nervePresheaf H y) (op j)) := by
  let U := nervePresheaf I a
  let W := limitWeight I a
  let C := ECoend (liftWeight W) U
  let P := I.obj j ⟶[V] a
  let Z := comparisonObject H U y
  let σ (X : V) := (α_ X P Z).symm ≪≫ whiskerRightIso (β_ X P) Z ≪≫ α_ P X Z
  let l : P ⟶ (H.obj j ⟶[V] b) := leg c (op j)
  let q : C ⟶ (a ⟶[V] a) := coneCoendArrow (evaluationCone I a) a
  let m : P ⊗ Z ⟶ (H.obj j ⟶[V] y) :=
    uncurry (NaturalHom.π U (nervePresheaf H y) (op j))
  let t : P ⊗ C ⟶ P := P ◁ q ≫ eComp V (I.obj j) a a
  change P ◁ coendEvaluation p y ≫ l ▷ (b ⟶[V] y) ≫ eComp V (H.obj j) b y =
    (α_ P C Z).inv ≫ t ▷ Z ≫ m
  apply (cancel_epi (σ C).hom).mp
  apply EnrichedTensorCoend.tensor_hom_ext
  intro d
  let B := W.obj d.unop
  let Q := U.obj d
  let f : B ⊗ Q ⟶ C := inj (liftWeight W) U d
  have hn : f ▷ (P ⊗ Z) ≫ (σ C).hom = (σ (B ⊗ Q)).hom ≫ P ◁ (f ▷ Z) := by
    simp only [σ, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_left, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle P f Z]
  change f ▷ (P ⊗ Z) ≫ (σ C).hom ≫ P ◁ coendEvaluation p y ≫
      l ▷ (b ⟶[V] y) ≫ eComp V (H.obj j) b y =
    f ▷ (P ⊗ Z) ≫ (σ C).hom ≫ (α_ P C Z).inv ≫ t ▷ Z ≫ m
  rw [← Category.assoc (f ▷ (P ⊗ Z)) (σ C).hom,
    ← Category.assoc (f ▷ (P ⊗ Z)) (σ C).hom, hn]
  simp only [Category.assoc]
  apply congrArg ((σ (B ⊗ Q)).hom ≫ ·)
  rw [← whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  let k := d.unop
  let e := arityPairing I a hI j k
  let ed : (P ⊗ B) ⊗ Q ⟶ P :=
    e ▷ Q ≫ (β_ (j ⟶[V] k) Q).hom ≫ uncurry (U.map d (op j))
  have hh := evaluation_pairing c p y j k e (hpair j k)
  change P ◁ ((f ▷ Z) ≫ coendEvaluation p y) ≫ l ▷ (b ⟶[V] y) ≫ eComp V (H.obj j) b y =
    (α_ P (B ⊗ Q) Z).inv ≫ (((α_ P B Q).inv ≫ ed) ▷ Z) ≫ m at hh
  rw [hh]
  have he : (α_ P B Q).inv ≫ ed = P ◁ f ≫ t := by
    dsimp only [t]
    rw [← whiskerLeft_comp_assoc]
    change _ = P ◁ (inj (liftWeight W) U (op k) ≫ coneCoendArrow (evaluationCone I a) a) ≫
      eComp V (I.obj j) a a
    rw [coneCoendArrow_ι, evaluationCone_leg]
    have hu : (𝟙 (a ⟶[V] I.obj k)) ▷ (I.obj k ⟶[V] a) = 𝟙 _ := id_whiskerRight _ _
    change _ = P ◁ (𝟙 (a ⟶[V] I.obj k) ▷ (I.obj k ⟶[V] a) ≫ eComp V a (I.obj k) a) ≫ _
    rw [hu, Category.id_comp]
    have hE : ed = (α_ P B Q).hom ≫ P ◁ eComp V a (I.obj k) a ≫ eComp V (I.obj j) a a :=
      arityPairing_action I a hI j k
    rw [hE, Iso.inv_hom_id_assoc]
  rw [he]

set_option maxHeartbeats 1000000 in
private theorem comparison_inverse_right
    {L : Type z} [EnrichedCategory V L] {I : EnrichedFunctor V A K} {a : K}
    (hI : EnrichedBasicsSpec.fullyFaithful I)
    {H : EnrichedFunctor V A L} {b y : L}
    (c : Cocone (nervePresheaf I a) H b) (p : Cone (limitWeight I a) H b)
    (hpair : ∀ j d : A, arityPairing I a hI j d ≫ H.map j d =
      (leg c (op j) ⊗ₘ leg p d) ≫ eComp V (H.obj j) b (H.obj d))
    (k : 𝟙_ V ⟶ ECoend (liftWeight (limitWeight I a)) (nervePresheaf I a))
    (hk : k ≫ coneCoendArrow (evaluationCone I a) a = eId V a) :
    comparisonInverse p y k ≫ comparison c y = 𝟙 (comparisonObject H (nervePresheaf I a) y) := by
  apply NaturalHom.hom_ext
  intro d
  let U := nervePresheaf I a
  let W := limitWeight I a
  let C := ECoend (liftWeight W) U
  let P := I.obj d.unop ⟶[V] a
  let Z := comparisonObject H U y
  let q : C ⟶ (a ⟶[V] a) := coneCoendArrow (evaluationCone I a) a
  let l : P ⟶ (H.obj d.unop ⟶[V] b) := leg c d
  let m : P ⊗ Z ⟶ (H.obj d.unop ⟶[V] y) :=
    uncurry (NaturalHom.π U (nervePresheaf H y) d)
  have hl := comparison_spec c y d
  change comparison c y ≫ NaturalHom.π U (nervePresheaf H y) d =
    curry (l ▷ (b ⟶[V] y) ≫ eComp V (H.obj d.unop) b y) at hl
  rw [Category.assoc, hl, Category.id_comp]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change P ◁ ((λ_ Z).inv ≫ k ▷ Z ≫ coendEvaluation p y) ≫
    l ▷ (b ⟶[V] y) ≫ eComp V (H.obj d.unop) b y = m
  have hh := evaluation_pairing_coend hI c p hpair d.unop (y := y)
  change P ◁ coendEvaluation p y ≫ l ▷ (b ⟶[V] y) ≫ eComp V (H.obj d.unop) b y =
    (α_ P C Z).inv ≫ ((P ◁ q ≫ eComp V (I.obj d.unop) a a) ▷ Z) ≫ m at hh
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, hh,
    associator_inv_naturality_middle_assoc, triangle_assoc_comp_left_inv_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc (ρ_ P).inv,
    ← whiskerLeft_comp_assoc]
  change ((ρ_ P).inv ≫ P ◁ (k ≫ q) ≫ eComp V (I.obj d.unop) a a) ▷ Z ≫ m = m
  change k ≫ q = eId V a at hk
  rw [hk, e_comp_id, id_whiskerRight, Category.id_comp]

set_option maxHeartbeats 1000000 in
/-- A coend unit and the hom-object pairings give the canonical absolute colimit. -/
private theorem image_isColimit_of_unit
    {L : Type z} [EnrichedCategory V L] {I : EnrichedFunctor V A K} {a : K}
    (hI : EnrichedBasicsSpec.fullyFaithful I) (F : EnrichedFunctor V K L)
    (k : 𝟙_ V ⟶ ECoend (liftWeight (limitWeight I a)) (nervePresheaf I a))
    (hk : k ≫ coneCoendArrow (evaluationCone I a) a = eId V a) :
    IsColimit (mapCocone F (evaluationCocone I a)) := by
  let c := mapCocone F (evaluationCocone I a)
  let p := mapCone F (evaluationCone I a)
  have hu : k ≫ compositionArrow c p = eId V (F.obj a) := by
    change k ≫ coendMap (liftWeight (limitWeight I a)) c ≫ coneCoendArrow p (F.obj a) = _
    rw [mapCompositionCoend (evaluationCocone I a) (evaluationCone I a) F]
    change k ≫ coendMap (liftWeight (limitWeight I a)) (EnrichedBasicsSpec.id (nervePresheaf I a)) ≫
      coneCoendArrow (evaluationCone I a) a ≫ F.map a a = _
    rw [identityCoendMap, Category.id_comp, ← Category.assoc k, hk, F.map_id]
  have he (j d : A) : arityPairing I a hI j d ≫ (I.comp V F).map j d =
      (leg c (op j) ⊗ₘ leg p d) ≫ eComp V ((I.comp V F).obj j) (F.obj a) ((I.comp V F).obj d) := by
    change arityPairing I a hI j d ≫ (I.map j d ≫ F.map (I.obj j) (I.obj d)) =
      (leg (mapCocone F (evaluationCocone I a)) (op j) ⊗ₘ leg (mapCone F (evaluationCone I a)) d) ≫ _
    rw [arityPairing_map_assoc, F.map_comp, mapCocone_leg, mapCone_leg,
      WeightedArityNerve.evaluationCocone_leg, evaluationCone_leg]
    let f := F.map (I.obj j) a
    let g := F.map a (I.obj d)
    change (f ⊗ₘ g) ≫ eComp V (F.obj (I.obj j)) (F.obj a) (F.obj (I.obj d)) =
      ((𝟙 (I.obj j ⟶[V] a) ≫ f) ⊗ₘ (𝟙 (a ⟶[V] I.obj d) ≫ g)) ≫ _
    rw [Category.id_comp, Category.id_comp]
    rfl
  apply (isUniversal_iff c).2
  intro y
  exact ⟨⟨comparisonInverse p y k, comparison_inverse_left c p y k hu,
    comparison_inverse_right hI c p he k hk⟩⟩

open private coendLiftIso coendLiftIso_hom_ι_assoc liftDiagram liftDiagram_map dualSections_eq
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

private theorem coend_cast_both_ι {D : Type i} [EnrichedCategory V D]
    {P P' : EnrichedFunctor V Dᵒᵖ V} {G G' : EnrichedFunctor V D V}
    (hP : P = P') (hG : G = G') (d : D) :
    HEq (inj P G d ≫ eqToHom (congrArg₂ ECoend hP hG)) (inj P' G' d) := by
  subst P'
  subst G'
  simp

set_option maxHeartbeats 1500000 in
/-- The same unit in the composition coend of the opposite arity diagram. -/
private theorem dualCompositionUnit (Φ : Class.{w,v,i} V)
    (I : EnrichedFunctor V A K) (a : K) (ha : Presentable Φ a)
    (hf : Flat Φ (nervePresheaf I a)) (hc : IsColimit (evaluationCocone I a)) :
    ∃ k : 𝟙_ V ⟶ ECoend (liftWeight (limitWeight (opposite I) (op a)))
      (nervePresheaf (opposite I) (op a)),
      k ≫ coneCoendArrow (evaluationCone (opposite I) (op a)) (op a) = eId V (op a) := by
  obtain ⟨q, k, _, hk, hq⟩ := compositionCoendUnit Φ I a ha hf hc
  let U := nervePresheaf I a
  let W := limitWeight I a
  let U' := nervePresheaf (opposite I) (op a)
  let W' := limitWeight (opposite I) (op a)
  let e : I.comp V (homFrom a) = W := (homColumn_eq (H := I) a).symm
  let f : ECoend U (I.comp V (homFrom a)) ⟶ ECoend U W := eqToHom (congrArg (ECoend U) e)
  have hP : liftWeight U = liftWeight W' := congrArg liftWeight (dualSections_eq (opposite I) a).symm
  have hG : liftDiagram W = U' := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j d
    rw [eqToHom_refl, Category.comp_id, liftDiagram_map]
    rfl
  let h : ECoend (liftWeight U) (liftDiagram W) ⟶ ECoend (liftWeight W') U' :=
    eqToHom (congrArg₂ ECoend hP hG)
  let r := evaluationCone (opposite I) (op a)
  have hh : f ≫ (coendLiftIso U W).hom ≫ h ≫ coneCoendArrow r (op a) = q := by
    apply EnrichedTensorCoend.hom_ext
    intro d
    change inj U (I.comp V (homFrom a)) d ≫ f ≫ (coendLiftIso U W).hom ≫ h ≫
      coneCoendArrow r (op a) = _
    rw [← Category.assoc]
    change (inj U (I.comp V (homFrom a)) d ≫ eqToHom (congrArg (ECoend U) e)) ≫
      (coendLiftIso U W).hom ≫ h ≫ coneCoendArrow r (op a) = _
    rw [eq_of_heq (coend_cast_ι e d), coendLiftIso_hom_ι_assoc]
    change inj (liftWeight U) (liftDiagram W) (op (op d)) ≫ h ≫ coneCoendArrow r (op a) = _
    change inj (liftWeight U) (liftDiagram W) (op (op d)) ≫
      eqToHom (congrArg₂ ECoend hP hG) ≫ coneCoendArrow r (op a) = _
    rw [← Category.assoc, eq_of_heq (coend_cast_both_ι hP hG (op (op d))),
      coneCoendArrow_ι r (op a) (op d), hq d, evaluationCone_leg]
    change 𝟙 (I.obj d ⟶[V] a) ▷ (a ⟶[V] I.obj d) ≫ eComp V (op a) (op (I.obj d)) (op a) = _
    rw [id_whiskerRight, Category.id_comp, eComp_op_eq]
  refine ⟨k ≫ f ≫ (coendLiftIso U W).hom ≫ h, ?_⟩
  simp only [Category.assoc]
  rw [hh, hk]
  rfl

/-- A limit is detected by the cocone on the opposite diagram. -/
private theorem isLimit_of_oppositeCocone {H : EnrichedFunctor V A K} {a : K}
    (p : Cone W H a) (hp : IsColimit (oppositeCocone p)) : IsLimit p := by
  let r := contractFamily (oppositeCocone p)
  have hW : contractIndex (liftWeight W) = W := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j d
    rw [eqToHom_refl, Category.comp_id]
    rfl
  have hH : contractIndex (opposite (opposite H)) = doubleOpposite H := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j d
    rw [eqToHom_refl, Category.comp_id]
    rfl
  have h : ∃ q : SectionCone (contractIndex (liftWeight W))
      (contractIndex (opposite (opposite H))) (op a), IsUniversal q ∧
      ∀ d, HEq (leg q d) (leg p d) := by
    refine ⟨r, contractFamily_universal (oppositeCocone p) hp, fun d ↦ heq_of_eq ?_⟩
    change leg (ofLegs (fun j d ↦ leg_natural (oppositeCocone p) (op (op j)) (op (op d)))) d =
      leg p d
    rw [ofLegs_leg, oppositeCocone_leg]
  rw [hW, hH] at h
  obtain ⟨q, hq, he⟩ := h
  have heq : q = p := family_ext fun d ↦ eq_of_heq (he d)
  exact heq ▸ hq

set_option maxHeartbeats 1400000 in
private theorem image_isLimit_of_dual_unit
    {L : Type z} [EnrichedCategory V L] {I : EnrichedFunctor V A K} {a : K}
    (hI : EnrichedBasicsSpec.fullyFaithful I) (F : EnrichedFunctor V K L)
    (k : 𝟙_ V ⟶ ECoend (liftWeight (limitWeight (opposite I) (op a)))
      (nervePresheaf (opposite I) (op a)))
    (hk : k ≫ coneCoendArrow (evaluationCone (opposite I) (op a)) (op a) = eId V (op a)) :
    IsLimit (mapCone F (evaluationCone I a)) := by
  apply isLimit_of_oppositeCocone
  let r := mapCocone (opposite F) (evaluationCocone (opposite I) (op a))
  have hr : IsColimit r := image_isColimit_of_unit (fun j d ↦ hI d.unop j.unop) (opposite F) k hk
  let p := mapCone F (evaluationCone I a)
  have e : oppositeCocone p = r := by
    apply family_ext
    intro d
    let j := d.unop.unop
    change leg (oppositeCocone p) (op (op j)) = leg r (op (op j))
    rw [oppositeCocone_leg]
    change leg (mapCone F (evaluationCone I a)) j =
      leg (mapCocone (opposite F) (evaluationCocone (opposite I) (op a))) (op (op j))
    rw [mapCone_leg, mapCocone_leg, evaluationCone_leg, WeightedArityNerve.evaluationCocone_leg]
    rfl
  exact e.symm ▸ hr

end AbsoluteComparison

set_option maxHeartbeats 1400000 in
/-- Absolute presentations, conditional on the small arity existence theorem. -/
theorem absolutePresentations_conditional :
    WeightedArityExistenceSpec.ArityExistence.{w,v,i,u} →
      AbsolutePresentations.{w,v,i,u,z} := by
  intro hExistence V _ _ _ A _ K _ Φ I hl hs ha hb hI
  refine ⟨fun ops ↦ WeightedArityNerve.nerveConstruction ops I, limitWeightAction I, ?_⟩
  intro a hpresentable
  obtain ⟨hflat, hcolim⟩ := flatEvaluation hExistence Φ I hl hs ha hb hI a
  obtain ⟨k, hk⟩ := oppositeCompositionUnit Φ I a hpresentable hflat hcolim
  obtain ⟨k', hk'⟩ := dualCompositionUnit Φ I a hpresentable hflat hcolim
  refine ⟨hflat, hcolim, ?_, ?_⟩
  · let E := EnrichedFunctor.id V K
    have he : I.comp V E = I := by
      refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
      intro j d
      rw [eqToHom_refl, Category.comp_id]
      exact Category.comp_id (I.map j d)
    have h := image_isLimit_of_dual_unit hI.fullyFaithful E k' hk'
    refine isLimit_of_same_legs he (mapCone E (evaluationCone I a)) (evaluationCone I a)
      (fun d ↦ heq_of_eq ?_) h
    exact (mapCone_leg E (evaluationCone I a) d).trans (Category.comp_id _)
  · intro P hpa hi L _ F
    let J := restrictTo I hi
    let b : {x : K // P x} := ⟨a, hpa⟩
    have hJ : EnrichedBasicsSpec.fullyFaithful J := fun j d ↦ hI.fullyFaithful j d
    let c := mapCocone F (evaluationCocone J b)
    let p := mapCone F (evaluationCone J b)
    have hC : IsColimit c := image_isColimit_of_unit hJ F k hk
    have hP : IsLimit p := image_isLimit_of_dual_unit hJ F k' hk'
    refine ⟨⟨c, hC, fun j ↦ ?_⟩, ⟨p, hP, fun j ↦ ?_⟩⟩
    · change leg (mapCocone F (evaluationCocone J b)) j = _
      rw [mapCocone_leg, WeightedArityNerve.evaluationCocone_leg]
      change 𝟙 (I.obj j.unop ⟶[V] a) ≫
        F.map ⟨I.obj j.unop, hi j.unop⟩ ⟨a, hpa⟩ = _
      exact Category.id_comp _
    · change leg (mapCone F (evaluationCone J b)) j = _
      rw [mapCone_leg, evaluationCone_leg]
      change 𝟙 (a ⟶[V] I.obj j) ≫ F.map ⟨a, hpa⟩ ⟨I.obj j, hi j⟩ = _
      exact Category.id_comp _

end TopicsUA.AbsoluteWeightedArityPresentations

universe v8_closure_83428dcf6f583b04_u0 v8_closure_83428dcf6f583b04_u1 v8_closure_83428dcf6f583b04_u2 v8_closure_83428dcf6f583b04_u3 v8_closure_83428dcf6f583b04_u4
theorem _root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«absolutePresentations» : _root_.«TopicsUA».«AbsoluteWeightedArityPresentationsSpec».«AbsolutePresentations».{v8_closure_83428dcf6f583b04_u0, v8_closure_83428dcf6f583b04_u1, v8_closure_83428dcf6f583b04_u2, v8_closure_83428dcf6f583b04_u3, v8_closure_83428dcf6f583b04_u4} :=
  @_root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«absolutePresentations_conditional».{v8_closure_83428dcf6f583b04_u0, v8_closure_83428dcf6f583b04_u1, v8_closure_83428dcf6f583b04_u2, v8_closure_83428dcf6f583b04_u3, v8_closure_83428dcf6f583b04_u4} (@_root_.«TopicsUA».«WeightedArityExistence».«arityExistence».{v8_closure_83428dcf6f583b04_u0, v8_closure_83428dcf6f583b04_u1, v8_closure_83428dcf6f583b04_u2, v8_closure_83428dcf6f583b04_u3})
theorem _root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«presentableColimits» : _root_.«TopicsUA».«AbsoluteWeightedArityPresentationsSpec».«PresentableColimits».{v8_closure_83428dcf6f583b04_u0, v8_closure_83428dcf6f583b04_u1, v8_closure_83428dcf6f583b04_u2, v8_closure_83428dcf6f583b04_u3} :=
  @_root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«presentableColimits_conditional».{v8_closure_83428dcf6f583b04_u0, v8_closure_83428dcf6f583b04_u1, v8_closure_83428dcf6f583b04_u2, v8_closure_83428dcf6f583b04_u3} (@_root_.«TopicsUA».«WeightedArityExistence».«arityExistence».{v8_closure_83428dcf6f583b04_u0, v8_closure_83428dcf6f583b04_u1, v8_closure_83428dcf6f583b04_u2, v8_closure_83428dcf6f583b04_u3})

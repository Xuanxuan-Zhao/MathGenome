import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FullWeightedModelRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityExistence
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedChangeOfIndex
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.AbsoluteWeightedArityPresentations
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityExistence
/-! Restriction to the small labels of a theory on all presentable arities. -/

noncomputable section

namespace TopicsUA.FullWeightedModelRestriction

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed
open EnrichedTheorySpec EnrichedTheorySpec.Extension
open WeightedLimitsSpec WeightedLimits WeightClassSpec WeightedArityNerveSpec
open AbsoluteWeightedArityPresentationsSpec FullWeightedModelRestrictionSpec

open private isUniversal_of_image opposite_preserves preservesLimit_comp
  preservesLimit_of_iso homFrom_preservesLimit dualSections_eq dualLegs leg_cast
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve
open private family_ext isoOfComponents naturality_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private proj_eq_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

set_option backward.isDefEq.respectTransparency false

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]

private theorem continuous_comp {C D E : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] [EnrichedCategory V E] {Φ : Class.{w,v,i} V}
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D E}
    (hF : Continuous Φ F) (hG : Continuous Φ G) :
    Continuous Φ (F.comp V G) := by
  intro J _ W hW H
  exact preservesLimit_comp F G W H (hF W hW H) (hG W hW (H.comp V F))

private theorem continuous_of_comp {C D E : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] [EnrichedCategory V E] {Φ : Class.{w,v,i} V}
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D E}
    (hG : EnrichedBasicsSpec.fullyFaithful G) (h : Continuous Φ (F.comp V G)) :
    Continuous Φ F := by
  intro J _ W hW H
  apply (preservesLimit_iff F W H).2
  intro x c hc
  apply isUniversal_of_image (opposite G) (fun a b ↦ hG b.unop a.unop)
  have hs : ∃ q : Cone W (H.comp V (F.comp V G)) (G.obj (F.obj x)),
      IsLimit q ∧ ∀ j, HEq (leg q j) (leg (mapCone G (mapCone F c)) j) := by
    refine ⟨mapCone (F.comp V G) c, (preservesLimit_iff _ _ _).1 (h W hW H) x c hc, ?_⟩
    intro j
    apply heq_of_eq
    rw [mapCone_leg, mapCone_leg, mapCone_leg, Category.assoc]
    rfl
  rw [← enriched_assoc H F G] at hs
  obtain ⟨q, hq, hl⟩ := hs
  have eq : q = mapCone G (mapCone F c) :=
    family_ext (fun d ↦ eq_of_heq (hl d))
  change IsLimit (mapCone G (mapCone F c))
  exact eq ▸ hq

private theorem continuous_of_iso {C : Type*} [EnrichedCategory V C]
    {Φ : Class.{w,v,i} V} {F G : StrictEnrichedFunctor V C V}
    (e : F ≅ G) (hF : Continuous Φ F.toEnrichedFunctor) :
    Continuous Φ G.toEnrichedFunctor := by
  let e' : StrictNatIso F.toEnrichedFunctor G.toEnrichedFunctor :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  let t (x : C) : F.toEnrichedFunctor.obj x ≅ G.toEnrichedFunctor.obj x :=
    (ForgetEnrichment.equivFunctor V V).mapIso (e'.forget.app (ForgetEnrichment.of V x))
  have ht (x : C) : MonoidalClosed.curry' (t x).hom = e.hom.app x := by
    change MonoidalClosed.curry' (MonoidalClosed.uncurry' (e.hom.app x)) = e.hom.app x
    rw [MonoidalClosed.curry'_uncurry']
  intro J _ W hW H
  exact preservesLimit_of_iso t (by simpa only [ht] using e.hom.naturality) W H (hF W hW H)

private theorem continuous_opposite_of_cocontinuous {C D : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] {Φ : Class.{w,v,i} V} {F : EnrichedFunctor V C D}
    (hF : Cocontinuous Φ F) : Continuous Φ (opposite F) := by
  intro J _ W hW H x c hc
  let h := dualSections_eq H x.unop
  let p : SectionCone W H x.unop := by
    change StrictNatTrans W (sections H x.unop)
    exact h ▸ c
  have hp : ∀ d, leg p d = leg c d := fun d ↦ eq_of_heq (leg_cast h c d)
  obtain ⟨q, hq, hl⟩ := hF W hW H x.unop p ((dualLegs p c hp).2 hc)
  refine ⟨mapCone (opposite F) c, ?_, mapCone_leg (opposite F) c⟩
  apply (dualLegs q (mapCone (opposite F) c) ?_).1 hq
  intro d
  rw [hl, mapCone_leg, hp]
  rfl

private theorem full_nerve_continuous {C D : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] {Φ : Class.{w,v,i} V} {F : EnrichedFunctor V C D}
    (hF : Cocontinuous Φ F) (x : D) : Continuous Φ (nerve F x) := by
  change Continuous Φ ((opposite F).comp V (homTo x))
  apply continuous_comp (continuous_opposite_of_cocontinuous hF)
  intro J _ W _ H
  exact homFrom_preservesLimit (op x) W H

section FamilyRestriction

open EnrichedNaturalHomSpec

variable {D : Type*} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    (J : EnrichedFunctor V D C)

/-- Precomposition restricts a parameterized natural family by evaluation
on the small labels. -/
def restrictFamily {F G : EnrichedFunctor V C V} {Z : V} (a : Family Z F G) :
    Family Z (J.comp V F) (J.comp V G) where
  app d := a.app (J.obj d)
  naturality := by
    change IsNatural (J.comp V F) (J.comp V G) (fun d ↦ a.app (J.obj d))
    intro d e
    have ha : IsNatural F G a.app := a.naturality
    have h := congrArg (fun k ↦ (Z ◁ J.map d e) ≫ k) (ha (J.obj d) (J.obj e))
    dsimp only [Center.ofBraided, Center.ofBraidedObj] at h ⊢
    simpa only [Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
      EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj] using! h

end FamilyRestriction

section Families

open EnrichedNaturalHomSpec

variable {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    (J : EnrichedFunctor V D C)

private def precomposeParameter {F G : EnrichedFunctor V C V} {Y Z : V} (p : Y ⟶ Z)
    (a : Family Z F G) : Family Y F G where
  app c := p ≫ a.app c
  naturality := by
    change IsNatural F G (fun c ↦ p ≫ a.app c)
    intro c d
    have ha : IsNatural F G a.app := a.naturality
    have h := congrArg (fun k ↦ (p ▷ (c ⟶[V] d)) ≫ k) (ha c d)
    dsimp only [Center.ofBraided, Center.ofBraidedObj] at h ⊢
    simpa only [Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc] using! h

@[instance_reducible]
private def pullbackOrdinaryEnrichment {X Y : Type*} [Category X] [Category Y]
    [EnrichedOrdinaryCategory V Y] (R : X ⥤ Y) (ff : R.FullyFaithful) :
    EnrichedOrdinaryCategory V X where
  Hom x y := R.obj x ⟶[V] R.obj y
  id x := eId V (R.obj x)
  comp x y z := eComp V (R.obj x) (R.obj y) (R.obj z)
  id_comp x y := e_id_comp V (R.obj x) (R.obj y)
  comp_id x y := e_comp_id V (R.obj x) (R.obj y)
  assoc x y z t := e_assoc V (R.obj x) (R.obj y) (R.obj z) (R.obj t)
  homEquiv := ff.homEquiv.trans (eHomEquiv V)
  homEquiv_id x := by
    change eHomEquiv V (R.map (𝟙 x)) = eId V (R.obj x)
    simp
  homEquiv_comp f g := by
    change eHomEquiv V (R.map (f ≫ g)) = _
    rw [R.map_comp, eHomEquiv_comp]
    rfl

set_option linter.unusedSectionVars false in
private def pullbackHomAction {X Y : Type*} [Category X] [Category Y]
    [EnrichedOrdinaryCategory V Y] (R : X ⥤ Y) (ff : R.FullyFaithful) :
    letI := pullbackOrdinaryEnrichment (V := V) R ff
    HomAction (V := V) R :=
  letI := pullbackOrdinaryEnrichment (V := V) R ff
  { map := fun _ _ ↦ 𝟙 _
    map_id := fun _ ↦ Category.comp_id _
    map_comp := fun _ _ _ ↦ by
      change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
      simp
      rfl
    map_unit := fun _ ↦ Category.comp_id _ }

private theorem family_ext_of_restriction
    {F G : EnrichedFunctor V C V} {Z : V} (h : Function.Injective (restrictFamily J (F := F) (G := G) (Z := Z)))
    {a b : Family Z F G} (he : ∀ d, a.app (J.obj d) = b.app (J.obj d)) : a = b :=
  h (GradedNatTrans.ext (funext he))

/-- Once strict recovery and the parameterized restriction bijections are known,
the full enrichment is the pullback of the small natural hom enrichment. -/
def presheafRestriction_of_families (r : PresheafRecovery J)
    (h : ∀ (F G : EnrichedFunctor V C V) (Z : V),
      Function.Bijective (restrictFamily J (F := F) (G := G) (Z := Z))) :
    PresheafRestriction J := by
  let R := precompose (U := V) J
  have hR : R.IsEquivalence := by
    change (precompose J).IsEquivalence
    rw [← r.restriction]
    exact r.equivalence.isEquivalence_functor
  letI : R.IsEquivalence := hR
  let ff : R.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful R
  let small : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V D V) :=
    NaturalHom.enrichedOrdinaryCategory
  letI := small
  let full := pullbackOrdinaryEnrichment (V := V) R ff
  letI := full
  let s (F G : StrictEnrichedFunctor V C V) :
      Family (F ⟶[V] G) F.toEnrichedFunctor G.toEnrichedFunctor :=
    (Equiv.ofBijective _ (h F.toEnrichedFunctor G.toEnrichedFunctor (F ⟶[V] G))).symm
      ((NaturalHom.familyEquiv _ _ _) (𝟙 (F ⟶[V] G)))
  have hs (F G : StrictEnrichedFunctor V C V) (d : D) :
      (s F G).app (J.obj d) =
        proj (J.comp V F.toEnrichedFunctor) (J.comp V G.toEnrichedFunctor) d := by
    have he := (Equiv.ofBijective _ (h F.toEnrichedFunctor G.toEnrichedFunctor (F ⟶[V] G))).apply_symm_apply
      ((NaturalHom.familyEquiv _ _ _) (𝟙 (F ⟶[V] G)))
    have hp := congrArg (fun a ↦ GradedNatTrans.app a d) he
    simpa only [Equiv.ofBijective_apply, restrictFamily, NaturalHom.familyEquiv_app,
      Category.id_comp, proj_eq_π] using hp
  refine ⟨r, full, small, ?_, fun _ _ ↦ rfl, ?_, ⟨hR, pullbackHomAction R ff, ?_⟩, ?_⟩
  · refine ⟨fun _ _ ↦ Iso.refl _, fun F G c ↦ (s F G).app c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro F G d
      simpa only [Iso.refl_hom, Category.id_comp] using hs F G d
    · exact fun F G ↦ (s F G).naturality
    · intro F G Z a
      constructor
      · intro ha
        let A : Family Z F.toEnrichedFunctor G.toEnrichedFunctor := ⟨a, ha⟩
        let p := (NaturalHom.familyEquiv _ _ Z).symm (restrictFamily J A)
        have hp (d : D) : p ≫ proj (J.comp V F.toEnrichedFunctor)
            (J.comp V G.toEnrichedFunctor) d = a (J.obj d) := by
          have he := (NaturalHom.familyEquiv _ _ Z).apply_symm_apply (restrictFamily J A)
          exact congrArg (fun t ↦ t.app d) he
        have he := family_ext_of_restriction J (h _ _ Z).1
          (a := precomposeParameter p (s F G)) (b := A) (fun d ↦ by
            change p ≫ (s F G).app (J.obj d) = a (J.obj d)
            rw [hs, hp])
        refine ⟨p, fun c ↦ congrArg (fun t ↦ t.app c) he, ?_⟩
        intro q hq
        apply NaturalHom.hom_ext
        intro d
        have hh := hq (J.obj d)
        rw [hs] at hh
        exact hh.trans (hp d).symm
      · rintro ⟨p, hp, _⟩
        have he := funext hp
        rw [← he]
        exact (precomposeParameter p (s F G)).naturality
    · intro F G f c
      let A := StrictNatTrans.equivGraded F.toEnrichedFunctor G.toEnrichedFunctor f
      have he := family_ext_of_restriction J (h _ _ (𝟙_ V)).1
        (a := precomposeParameter (full.homEquiv f) (s F G)) (b := A) (fun d ↦ by
          change NaturalHom.strictEquiv _ _ (R.map f) ≫ (s F G).app (J.obj d) = f.app (J.obj d)
          rw [hs, proj_eq_π]
          exact NaturalHom.strictEquiv_π (R.map f) d)
      exact congrArg (fun t ↦ t.app c) he
    · intro F c
      let A : Family (𝟙_ V) F.toEnrichedFunctor F.toEnrichedFunctor :=
        ⟨_, NaturalHom.identityNaturality F.toEnrichedFunctor⟩
      have he := family_ext_of_restriction J (h _ _ (𝟙_ V)).1
        (a := precomposeParameter (eId V F) (s F F)) (b := A) (fun d ↦ by
          change eId V (R.obj F) ≫ (s F F).app (J.obj d) = eId V (F.toEnrichedFunctor.obj (J.obj d))
          rw [hs]
          exact NaturalHom.identity_π (R.obj F) d)
      exact congrArg (fun t ↦ t.app c) he
    · intro F G H c
      let A : Family ((F ⟶[V] G) ⊗ (G ⟶[V] H)) F.toEnrichedFunctor H.toEnrichedFunctor :=
        ⟨_, NaturalHom.compositionNaturality (s F G).app (s G H).app
          (s F G).naturality (s G H).naturality⟩
      have he := family_ext_of_restriction J (h _ _ ((F ⟶[V] G) ⊗ (G ⟶[V] H))).1
        (a := precomposeParameter (eComp V F G H) (s F H)) (b := A) (fun d ↦ by
          change eComp V (R.obj F) (R.obj G) (R.obj H) ≫ (s F H).app (J.obj d) =
            ((s F G).app (J.obj d) ⊗ₘ (s G H).app (J.obj d)) ≫ _
          rw [hs, hs, hs]
          exact NaturalHom.compose_π (R.obj F) (R.obj G) (R.obj H) d)
      exact congrArg (fun t ↦ t.app c) he
  · intro F G f d
    change NaturalHom.strictEquiv _ _ f ≫ 𝟙 _ ≫ proj _ _ d = _
    rw [Category.id_comp, proj_eq_π, NaturalHom.strictEquiv_π]
  · intro F G
    change IsIso (𝟙 (R.obj F ⟶[V] R.obj G))
    infer_instance
  · intro F G d
    change 𝟙 _ ≫ 𝟙 _ ≫ proj (J.comp V F.toEnrichedFunctor)
      (J.comp V G.toEnrichedFunctor) d = (s F G).app (J.obj d)
    rw [Category.id_comp, Category.id_comp, hs]

end Families

section CoendUnit

open EnrichedChangeOfIndexSpec EnrichedTensorCoendSpec
open MonoidalClosed (curry uncurry curry' uncurry')

open private colimitAction colimitAction_ι from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

variable {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
    (j : EnrichedFunctor V D C) (W : EnrichedFunctor V Dᵒᵖ V)

private def coendRight : StrictEnrichedFunctor V D V ⥤ V :=
  ForgetEnrichment.equivInverse V (StrictEnrichedFunctor V D V) ⋙
    (WeightClass.colimitOperation W).forget ⋙ ForgetEnrichment.equivFunctor V V

@[reassoc]
private theorem coendRight_ι {P Q : StrictEnrichedFunctor V D V} (f : P ⟶ Q) (d : D) :
    ι W P.toEnrichedFunctor d ≫ (coendRight W).map f =
      W.obj (op d) ◁ uncurry' (f.app d) ≫ ι W Q.toEnrichedFunctor d := by
  let z := NaturalHom.strictEquiv P.toEnrichedFunctor Q.toEnrichedFunctor f
  let X := W.obj (op d)
  let Y := P.toEnrichedFunctor.obj d
  change _ ≫ uncurry' (z ≫ curry (colimitAction W P Q)) = _
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  change ι W P.toEnrichedFunctor d ≫ (ρ_ _).inv ≫ _ ◁ z ≫ colimitAction W P Q = _
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  have hx :
      ι W P.toEnrichedFunctor d ▷ NaturalHom.obj P.toEnrichedFunctor Q.toEnrichedFunctor ≫
          colimitAction W P Q =
        (α_ X Y _).hom ≫ X ◁ uncurry (NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor d) ≫
          ι W Q.toEnrichedFunctor d :=
    colimitAction_ι W P Q d
  rw [hx]
  change (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ z ≫ (α_ X Y _).hom ≫
    X ◁ uncurry (NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor d) ≫ _ = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left]
  have hz : z ≫ NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor d = f.app d :=
    NaturalHom.strictEquiv_π f d
  rw [hz]
  have hr : (ρ_ (X ⊗ Y)).inv ≫ (α_ X Y (𝟙_ V)).hom = X ◁ (ρ_ Y).inv := by
    monoidal
  rw [reassoc_of% hr, ← whiskerLeft_comp_assoc]
  rfl

/-- The extension unit is pointwise invertible along a fully faithful
inclusion, by the small enriched Yoneda coend. -/
theorem isIso_insertUnit (hj : EnrichedBasicsSpec.fullyFaithful j)
    {F : EnrichedFunctor V Cᵒᵖ V} (p : PointwiseFormula j W F) (d : D) :
    IsIso (insertUnit p d) := by
  have hnat : StrictNaturality (homFrom d) (kernel j (j.obj d))
      (fun a ↦ curry' (j.map d a)) := by
    apply (naturality_iff _).mpr
    intro a b
    change uncurry (curry (eComp V d a b)) ≫ j.map d b =
      j.map d a ▷ (a ⟶[V] b) ≫
        uncurry (j.map a b ≫ curry (eComp V (j.obj d) (j.obj a) (j.obj b)))
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, j.map_comp, tensorHom_def_assoc]
  let e := (isoOfComponents (F := homFrom d) (G := kernel j (j.obj d)) (j.map d) hnat (hj d)).toIso
  let k := (coendRight W).mapIso e
  obtain ⟨y, _, hy⟩ := EnrichedYoneda.coendEvaluation W d
  have he : insertUnit p d = y.inv ≫ k.hom ≫ eqToHom (p.obj_eq (j.obj d)).symm := by
    rw [hy, insertUnit, PointwiseFormula.inclusion]
    simp only [Category.assoc]
    change _ = (ρ_ _).inv ≫ W.obj (op d) ◁ eId V d ≫
      ι W (homFrom d) d ≫ (coendRight W).map e.hom ≫ _
    rw [coendRight_ι_assoc]
    change _ = (ρ_ _).inv ≫ _ ◁ eId V d ≫ _ ◁ uncurry' (curry' (j.map d d)) ≫ _
    rw [MonoidalClosed.uncurry'_curry', ← whiskerLeft_comp_assoc, j.map_id]
  rw [he]
  infer_instance

end CoendUnit

section CoendAdjunction

open EnrichedChangeOfIndexSpec
open EnrichedNaturalHomSpec (Family IsNatural)
open MonoidalClosed (uncurry uncurry')

variable {C : Type u} [EnrichedCategory V C]

private def doubleFamily (F G : EnrichedFunctor V C V) (Z : V) :
    Family Z F G ≃ NaturalFamily (asOppositePresheaf F) (asOppositePresheaf G) Z where
  toFun a := ⟨fun d ↦ a.app d.unop.unop, fun d e ↦ a.naturality d.unop.unop e.unop.unop⟩
  invFun a :=
    ⟨fun d ↦ a.val (op (op d)), fun d e ↦ a.property (op (op d)) (op (op e))⟩
  left_inv a := GradedNatTrans.ext rfl
  right_inv a := by
    apply Subtype.ext
    funext d
    cases d with
    | op d => cases d; rfl

private theorem uncurry'_comp_app {F G H : StrictEnrichedFunctor V C V}
    (f : F ⟶ G) (g : G ⟶ H) (c : C) :
    uncurry' ((f ≫ g).app c) = uncurry' (f.app c) ≫ uncurry' (g.app c) := by
  apply MonoidalClosed.curry'_injective
  rw [MonoidalClosed.curry'_uncurry', MonoidalClosed.curry'_comp,
    MonoidalClosed.curry'_uncurry', MonoidalClosed.curry'_uncurry']
  rfl

private theorem uncurry'_id_app (F : StrictEnrichedFunctor V C V) (c : C) :
    uncurry' ((EnrichedBasicsSpec.id F.toEnrichedFunctor).app c) = 𝟙 (F.toEnrichedFunctor.obj c) := by
  apply MonoidalClosed.curry'_injective
  rw [MonoidalClosed.curry'_uncurry', MonoidalClosed.curry'_id]
  rfl

private def evaluationAt (c : C) : StrictEnrichedFunctor V C V ⥤ V where
  obj F := F.toEnrichedFunctor.obj c
  map f := uncurry' (f.app c)
  map_id F := uncurry'_id_app F c
  map_comp f g := uncurry'_comp_app f g c

private theorem isIso_of_components {F G : StrictEnrichedFunctor V C V} (f : F ⟶ G)
    (h : ∀ c, IsIso (uncurry' (f.app c))) : IsIso f := by
  let s := isoOfComponents (F := F.toEnrichedFunctor) (G := G.toEnrichedFunctor)
    (fun c ↦ uncurry' (f.app c))
    (by simpa only [MonoidalClosed.curry'_uncurry'] using f.naturality) h
  have hEq : s.toIso.hom = f := by
    apply StrictNatTrans.ext
    funext c
    change MonoidalClosed.curry' (uncurry' (f.app c)) = f.app c
    rw [MonoidalClosed.curry'_uncurry']
  exact hEq ▸ s.toIso.isIso_hom

open MonoidalClosed (curry)
open private swapLast naturality_uncurry from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend
open private swapLast_first_assoc from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedChangeOfIndex

private def precomposeSource {F' F G : StrictEnrichedFunctor V C V} (f : F' ⟶ F)
    {Z : V} (b : Family Z F.toEnrichedFunctor G.toEnrichedFunctor) :
    Family Z F'.toEnrichedFunctor G.toEnrichedFunctor := by
  let k (c : C) := uncurry' (f.app c)
  have h₁ := (naturality_iff k).1 (show StrictNaturality F'.toEnrichedFunctor F.toEnrichedFunctor
    (fun c ↦ MonoidalClosed.curry' (k c)) from by
      simpa only [k, MonoidalClosed.curry'_uncurry'] using f.naturality)
  refine ⟨fun c ↦ curry (k c ▷ Z ≫ uncurry (b.app c)), ?_⟩
  change IsNatural F'.toEnrichedFunctor G.toEnrichedFunctor
    (fun c ↦ curry (k c ▷ Z ≫ uncurry (b.app c)))
  intro c d
  apply (naturality_uncurry _ _ _ _).2
  simp only [MonoidalClosed.uncurry_curry]
  rw [← comp_whiskerRight_assoc, h₁ c d, comp_whiskerRight_assoc]
  have h₂ := (naturality_uncurry _ _ _ _).1 (b.naturality c d)
  rw [h₂, swapLast_first_assoc, comp_whiskerRight_assoc]

private theorem uncurry_precomposeSource {F' F G : StrictEnrichedFunctor V C V}
    (f : F' ⟶ F) {Z : V} (b : Family Z F.toEnrichedFunctor G.toEnrichedFunctor) (c : C) :
    uncurry ((precomposeSource f b).app c) = uncurry' (f.app c) ▷ Z ≫ uncurry (b.app c) :=
  MonoidalClosed.uncurry_curry _

private def precomposeSourceEquiv {F' F G : StrictEnrichedFunctor V C V}
    (e : F' ≅ F) (Z : V) :
    Family Z F.toEnrichedFunctor G.toEnrichedFunctor ≃
      Family Z F'.toEnrichedFunctor G.toEnrichedFunctor where
  toFun := precomposeSource e.hom
  invFun := precomposeSource e.inv
  left_inv b := by
    apply GradedNatTrans.ext
    funext c
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_precomposeSource, uncurry_precomposeSource, ← comp_whiskerRight_assoc]
    have h := (evaluationAt (V := V) c).congr_map e.inv_hom_id
    rw [Functor.map_comp, (evaluationAt (V := V) c).map_id] at h
    change uncurry' (e.inv.app c) ≫ uncurry' (e.hom.app c) = 𝟙 _ at h
    rw [h, id_whiskerRight, Category.id_comp]
  right_inv b := by
    apply GradedNatTrans.ext
    funext c
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_precomposeSource, uncurry_precomposeSource, ← comp_whiskerRight_assoc]
    have h := (evaluationAt (V := V) c).congr_map e.hom_inv_id
    rw [Functor.map_comp, (evaluationAt (V := V) c).map_id] at h
    change uncurry' (e.hom.app c) ≫ uncurry' (e.inv.app c) = 𝟙 _ at h
    rw [h, id_whiskerRight, Category.id_comp]

variable {D : Type i} [EnrichedCategory V D] (J : EnrichedFunctor V D C)

private structure CoendAdjunction where
  extension : StrictEnrichedFunctor V D V ⥤ StrictEnrichedFunctor V C V
  adj : extension ⊣ precompose J
  formula : ∀ H : StrictEnrichedFunctor V D V,
    PointwiseFormula (opposite J) (asOppositePresheaf H.toEnrichedFunctor)
      (asOppositePresheaf (extension.obj H).toEnrichedFunctor)
  universal : ∀ H, PointwiseUniversal (formula H)
  unit_app : ∀ (H : StrictEnrichedFunctor V D V) (d : D),
    uncurry' ((adj.unit.app H).app d) = insertUnit (formula H) (op d)
  counit_app : ∀ (M : StrictEnrichedFunctor V C V) (c : C) (d : D),
    let H := (precompose J).obj M
    (formula H).inclusion (op c) (op d) ≫ uncurry' ((adj.counit.app M).app c) =
      uncurry (M.toEnrichedFunctor.map (J.obj d) c)

set_option maxHeartbeats 500000 in
private theorem exists_coendAdjunction : Nonempty (CoendAdjunction J) := by
  classical
  choose F p hp using
    (fun H : StrictEnrichedFunctor V D V ↦
      EnrichedChangeOfIndex.covariantKanExtension J H.toEnrichedFunctor)
  choose e he hei using
    (fun (H : StrictEnrichedFunctor V D V) (M : StrictEnrichedFunctor V C V) ↦
      hp H (asOppositePresheaf M.toEnrichedFunctor) (𝟙_ V))
  let L₀ (H : StrictEnrichedFunctor V D V) := StrictEnrichedFunctor.of (F H)
  let R := precompose (U := V) J
  let E (H : StrictEnrichedFunctor V D V) (M : StrictEnrichedFunctor V C V) :
      (L₀ H ⟶ M) ≃ (H ⟶ R.obj M) :=
    (StrictNatTrans.equivGraded (F H) M.toEnrichedFunctor).trans
      ((doubleFamily (F H) M.toEnrichedFunctor (𝟙_ V)).trans
        ((e H M).trans
          ((doubleFamily H.toEnrichedFunctor (R.obj M).toEnrichedFunctor (𝟙_ V)).symm.trans
            (StrictNatTrans.equivGraded H.toEnrichedFunctor (R.obj M).toEnrichedFunctor).symm)))
  have hE (H : StrictEnrichedFunctor V D V) (M : StrictEnrichedFunctor V C V)
      (f : L₀ H ⟶ M) (d : D) :
      uncurry' ((E H M f).app d) =
        insertUnit (p H) (op d) ≫ uncurry' (f.app (J.obj d)) := by
    let a := (doubleFamily (F H) M.toEnrichedFunctor (𝟙_ V))
      (StrictNatTrans.equivGraded (F H) M.toEnrichedFunctor f)
    have h := he H M a (op d)
    change uncurry ((E H M f).app d) =
      insertUnit (p H) (op d) ▷ (𝟙_ V) ≫ uncurry (f.app (J.obj d)) at h
    unfold uncurry'
    rw [h, ← rightUnitor_inv_naturality_assoc]
  have hEr (H : StrictEnrichedFunctor V D V) (M M' : StrictEnrichedFunctor V C V)
      (g : M ⟶ M') (f : L₀ H ⟶ M) :
      E H M' (f ≫ g) = E H M f ≫ R.map g := by
    apply StrictNatTrans.ext
    funext d
    apply MonoidalClosed.uncurry'_injective
    rw [hE, uncurry'_comp_app, uncurry'_comp_app, hE, Category.assoc]
    rfl
  let L := Adjunction.leftAdjointOfEquiv E hEr
  let a := Adjunction.adjunctionOfEquivLeft E hEr
  refine ⟨L, a, p, hp, ?_, ?_⟩
  · intro H d
    change uncurry' ((E H (L₀ H) (𝟙 (L₀ H))).app d) = _
    rw [hE H (L₀ H) (𝟙 (L₀ H)) d]
    change insertUnit (p H) (op d) ≫ uncurry'
      ((EnrichedBasicsSpec.id (L₀ H).toEnrichedFunctor).app (J.obj d)) = _
    rw [uncurry'_id_app (L₀ H) (J.obj d)]
    exact Category.comp_id _
  · intro M c d
    let H := R.obj M
    let b := (doubleFamily H.toEnrichedFunctor H.toEnrichedFunctor (𝟙_ V))
      (StrictNatTrans.equivGraded H.toEnrichedFunctor H.toEnrichedFunctor (𝟙 H))
    have h := hei H M b (op c) (op d)
    let m : (F H).obj c ⊗ (𝟙_ V) ⟶ M.toEnrichedFunctor.obj c :=
      uncurry ((a.counit.app M).app c)
    let P := M.toEnrichedFunctor.obj (J.obj d)
    let X := J.obj d ⟶[V] c
    let k := uncurry (M.toEnrichedFunctor.map (J.obj d) c)
    let ι : P ⊗ X ⟶ (F H).obj c := (p H).inclusion (op c) (op d)
    change ι ▷ (𝟙_ V) ≫ m = _ at h
    change ι ≫ (ρ_ ((F H).obj c)).inv ≫ m = _
    rw [rightUnitor_inv_naturality_assoc, h]
    change (ρ_ (P ⊗ X)).inv ≫ (α_ P X (𝟙_ V)).hom ≫
      P ◁ (BraidedCategory.braiding X (𝟙_ V)).hom ≫ (α_ P (𝟙_ V) X).inv ≫
      uncurry (MonoidalClosed.id P) ▷ X ≫ k = k
    rw [← MonoidalClosed.curry'_id, MonoidalClosed.curry', MonoidalClosed.uncurry_curry,
      Category.comp_id, braiding_tensorUnit_right, whiskerLeft_comp]
    monoidal

private theorem CoendAdjunction.unit_isIso (a : CoendAdjunction J)
    (hj : EnrichedBasicsSpec.fullyFaithful J) (H : StrictEnrichedFunctor V D V) :
    IsIso (a.adj.unit.app H) := by
  apply isIso_of_components
  intro d
  rw [a.unit_app]
  exact isIso_insertUnit _ _ (fun x y ↦ hj y.unop x.unop) _ _

private theorem CoendAdjunction.counit_isIso (a : CoendAdjunction J)
    (hunit : ∀ H, IsIso (a.adj.unit.app H))
    (detect : ∀ (F G : StrictEnrichedFunctor V C V) (f : F ⟶ G),
      (∀ d : D, IsIso (uncurry' (f.app (J.obj d)))) →
      ∀ c : C, IsIso (uncurry' (f.app c)))
    (M : StrictEnrichedFunctor V C V) : IsIso (a.adj.counit.app M) := by
  apply isIso_of_components
  apply detect
  intro d
  let R := precompose (U := V) J
  let f := a.adj.unit.app (R.obj M)
  let g := R.map (a.adj.counit.app M)
  let e := evaluationAt (V := V) d
  have hf : IsIso (e.map f) := by
    have : IsIso f := hunit (R.obj M)
    exact Functor.map_isIso e f
  have ht : f ≫ g = 𝟙 _ := a.adj.right_triangle_components M
  have hg : IsIso (e.map f ≫ e.map g) := by
    rw [← e.map_comp, ht, e.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_left (e.map f) (e.map g)

private theorem CoendAdjunction.recovery (a : CoendAdjunction J)
    (hunit : ∀ H, IsIso (a.adj.unit.app H))
    (hcounit : ∀ M, IsIso (a.adj.counit.app M)) : Nonempty (PresheafRecovery J) := by
  let e := a.adj.toEquivalence.symm
  refine ⟨⟨e, rfl, a.formula, ?_, ?_⟩⟩
  · intro M d
    let R := precompose (U := V) J
    let f := a.adj.unit.app (R.obj M)
    let g := R.map (a.adj.counit.app M)
    let ev := evaluationAt (V := V) d
    have ht : f ≫ g = 𝟙 _ := a.adj.right_triangle_components M
    have hg : R.map (inv (a.adj.counit.app M)) = f := by
      apply (cancel_mono g).mp
      rw [ht, ← R.map_comp]
      simp
    have hh := congrArg ev.map hg
    change uncurry' ((inv (a.adj.counit.app M)).app (J.obj d)) =
      uncurry' ((a.adj.unit.app (R.obj M)).app d) at hh
    change uncurry' ((inv (a.adj.counit.app M)).app (J.obj d)) =
      eqToHom rfl ≫ insertUnit (a.formula (R.obj M)) (op d)
    rw [hh, a.unit_app]
    exact (Category.id_comp _).symm
  · intro M c d
    change _ ≫ uncurry' ((a.adj.counit.app M).app c) = 𝟙 _ ▷ _ ≫ _
    rw [id_whiskerRight, Category.id_comp]
    exact a.counit_app M c d

private theorem CoendAdjunction.familyRestrictionBijective (a : CoendAdjunction J)
    (hi : ∀ M, IsIso (a.adj.counit.app M))
    (F G : StrictEnrichedFunctor V C V) (Z : V) :
    Function.Bijective (restrictFamily J
      (F := F.toEnrichedFunctor) (G := G.toEnrichedFunctor) (Z := Z)) := by
  let R := precompose (U := V) J
  let H := R.obj F
  let U := R.obj G
  let L := a.extension.obj H
  let ε := a.adj.counit.app F
  letI := hi F
  obtain ⟨e, he, _⟩ := a.universal H (asOppositePresheaf G.toEnrichedFunctor) Z
  let E := (precomposeSourceEquiv (G := G) (asIso ε) Z).trans
    ((doubleFamily L.toEnrichedFunctor G.toEnrichedFunctor Z).trans
      (e.trans (doubleFamily H.toEnrichedFunctor U.toEnrichedFunctor Z).symm))
  have h₁ (d : D) :
      insertUnit (a.formula H) (op d) ≫ uncurry' (ε.app (J.obj d)) = 𝟙 (H.toEnrichedFunctor.obj d) := by
    let ev := evaluationAt (V := V) d
    have h := ev.congr_map (a.adj.right_triangle_components F)
    rw [Functor.map_comp, ev.map_id] at h
    change uncurry' ((a.adj.unit.app H).app d) ≫ uncurry' (ε.app (J.obj d)) = _ at h
    rw [a.unit_app] at h
    exact h
  have heq : (⇑E) = restrictFamily J (F := F.toEnrichedFunctor)
      (G := G.toEnrichedFunctor) (Z := Z) := by
    funext b
    apply GradedNatTrans.ext
    funext d
    apply MonoidalClosed.uncurry_injective
    let s := (doubleFamily L.toEnrichedFunctor G.toEnrichedFunctor Z) (precomposeSource ε b)
    have hs := he s (op d)
    change uncurry ((E b).app d) = insertUnit (a.formula H) (op d) ▷ Z ≫
      uncurry ((precomposeSource ε b).app (J.obj d)) at hs
    change uncurry ((E b).app d) = uncurry (b.app (J.obj d))
    rw [hs, uncurry_precomposeSource, ← comp_whiskerRight_assoc, h₁]
    have hId := id_whiskerRight (F.toEnrichedFunctor.obj (J.obj d)) Z
    exact (congrArg (fun z ↦ z ≫ uncurry (b.app (J.obj d))) hId).trans (Category.id_comp _)
  exact heq ▸ E.bijective

/-- A fully faithful inclusion that detects isomorphisms on values induces
enriched presheaf restriction, with extension by small coends. -/
def presheafRestriction_of_detectsIso (hj : EnrichedBasicsSpec.fullyFaithful J)
    (detect : ∀ (F G : StrictEnrichedFunctor V C V) (f : F ⟶ G),
      (∀ d : D, IsIso (uncurry' (f.app (J.obj d)))) →
      ∀ c : C, IsIso (uncurry' (f.app c))) : PresheafRestriction J :=
  let a := Classical.choice (exists_coendAdjunction J)
  let hu := CoendAdjunction.unit_isIso J a hj
  let hc := CoendAdjunction.counit_isIso J a hu detect
  let r := Classical.choice (CoendAdjunction.recovery J a hu hc)
  presheafRestriction_of_families J r (fun F G Z ↦
    CoendAdjunction.familyRestrictionBijective J a hc
      (StrictEnrichedFunctor.of F) (StrictEnrichedFunctor.of G) Z)

end CoendAdjunction

section AbsoluteSections

open MonoidalClosed (curry' uncurry')
open private op_postcomp op_precomp isoOfOrdinaryComponents from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve
open private changeVertex_bijective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

/-- A natural transformation that is invertible on an absolute presentation
is invertible at its vertex. This works with arbitrary weights. -/
private theorem isIso_of_image_sections {D : Type i} [EnrichedCategory V D]
    {C : Type u} [EnrichedCategory V C] {W : EnrichedFunctor V D V}
    {T : EnrichedFunctor V D Cᵒᵖ} {x : C}
    (l : ∀ d, W.obj d ⟶ (T.obj d).unop ⟶[V] x)
    {F G : StrictEnrichedFunctor V C V} (f : F ⟶ G)
    (hF : ∃ p : SectionCone W (T.comp V (opposite F.toEnrichedFunctor)) (F.toEnrichedFunctor.obj x),
      IsUniversal p ∧ ∀ d, leg p d = l d ≫ F.toEnrichedFunctor.map (T.obj d).unop x)
    (hG : ∃ q : SectionCone W (T.comp V (opposite G.toEnrichedFunctor)) (G.toEnrichedFunctor.obj x),
      IsUniversal q ∧ ∀ d, leg q d = l d ≫ G.toEnrichedFunctor.map (T.obj d).unop x)
    (h : ∀ d, IsIso (uncurry' (f.app (T.obj d).unop))) : IsIso (uncurry' (f.app x)) := by
  obtain ⟨p, hp, lp⟩ := hF
  obtain ⟨q, hq, lq⟩ := hG
  let S := T.comp V (opposite F.toEnrichedFunctor)
  let U := T.comp V (opposite G.toEnrichedFunctor)
  let a (d : D) : U.obj d ≅ S.obj d := (asIso (uncurry' (f.app (T.obj d).unop))).op
  have ha (d : D) : eHomEquiv V (a d).hom = f.app (T.obj d).unop := by
    change curry' (uncurry' (f.app (T.obj d).unop)) = _
    rw [MonoidalClosed.curry'_uncurry']
  let α : StrictNatIso U S := isoOfOrdinaryComponents a (by
    intro d e
    change (T.map d e ≫ G.toEnrichedFunctor.map (T.obj e).unop (T.obj d).unop) ≫
        enrichedPostcomp (op (G.toEnrichedFunctor.obj (T.obj d).unop))
          (curry' (uncurry' (f.app (T.obj e).unop))) =
      (T.map d e ≫ F.toEnrichedFunctor.map (T.obj e).unop (T.obj d).unop) ≫
        enrichedPrecomp (curry' (uncurry' (f.app (T.obj d).unop)))
          (op (F.toEnrichedFunctor.obj (T.obj e).unop))
    simp only [MonoidalClosed.curry'_uncurry']
    rw [op_postcomp, op_precomp, Category.assoc, Category.assoc]
    exact congrArg (T.map d e ≫ ·) (f.naturality (T.obj e).unop (T.obj d).unop).symm)
  let u := ForgetEnrichment.homOf V (f.app x)
  have hq' := isUniversal_changeDiagram q α hq
  have he : changeVertex p u = changeDiagram q α.hom := by
    apply family_ext
    intro d
    change leg (changeVertex p u) d = leg (changeDiagram q α.hom) d
    rw [changeVertex_leg, changeDiagram_leg, lp, lq]
    have hα : α.hom.app d = f.app (T.obj d).unop := ha d
    rw [hα]
    change (l d ≫ _) ≫ enrichedPostcomp (F.toEnrichedFunctor.obj (T.obj d).unop) (f.app x) =
      (l d ≫ _) ≫ enrichedPrecomp (f.app (T.obj d).unop) (G.toEnrichedFunctor.obj x)
    rw [Category.assoc, Category.assoc, f.naturality_hom]
  obtain ⟨e, he'⟩ := EnrichedPointwise.universalVertexIso p hp (changeDiagram q α.hom) hq'
  have hu : u = e.hom := (changeVertex_bijective p hp _).1 (he.trans he'.symm)
  let e' := (ForgetEnrichment.equivFunctor V V).mapIso e
  have hu' : uncurry' (f.app x) = e'.hom := congrArg (ForgetEnrichment.equivFunctor V V).map hu
  rw [hu']
  infer_instance

variable {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
  {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A₀ K} (hI : ArityHypotheses Φ I)
  {C : Type u} [EnrichedCategory V C]
  (Q : EnrichedFunctor V (AllArities (K := K) Φ)ᵒᵖ C)

private abbrev oppositeArityDiagram :
    EnrichedFunctor V (AllArities (K := K) Φ) Cᵒᵖ :=
  (doubleOpposite (EnrichedFunctor.id V (AllArities (K := K) Φ))).comp V (opposite Q)

private theorem absoluteImageSection (absolutes : AbsolutePresentations.{w,v,i,u,v})
    (hLoc : LocallySmall Φ) (hSat : Saturated Φ) (hAx : AxiomA Φ) (hB : B1 Φ K)
    (M : EnrichedFunctor V C V) (a : AllArities (K := K) Φ) :
    let W := limitWeight I a.val
    let T := (smallInclusion hI).comp V (oppositeArityDiagram Q)
    ∃ p : SectionCone W (T.comp V (opposite M)) (M.obj (Q.obj (op a))),
      IsUniversal p ∧ ∀ d, leg p d =
        Q.map (op ((smallInclusion hI).obj d)) (op a) ≫
          M.map (Q.obj (op ((smallInclusion hI).obj d))) (Q.obj (op a)) := by
  let W := limitWeight I a.val
  let κ := smallInclusion hI
  let R := oppositeArityDiagram Q
  let F := R.comp V (opposite M)
  let x := M.obj (Q.obj (op a))
  obtain ⟨_, _, hA⟩ := absolutes Φ I hLoc hSat hAx hB hI
  obtain ⟨_, _, _, hP⟩ := hA a.val a.property
  obtain ⟨q, hq, hl⟩ := (hP (Presentable Φ) a.property hI.presentable F).2
  let eq := dualSections_eq (κ.comp V F) x
  let p : SectionCone W (κ.comp V F) x := by
    change StrictNatTrans W (sections (κ.comp V F) x)
    exact eq ▸ q
  have hp (d : A₀) : leg p d = leg q d := eq_of_heq (leg_cast eq q d)
  have hu : IsUniversal p := (dualLegs p q hp).2 hq
  have hleg (d : A₀) : leg p d =
      Q.map (op (κ.obj d)) (op a) ≫ M.map (Q.obj (op (κ.obj d))) (Q.obj (op a)) := by
    have h := hl d
    change leg q d = (𝟙 _ ≫ Q.map (op (κ.obj d)) (op a)) ≫
      M.map (Q.obj (op (κ.obj d))) (Q.obj (op a)) at h
    exact (hp d).trans (by simpa only [Category.id_comp] using h)
  have he : ∃ r : SectionCone W (κ.comp V (R.comp V (opposite M))) x,
      IsUniversal r ∧ ∀ d, HEq (leg r d) (Q.map (op (κ.obj d)) (op a) ≫
        M.map (Q.obj (op (κ.obj d))) (Q.obj (op a))) :=
    ⟨p, hu, fun d ↦ heq_of_eq (hleg d)⟩
  rw [← enriched_assoc] at he
  obtain ⟨r, hr, hrl⟩ := he
  exact ⟨r, hr, fun d ↦ eq_of_heq (hrl d)⟩

private theorem detectsComponents (absolutes : AbsolutePresentations.{w,v,i,u,v})
    (hLoc : LocallySmall Φ) (hSat : Saturated Φ) (hAx : AxiomA Φ) (hB : B1 Φ K)
    (hQ : Function.Surjective Q.obj) {D : Type i} [EnrichedCategory V D]
    (J : EnrichedFunctor V D C) (t : A₀ → D)
    (ht : ∀ d, Q.obj (op ((smallInclusion hI).obj d)) = J.obj (t d))
    (F G : StrictEnrichedFunctor V C V) (f : F ⟶ G)
    (hf : ∀ d : D, IsIso (uncurry' (f.app (J.obj d)))) (x : C) :
    IsIso (uncurry' (f.app x)) := by
  obtain ⟨a, rfl⟩ := hQ x
  let κ := smallInclusion hI
  let T := κ.comp V (oppositeArityDiagram Q)
  apply isIso_of_image_sections (T := T) (W := limitWeight I a.unop.val)
    (fun d ↦ Q.map (op (κ.obj d)) a) f
  · exact absoluteImageSection hI Q absolutes hLoc hSat hAx hB F.toEnrichedFunctor a.unop
  · exact absoluteImageSection hI Q absolutes hLoc hSat hAx hB G.toEnrichedFunctor a.unop
  · intro d
    change IsIso (uncurry' (f.app (Q.obj (op (κ.obj d)))))
    exact (ht d).symm ▸ hf (t d)

end AbsoluteSections

section ArityContinuity

variable {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
    {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A₀ K}

/-- The small arities preserve the specified limits in the opposite of the
full subcategory of presentables. -/
theorem smallInclusion_opposite_continuous (hI : ArityHypotheses Φ I) :
    Continuous Φ (opposite (smallInclusion hI)) := by
  let ι := fullInclusion (V := V) (K := K) (Presentable Φ)
  have hFull : EnrichedBasicsSpec.fullyFaithful (opposite ι) := fun _ _ ↦ by
    change IsIso (𝟙 (_ : V))
    infer_instance
  apply continuous_of_comp hFull
  have eq : (opposite (smallInclusion hI)).comp V (opposite ι) = opposite I := by
    refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
    intro a b
    change (I.map b.unop a.unop ≫ 𝟙 _) ≫ 𝟙 _ = I.map b.unop a.unop
    simp
  rw [eq]
  intro D _ W hW H
  exact opposite_preserves Φ I hI.preservesColimits W hW H

end ArityContinuity

section LabelledTheory

variable {A₀ : Type i} [EnrichedCategory V A₀] {A : Type u} [EnrichedCategory V A]
  {Φ : Class.{w,v,i} V} (κ : EnrichedFunctor V A₀ A) (E : Lawvere (A := A) Φ)

private def labelMap : (Label A₀)ᵒᵖ → E.L :=
  fun d ↦ E.lawvereArity.obj (op (κ.obj d.unop.arity))

@[instance_reducible]
private def labelEnrichment : EnrichedCategory V (Label A₀)ᵒᵖ where
  Hom x y := labelMap κ E x ⟶[V] labelMap κ E y
  id x := eId V (labelMap κ E x)
  comp x y z := eComp V (labelMap κ E x) (labelMap κ E y) (labelMap κ E z)
  id_comp x y := e_id_comp V (labelMap κ E x) (labelMap κ E y)
  comp_id x y := e_comp_id V (labelMap κ E x) (labelMap κ E y)
  assoc x y z t := e_assoc V (labelMap κ E x) (labelMap κ E y)
    (labelMap κ E z) (labelMap κ E t)

private def labelInclusion :
    letI := labelEnrichment κ E
    EnrichedFunctor V (Label A₀)ᵒᵖ E.L :=
  letI := labelEnrichment κ E
  { obj := labelMap κ E
    map := fun _ _ ↦ 𝟙 _
    map_id := fun _ ↦ Category.comp_id _
    map_comp := fun a b c ↦ by
      change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫
        eComp V (labelMap κ E a) (labelMap κ E b) (labelMap κ E c)
      simp
      rfl }

private def restrictedArity :
    letI := labelEnrichment κ E
    EnrichedFunctor V A₀ᵒᵖ (Label A₀)ᵒᵖ :=
  letI := labelEnrichment κ E
  { obj := opLabelEquiv A₀
    map := ((opposite κ).comp V E.lawvereArity).map
    map_id := ((opposite κ).comp V E.lawvereArity).map_id
    map_comp := ((opposite κ).comp V E.lawvereArity).map_comp }

private theorem restrictedArity_square :
    letI := labelEnrichment κ E
    (opposite κ).comp V E.lawvereArity =
      (restrictedArity κ E).comp V (labelInclusion κ E) := by
  refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
  intro a b
  change ((opposite κ).comp V E.lawvereArity).map a b ≫ 𝟙 _ =
    ((opposite κ).comp V E.lawvereArity).map a b ≫ 𝟙 _
  rfl

/-- A full theory restricts to the small labels whenever the corresponding
opposite arity functor preserves the `Φ`-limits. -/
def smallTheory (hκ : Continuous Φ (opposite κ)) : SmallTheory κ E := by
  letI := labelEnrichment κ E
  have hfull : EnrichedBasicsSpec.fullyFaithful (labelInclusion κ E) := fun a b ↦ by
    change IsIso (𝟙 (labelMap κ E a ⟶[V] labelMap κ E b))
    infer_instance
  have hcont : Continuous Φ (restrictedArity κ E) := by
    apply continuous_of_comp hfull
    rw [← restrictedArity_square κ E]
    exact continuous_comp hκ (show Continuous Φ E.lawvereArity from E.property)
  let E₀ := LawvereTheory.ofArityFunctor (labelEnrichment κ E) (restrictedArity κ E)
    (fun a ↦ show (opLabelEquiv A₀) a = (opLabelEquiv A₀) a from rfl) hcont
  exact ⟨E₀, labelInclusion κ E, hfull, restrictedArity_square κ E⟩

variable {κ E}

private theorem arityPrecomposition (S : SmallTheory κ E) (M : StrictEnrichedFunctor V E.L V) :
    (opposite κ).comp V (E.lawvereArity.comp V M.toEnrichedFunctor) =
      S.theory.lawvereArity.comp V (S.incl.comp V M.toEnrichedFunctor) := by
  rw [← enriched_assoc, S.square, enriched_assoc]

/-- Continuity on all arities implies continuity on the fixed small arities. -/
theorem small_model_of_full (S : SmallTheory κ E) (hκ : Continuous Φ (opposite κ))
    (M : StrictEnrichedFunctor V E.L V)
    (hM : Continuous Φ (E.lawvereArity.comp V M.toEnrichedFunctor)) :
    Continuous Φ (S.theory.lawvereArity.comp V (S.incl.comp V M.toEnrichedFunctor)) := by
  rw [← arityPrecomposition S M]
  exact continuous_comp hκ hM

end LabelledTheory

section PresheafComparisons

variable {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
    {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A₀ K} (hI : ArityHypotheses Φ I)
    (absolutes : AbsolutePresentations.{w,v,i,u,v})
    (hLoc : LocallySmall Φ) (hSat : Saturated Φ) (hAx : AxiomA Φ) (hB : B1 Φ K)

/-- Restriction from all presentable arities to the given small subcategory. -/
def arityPresheafRestriction : PresheafRestriction (opposite (smallInclusion hI)) := by
  let κ := smallInclusion hI
  let Q := EnrichedFunctor.id V (AllArities (K := K) Φ)ᵒᵖ
  apply presheafRestriction_of_detectsIso (opposite κ) (fun x y ↦ hI.fullyFaithful y.unop x.unop)
  exact detectsComponents hI Q absolutes hLoc hSat hAx hB (fun x ↦ ⟨x, rfl⟩)
    (opposite κ) op (fun _ ↦ rfl)

/-- Restriction from a full labelled theory to its fixed small labels. -/
def theoryPresheafRestriction {E : Lawvere (A := AllArities (K := K) Φ) Φ}
    (S : SmallTheory (smallInclusion hI) E) : PresheafRestriction S.incl := by
  apply presheafRestriction_of_detectsIso S.incl S.full
  refine detectsComponents hI E.lawvereArity absolutes hLoc hSat hAx hB
    (LawvereTheory.arities_bijective E).surjective S.incl
    (fun d ↦ S.theory.lawvereArity.obj (op d)) ?_
  intro d
  exact congrArg (fun f : EnrichedFunctor V A₀ᵒᵖ E.L ↦ f.obj (op d)) S.square

end PresheafComparisons

section ModelTest

variable {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
    {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A₀ K} (hI : ArityHypotheses Φ I)

private theorem restrictedNerve_eq (x : K) :
    (opposite (smallInclusion hI)).comp V
        (nerve (fullInclusion (V := V) (K := K) (Presentable Φ)) x) =
      nerve I x := by
  refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
  intro a b
  change (I.map b.unop a.unop ≫ (𝟙 _) ≫ (homTo x).map _ _) ≫ 𝟙 _ =
    I.map b.unop a.unop ≫ (homTo x).map _ _
  simp

/-- The model test on all arities follows from full faithfulness of arity
restriction and the small weighted nerve theorem. -/
theorem modelTest_of_arity_restriction
    (hLoc : LocallySmall Φ) (hSat : Saturated Φ) (hAx : AxiomA Φ)
    (hK : SmallWeightedCocomplete (V := V) K)
    (hFullColimits : Cocontinuous Φ (fullInclusion (V := V) (K := K) (Presentable Φ)))
    (RA : PresheafRecovery (opposite (smallInclusion hI)))
    {E : Lawvere (A := AllArities (K := K) Φ) Φ} (S : SmallTheory (smallInclusion hI) E) :
    modelTest S := by
  intro M
  refine ⟨small_model_of_full S (smallInclusion_opposite_continuous hI) M, ?_⟩
  intro hM
  let F := StrictEnrichedFunctor.of (E.lawvereArity.comp V M.toEnrichedFunctor)
  let R := precompose (U := V) (opposite (smallInclusion hI))
  have hRF : Continuous Φ (R.obj F).toEnrichedFunctor := by
    change Continuous Φ ((opposite (smallInclusion hI)).comp V
      (E.lawvereArity.comp V M.toEnrichedFunctor))
    rw [arityPrecomposition S M]
    exact hM
  obtain ⟨N, hN, _, _, _, hImage, _⟩ :=
    WeightedArityNerve.weightedNerve Φ NaturalHom.pointwiseOperations I hLoc hSat hAx hK hI
  obtain ⟨x, ⟨e⟩⟩ := (hImage (R.obj F)).mpr hRF
  let ι := fullInclusion (V := V) (K := K) (Presentable Φ)
  let G := StrictEnrichedFunctor.of (nerve ι x)
  have hg : N.obj x = R.obj G := (hN.1 x).trans (restrictedNerve_eq hI x).symm
  have h : Nonempty (R.obj F ≅ R.obj G) := ⟨e ≪≫ eqToIso hg⟩
  dsimp only [R] at h
  rw [← RA.restriction] at h
  obtain ⟨e₀⟩ := h
  have e₁ : F ≅ G := RA.equivalence.fullyFaithfulFunctor.preimageIso e₀
  apply continuous_of_iso e₁.symm
  exact full_nerve_continuous hFullColimits x

end ModelTest

section ModelComparison

variable {A₀ : Type i} [EnrichedCategory V A₀] {A : Type u} [EnrichedCategory V A]
  {Φ : Class.{w,v,i} V} {κ : EnrichedFunctor V A₀ A} {E : Lawvere (A := A) Φ}
  (S : SmallTheory κ E) (h : modelTest S) (RB : PresheafRestriction S.incl)

private abbrev modelProperty {W : Type*} [EnrichedCategory V W] (E₁ : Lawvere (A := W) Φ) : ObjectProperty (StrictEnrichedFunctor V E₁.L V) :=
  fun M ↦ Continuous Φ (E₁.lawvereArity.comp V M.toEnrichedFunctor)

private abbrev modelInclusion {W : Type*} [EnrichedCategory V W] (E₁ : Lawvere (A := W) Φ) : Model E₁ ⥤ StrictEnrichedFunctor V E₁.L V :=
  (modelProperty E₁).ι

private theorem smallModelProperty_closed :
    (modelProperty S.theory).IsClosedUnderIsomorphisms :=
  ⟨fun {M P} e hm ↦ continuous_of_iso ((precompose S.theory.lawvereArity).mapIso e) hm⟩

include RB in
/-- Full and small models form equivalent ordinary categories under restriction. -/
theorem modelRestriction_isEquivalence : (restrictModels S h).IsEquivalence := by
  let R := precompose (U := V) S.incl
  letI : R.IsEquivalence := by
    change (precompose S.incl).IsEquivalence
    rw [← RB.recovery.restriction]
    exact RB.recovery.equivalence.isEquivalence_functor
  letI := smallModelProperty_closed S
  have hp : (modelProperty S.theory).inverseImage R = modelProperty E :=
    funext (fun M ↦ propext (h M).symm)
  let e := R.asEquivalence.congrFullSubcategory hp
  exact e.isEquivalence_functor

private abbrev modelEnrichment {W : Type*} [EnrichedCategory V W] (E₁ : Lawvere (A := W) Φ)
    (e : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V E₁.L V)) :
    EnrichedOrdinaryCategory V (Model E₁) :=
  letI := e
  inferInstanceAs (EnrichedOrdinaryCategory V (modelProperty E₁).FullSubcategory)

private def modelInclusionAction {W : Type*} [EnrichedCategory V W] (E₁ : Lawvere (A := W) Φ)
    (e : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V E₁.L V)) :
    @HomAction V _ _ (Model E₁) (StrictEnrichedFunctor V E₁.L V)
      _ _ (modelEnrichment E₁ e) e (modelInclusion E₁) :=
  letI := e
  letI : EnrichedOrdinaryCategory V (Model E₁) := modelEnrichment E₁ e
  { map := fun _ _ ↦ 𝟙 _
    map_id := fun _ ↦ Category.comp_id _
    map_comp := fun _ _ _ ↦ by
      change _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
      simp
      rfl
    map_unit := fun _ ↦ Category.comp_id _ }

private def modelRestrictionComparison :
    letI := modelEnrichment E RB.fullEnrichment
    letI := modelEnrichment S.theory RB.smallEnrichment
    RestrictionEquivalence (V := V) (restrictModels S h) :=
  letI := RB.fullEnrichment
  letI := RB.smallEnrichment
  letI := modelEnrichment E RB.fullEnrichment
  letI := modelEnrichment S.theory RB.smallEnrichment
  { ordinary := modelRestriction_isEquivalence S h RB
    action :=
      { map := fun M P ↦ RB.enriched.action.map M.obj P.obj
        map_id := fun M ↦ RB.enriched.action.map_id M.obj
        map_comp := fun M P Q ↦ RB.enriched.action.map_comp M.obj P.obj Q.obj
        map_unit := fun f ↦ RB.enriched.action.map_unit f.hom }
    fullyFaithful := fun M P ↦ RB.enriched.fullyFaithful M.obj P.obj }

end ModelComparison

section Triangles

open private strictHom_heq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions

private abbrev homTransport {C : Type*} [EnrichedCategory V C]
    {x y x' y' : C} (hx : x = x') (hy : y = y') :
    (x ⟶[V] y) ⟶ (x' ⟶[V] y') :=
  eqToHom (congrArg₂ (fun (x y : C) ↦ x ⟶[V] y) hx hy)

private theorem homTransport_id {C : Type*} [EnrichedCategory V C]
    {x y : C} (e : x = y) :
    eId V x ≫ homTransport e e = eId V y := by
  subst e
  simp

private theorem homTransport_comp {C : Type*} [EnrichedCategory V C]
    {x y z x' y' z' : C} (e : x = x') (f : y = y') (g : z = z') :
    eComp V x y z ≫ homTransport e g =
      (homTransport e f ⊗ₘ homTransport f g) ≫ eComp V x' y' z' := by
  subst e
  subst f
  subst g
  simp

private theorem homTransport_cancel {C : Type*} [EnrichedCategory V C]
    {x y x' y' : C} (e : x = x') (f : y = y') :
    (homTransport (V := V) e.symm f.symm ≫ homTransport e f) = 𝟙 (x' ⟶[V] y') := by
  subst e
  subst f
  simp

private theorem liftsThroughFullyFaithful {C D E : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] [EnrichedCategory V E]
    (F : EnrichedFunctor V C E) (G : EnrichedFunctor V D E)
    (hG : EnrichedBasicsSpec.fullyFaithful G) (g : C → D)
    (hg : ∀ x, G.obj (g x) = F.obj x) :
    ∃ L : EnrichedFunctor V C D, L.obj = g ∧ L.comp V G = F := by
  letI (x y : D) := hG x y
  let l (x y : C) : (x ⟶[V] y) ⟶ (g x ⟶[V] g y) :=
    F.map x y ≫ homTransport (hg x).symm (hg y).symm ≫ inv (G.map (g x) (g y))
  have hl (x y : C) : l x y ≫ G.map (g x) (g y) =
      F.map x y ≫ homTransport (hg x).symm (hg y).symm := by
    simp [l]
  let L : EnrichedFunctor V C D :=
    { obj := g
      map := l
      map_id := fun x ↦ (cancel_mono (G.map (g x) (g x))).mp (by
        rw [Category.assoc, hl, G.map_id, ← Category.assoc, F.map_id, homTransport_id])
      map_comp := fun x y z ↦ (cancel_mono (G.map (g x) (g z))).mp (by
        rw [Category.assoc, hl, F.map_comp_assoc,
          homTransport_comp (hg x).symm (hg y).symm (hg z).symm, Category.assoc, G.map_comp,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hl, hl]) }
  refine ⟨L, rfl, ?_⟩
  refine EnrichedFunctor.ext V (F := _) (G := _) hg ?_
  intro x y
  change (l x y ≫ G.map (g x) (g y)) ≫ homTransport (hg x) (hg y) = _
  rw [hl, Category.assoc, homTransport_cancel, Category.comp_id]

private theorem comp_fullyFaithful_cancel {C D E : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] [EnrichedCategory V E]
    {F H : EnrichedFunctor V C D} (G : EnrichedFunctor V D E)
    (hG : EnrichedBasicsSpec.fullyFaithful G) (ho : F.obj = H.obj)
    (hc : F.comp V G = H.comp V G) : F = H := by
  cases F with
  | mk f fm fi fc =>
    cases H with
    | mk g gm gi gc =>
      change f = g at ho
      subst g
      refine EnrichedFunctor.ext V (F := _) (G := _) (fun _ ↦ rfl) ?_
      intro x y
      rw [eqToHom_refl, Category.comp_id]
      have hh := congrArg (fun (F : EnrichedFunctor V C E) ↦ HEq (F.map x y)
        (gm x y ≫ G.map (f x) (f y))) hc
      have h' : fm x y ≫ G.map (f x) (f y) = gm x y ≫ G.map (f x) (f y) :=
        eq_of_heq (hh.mpr HEq.rfl)
      have := hG (f x) (f y)
      exact (cancel_mono (G.map (f x) (f y))).mp h'

private theorem precompose_comp {C D E : Type*} [EnrichedCategory V C]
    [EnrichedCategory V D] [EnrichedCategory V E]
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D E) :
    precompose (U := V) G ⋙ precompose F = precompose (F.comp V G) := by
  have ho (M : StrictEnrichedFunctor V E V) :
      ((precompose G ⋙ precompose F).obj M) = (precompose (F.comp V G)).obj M :=
    (enriched_assoc F G M.toEnrichedFunctor).symm
  apply Functor.hext ho
  intro M P f
  exact strictHom_heq (ho M) (ho P) (fun _ ↦ HEq.rfl)

variable {A₀ : Type i} [EnrichedCategory V A₀] {A : Type u} [EnrichedCategory V A]
  {Φ : Class.{w,v,i} V} {κ : EnrichedFunctor V A₀ A} {E E' : Lawvere (A := A) Φ}

private theorem modelTriangle_restrict
    (S : SmallTheory κ E) (S' : SmallTheory κ E') (f : E ⟶ E') :
    ∃ f₀ : S.theory ⟶ S'.theory,
      S.incl.comp V (triangleFunctor f) = (triangleFunctor f₀).comp V S'.incl := by
  let j := Equiv.ofBijective _ (LawvereTheory.arities_bijective S.theory)
  let g (d : S.theory.L) := S'.theory.lawvereArity.obj (j.symm d)
  have h₁ (a : A₀ᵒᵖ) :
      S.incl.obj (S.theory.lawvereArity.obj a) = E.lawvereArity.obj ((opposite κ).obj a) :=
    (congrArg (fun (F : EnrichedFunctor V A₀ᵒᵖ E.L) ↦ F.obj a) S.square).symm
  have h₂ (a : A₀ᵒᵖ) :
      S'.incl.obj (S'.theory.lawvereArity.obj a) = E'.lawvereArity.obj ((opposite κ).obj a) :=
    (congrArg (fun (F : EnrichedFunctor V A₀ᵒᵖ E'.L) ↦ F.obj a) S'.square).symm
  have h₃ (a : Aᵒᵖ) : (triangleFunctor f).obj (E.lawvereArity.obj a) = E'.lawvereArity.obj a :=
    congrArg (fun (F : EnrichedFunctor V Aᵒᵖ E'.L) ↦ F.obj a) (LawvereTheory.triangle_commutes f)
  have hg (d : S.theory.L) : S'.incl.obj (g d) = (S.incl.comp V (triangleFunctor f)).obj d := by
    obtain ⟨a, rfl⟩ := j.surjective d
    change S'.incl.obj (S'.theory.lawvereArity.obj (j.symm (j a))) =
      (triangleFunctor f).obj (S.incl.obj (S.theory.lawvereArity.obj a))
    rw [j.symm_apply_apply, h₁, h₂, h₃]
  obtain ⟨L, hL, hfac⟩ := liftsThroughFullyFaithful _ S'.incl S'.full g hg
  have hcomm : S.theory.lawvereArity.comp V L = S'.theory.lawvereArity := by
    apply comp_fullyFaithful_cancel S'.incl S'.full
    · funext a
      change L.obj (S.theory.lawvereArity.obj a) = _
      rw [hL]
      change S'.theory.lawvereArity.obj (j.symm (j a)) = _
      rw [j.symm_apply_apply]
    · rw [enriched_assoc, hfac, ← enriched_assoc, ← S.square, enriched_assoc,
        show E.lawvereArity.comp V (triangleFunctor f) = E'.lawvereArity from
          LawvereTheory.triangle_commutes f, S'.square]
  let f₀ : S.theory ⟶ S'.theory := ObjectProperty.homMk ⟨L, hcomm⟩
  exact ⟨f₀, hfac.symm⟩

/-- Model restriction commutes with precomposition by the restricted triangle. -/
theorem modelRestriction_natural (S : SmallTheory κ E) (h : modelTest S)
    (S' : SmallTheory κ E') (h' : modelTest S') (f : E ⟶ E') :
    RestrictsTriangles S h S' h' f := by
  obtain ⟨f₀, hf⟩ := modelTriangle_restrict S S' f
  refine ⟨f₀, LawvereTheory.restrict f, LawvereTheory.restrict f₀, hf, rfl, rfl, ?_⟩
  let L := LawvereTheory.restrict f ⋙ restrictModels S h
  let R := restrictModels S' h' ⋙ LawvereTheory.restrict f₀
  have hLR : L ⋙ modelInclusion S.theory = R ⋙ modelInclusion S.theory := by
    change (modelInclusion E') ⋙ (precompose (triangleFunctor f) ⋙ precompose S.incl) =
      (modelInclusion E') ⋙ (precompose S'.incl ⋙ precompose (triangleFunctor f₀))
    rw [precompose_comp, precompose_comp, hf]
  exact ⟨((modelProperty S.theory).fullyFaithfulι.whiskeringRight _).preimageIso (eqToIso hLR)⟩

end Triangles

section EnrichedActions

open EnrichedNaturalHomSpec

variable {D : Type i} [EnrichedCategory V D] {C : Type u} [EnrichedCategory V C]
  {J : EnrichedFunctor V D C}
  {e : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V C V)}
  (rep : PresheafHomRepresentation J e)

private theorem represented_hom_ext
    {F G : StrictEnrichedFunctor V C V} {Z : V} {f g : Z ⟶ e.toEnrichedCategory.Hom F G}
    (h : ∀ c, f ≫ rep.component F G c = g ≫ rep.component F G c) : f = g := by
  apply (cancel_mono (rep.comparison F G).hom).mp
  apply NaturalHom.hom_ext
  intro d
  simpa only [Category.assoc, rep.restrict_component, proj_eq_π] using h (J.obj d)

private def liftFamily (F G : StrictEnrichedFunctor V C V) {Z : V}
    (m : ∀ c, Z ⟶ (ihom (F.toEnrichedFunctor.obj c)).obj (G.toEnrichedFunctor.obj c))
    (hm : IsNatural F.toEnrichedFunctor G.toEnrichedFunctor m) :
    Z ⟶ e.toEnrichedCategory.Hom F G :=
  Classical.choose (((rep.represents F G Z m).mp hm).exists)

@[reassoc]
private theorem liftFamily_component (F G : StrictEnrichedFunctor V C V) {Z : V}
    (m : ∀ c, Z ⟶ (ihom (F.toEnrichedFunctor.obj c)).obj (G.toEnrichedFunctor.obj c))
    (hm : IsNatural F.toEnrichedFunctor G.toEnrichedFunctor m) (c : C) :
    liftFamily rep F G m hm ≫ rep.component F G c = m c :=
  Classical.choose_spec (((rep.represents F G Z m).mp hm).exists) c

variable {X : Type*} [Category X] [EnrichedOrdinaryCategory V X]

/-- The represented families determine an enriched map on hom-objects. -/
private def actionOfFamilies (R : X ⥤ StrictEnrichedFunctor V C V)
    (m : ∀ (x y : X) (c : C),
      (x ⟶[V] y) ⟶ (ihom ((R.obj x).toEnrichedFunctor.obj c)).obj ((R.obj y).toEnrichedFunctor.obj c))
    (hn : ∀ x y, IsNatural (R.obj x).toEnrichedFunctor (R.obj y).toEnrichedFunctor (m x y))
    (hi : ∀ x c, eId V x ≫ m x x c = eId V ((R.obj x).toEnrichedFunctor.obj c))
    (hc : ∀ x y z c, eComp V x y z ≫ m x z c = (m x y c ⊗ₘ m y z c) ≫
      eComp V ((R.obj x).toEnrichedFunctor.obj c) ((R.obj y).toEnrichedFunctor.obj c)
        ((R.obj z).toEnrichedFunctor.obj c))
    (hu : ∀ (x y : X) (f : x ⟶ y) (c : C), eHomEquiv V f ≫ m x y c = (R.map f).app c) :
    letI := e
    HomAction (V := V) R :=
  letI := e
  { map := fun x y ↦ liftFamily rep _ _ (m x y) (hn x y)
    map_id := fun x ↦ by
      apply represented_hom_ext rep
      intro c
      rw [Category.assoc, liftFamily_component]
      exact (hi x c).trans (rep.identity_component (R.obj x) c).symm
    map_comp := fun x y z ↦ by
      apply represented_hom_ext rep
      intro c
      rw [Category.assoc, liftFamily_component, Category.assoc]
      have h := rep.composition_component (R.obj x) (R.obj y) (R.obj z) c
      change eComp V (R.obj x) (R.obj y) (R.obj z) ≫ _ = _ at h
      rw [h, tensorHom_comp_tensorHom_assoc, liftFamily_component, liftFamily_component]
      exact hc x y z c
    map_unit := fun {x y} f ↦ by
      apply represented_hom_ext rep
      intro c
      rw [Category.assoc, liftFamily_component]
      exact (hu x y f c).trans (rep.strict_component (R.obj x) (R.obj y) (R.map f) c).symm }

end EnrichedActions

section NerveAndArity

open EnrichedNaturalHomSpec
open private nerve_natural from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
open private fullyFaithful_of_flatPresentations from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

variable {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
  {A : Type*} [EnrichedCategory V A] {Φ : Class.{w,v,i} V}
  {κ : EnrichedFunctor V A₀ A} {E : Lawvere (A := A) Φ}
  (S : SmallTheory κ E) (h : modelTest S)
  (RA : PresheafRestriction (opposite κ)) (RB : PresheafRestriction S.incl)
  (ι : EnrichedFunctor V A K)

private def largeNerveAction :
    letI := RA.fullEnrichment
    HomAction (V := V) (arityNerveFunctor ι) :=
  actionOfFamilies RA.families (arityNerveFunctor ι)
    (fun x y d ↦ (homFrom (V := V) (ι.obj d.unop)).map
      (ForgetEnrichment.to V x) (ForgetEnrichment.to V y))
    (fun x y ↦ nerve_natural ι (ForgetEnrichment.to V x) (ForgetEnrichment.to V y))
    (fun x d ↦ (homFrom (V := V) (ι.obj d.unop)).map_id (ForgetEnrichment.to V x))
    (fun x y z d ↦ (homFrom (V := V) (ι.obj d.unop)).map_comp
      (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) (ForgetEnrichment.to V z))
    (fun _ _ _ _ ↦ rfl)

@[reassoc]
private theorem largeNerveAction_component :
    letI := RA.fullEnrichment
    ∀ x y (d : Aᵒᵖ),
      (largeNerveAction RA ι).map x y ≫
        RA.families.component ((arityNerveFunctor ι).obj x) ((arityNerveFunctor ι).obj y) d =
          (homFrom (V := V) (ι.obj d.unop)).map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) := by
  letI := RA.fullEnrichment
  intro x y d
  exact liftFamily_component RA.families _ _ _
    (nerve_natural ι (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)) d

private def largeArityAction :
    letI := modelEnrichment E RB.fullEnrichment
    letI := RA.fullEnrichment
    HomAction (V := V) (restriction E) := by
  letI := RB.fullEnrichment
  letI := modelEnrichment E RB.fullEnrichment
  letI := RA.fullEnrichment
  refine actionOfFamilies RA.families (restriction E)
    (fun M P d ↦ RB.families.component M.obj P.obj (E.lawvereArity.obj d)) ?_ ?_ ?_ ?_
  · intro M P
    exact (restrictFamily E.lawvereArity
      (⟨_, RB.families.natural M.obj P.obj⟩ :
        Family (M ⟶[V] P) M.obj.toEnrichedFunctor P.obj.toEnrichedFunctor)).naturality
  · intro M d
    exact RB.families.identity_component M.obj (E.lawvereArity.obj d)
  · intro M P Q d
    exact RB.families.composition_component M.obj P.obj Q.obj (E.lawvereArity.obj d)
  · intro M P f d
    exact RB.families.strict_component M.obj P.obj f.hom (E.lawvereArity.obj d)

@[reassoc]
private theorem largeArityAction_component :
    letI := modelEnrichment E RB.fullEnrichment
    letI := RA.fullEnrichment
    ∀ (M P : Model E) (d : Aᵒᵖ),
      (largeArityAction S RA RB).map M P ≫ RA.families.component ((restriction E).obj M)
        ((restriction E).obj P) d = RB.families.component M.obj P.obj (E.lawvereArity.obj d) := by
  letI := modelEnrichment E RB.fullEnrichment
  letI := RA.fullEnrichment
  intro M P d
  apply liftFamily_component
  exact (restrictFamily E.lawvereArity
    (⟨_, RB.families.natural M.obj P.obj⟩ :
      Family (M ⟶[V] P) M.obj.toEnrichedFunctor P.obj.toEnrichedFunctor)).naturality

private theorem modelAritySquare :
    restriction E ⋙ precompose (opposite κ) = restrictModels S h ⋙ restriction S.theory := by
  have hl : restriction E ⋙ precompose (opposite κ) =
      modelInclusion E ⋙ precompose ((opposite κ).comp V E.lawvereArity) :=
    congrArg (modelInclusion E ⋙ ·) (precompose_comp (opposite κ) E.lawvereArity)
  have hr : restrictModels S h ⋙ restriction S.theory =
      modelInclusion E ⋙ precompose (S.theory.lawvereArity.comp V S.incl) :=
    congrArg (modelInclusion E ⋙ ·) (precompose_comp S.theory.lawvereArity S.incl)
  rw [hl, hr, S.square]

private theorem isNerve_arityNerveFunctor : IsNerve ι (arityNerveFunctor ι) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ HEq.rfl⟩

end NerveAndArity

section NerveFaithfulness

open EnrichedNaturalHomSpec
open private strictHom_heq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
open private fullyFaithful_of_flatPresentations from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

variable {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
    {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A₀ K} (hI : ArityHypotheses Φ I)
    (RA : PresheafRestriction (opposite (smallInclusion hI)))

local notation "ι" => fullInclusion (V := V) (K := K) (Presentable Φ)

private theorem nerveSquare_eq :
    arityNerveFunctor ι ⋙ precompose (opposite (smallInclusion hI)) = arityNerveFunctor I := by
  have ho (x : ForgetEnrichment V K) :
      ((arityNerveFunctor ι ⋙ precompose (opposite (smallInclusion hI))).obj x) =
        (arityNerveFunctor I).obj x := restrictedNerve_eq hI (ForgetEnrichment.to V x)
  apply Functor.hext ho
  intro x y f
  exact strictHom_heq (ho x) (ho y) (fun _ ↦ HEq.rfl)

private theorem proj_eqToHom {F G F' G' : EnrichedFunctor V A₀ᵒᵖ V}
    (p : F = F') (q : G = G') (d : A₀ᵒᵖ) :
    HEq (eqToHom (congrArg₂ homObj p q) ≫ proj F' G' d) (proj F G d) := by
  subst p
  subst q
  rw [eqToHom_refl, Category.id_comp]

private theorem largeNerveAction_fullyFaithful :
    letI := RA.fullEnrichment
    ∀ x y, IsIso ((largeNerveAction RA ι).map x y) := by
  letI := RA.fullEnrichment
  intro x y
  let S (x : ForgetEnrichment V K) := (arityNerveFunctor ι).obj x
  let Q (x : ForgetEnrichment V K) := opposite (smallInclusion hI) |>.comp V (S x).toEnrichedFunctor
  let N (x : ForgetEnrichment V K) := (arityNerveFunctor I).obj x
  let p (x : ForgetEnrichment V K) : Q x = (N x).toEnrichedFunctor :=
    restrictedNerve_eq hI (ForgetEnrichment.to V x)
  let c := RA.families.comparison (S x) (S y)
  let k : homObj (Q x) (Q y) ≅ homObj (N x).toEnrichedFunctor (N y).toEnrichedFunctor :=
    eqToIso (congrArg₂ homObj (p x) (p y))
  let m := (largeNerveAction RA ι).map x y
  let n := (WeightedArityNerve.nerve I).map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
  have hn : IsIso n :=
    fullyFaithful_of_flatPresentations I Φ hI (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
  have he : m ≫ c.hom ≫ k.hom = n := by
    apply NaturalHom.hom_ext
    intro d
    have heq := proj_eqToHom (p x) (p y) d
    have hπ : k.hom ≫ proj (N x).toEnrichedFunctor (N y).toEnrichedFunctor d =
        proj (Q x) (Q y) d := eq_of_heq heq
    rw [← proj_eq_π, Category.assoc, Category.assoc, hπ]
    have hf := RA.families.restrict_component (S x) (S y) d
    change RA.families.component (S x) (S y) ((opposite (smallInclusion hI)).obj d) =
      c.hom ≫ proj (Q x) (Q y) d at hf
    rw [← hf]
    have hl := largeNerveAction_component RA ι x y ((opposite (smallInclusion hI)).obj d)
    have hr := sectionsFunctor_map_π (opposite I) (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) d
    exact hl.trans hr.symm
  have : IsIso (m ≫ c.hom ≫ k.hom) := he.symm ▸ hn
  exact IsIso.of_isIso_comp_right m (c.hom ≫ k.hom)

end NerveFaithfulness

section InvertibleComparisons

variable {X Y K P Q : Type*} [Category X] [Category Y] [Category K] [Category P] [Category Q]
  {F : X ⥤ P} {G : Y ⥤ Q} {N : K ⥤ P} {N₀ : K ⥤ Q}
  {R : P ⥤ Q} {U : X ⥤ Y}

private def invertibleComparison (F : X ⥤ P) (N : K ⥤ P) : ObjectProperty (Comma F N) :=
  fun M ↦ IsIso M.hom

private theorem invertibleComparison_closed :
    (invertibleComparison F N).IsClosedUnderIsomorphisms := by
  constructor
  intro M M' e he
  change IsIso M.hom at he
  let f := (Comma.fst F N).mapIso e
  let g := (Comma.snd F N).mapIso e
  have hw : F.map f.hom ≫ M'.hom = M.hom ≫ N.map g.hom := e.hom.w
  haveI : IsIso (F.map f.hom ≫ M'.hom) := by rw [hw]; infer_instance
  exact IsIso.of_isIso_comp_left (F.map f.hom) M'.hom

variable (σ : F ⋙ R ≅ U ⋙ G) (τ : N ⋙ R ≅ N₀)

@[implicit_reducible]
private def restrictComma : Comma F N ⥤ Comma G N₀ :=
  Comma.map (F₂ := 𝟭 K) σ.inv τ.hom

@[implicit_reducible]
private def restrictInvertibleComparison : (invertibleComparison F N).FullSubcategory ⥤
    (invertibleComparison G N₀).FullSubcategory :=
  (invertibleComparison G N₀).lift ((invertibleComparison F N).ι ⋙ restrictComma σ τ)
    (fun M ↦ by
      haveI : IsIso M.obj.hom := M.property
      change IsIso (σ.inv.app M.obj.left ≫ R.map M.obj.hom ≫ τ.hom.app M.obj.right)
      infer_instance)

include σ τ in
private theorem restrictInvertibleComparison_isEquivalence [R.IsEquivalence] [U.IsEquivalence] :
    (restrictInvertibleComparison σ τ).IsEquivalence := by
  let L := restrictComma σ τ
  letI : L.IsEquivalence := by
    change (Comma.map (F₂ := 𝟭 K) σ.inv τ.hom).IsEquivalence
    infer_instance
  letI := invertibleComparison_closed (F := G) (N := N₀)
  have hp : (invertibleComparison G N₀).inverseImage L = invertibleComparison F N := by
    funext M
    change IsIso (σ.inv.app M.left ≫ R.map M.hom ≫ τ.hom.app M.right) = IsIso M.hom
    apply propext
    constructor
    · intro h
      haveI := IsIso.of_isIso_comp_left (σ.inv.app M.left) (R.map M.hom ≫ τ.hom.app M.right)
      haveI := IsIso.of_isIso_comp_right (R.map M.hom) (τ.hom.app M.right)
      exact isIso_of_reflects_iso M.hom R
    · intro h
      infer_instance
  exact (L.asEquivalence.congrFullSubcategory hp).isEquivalence_functor

end InvertibleComparisons

section ConcreteHoms

open CategoryTheory.Limits

local instance : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V

variable {X K P : Type*} [Category X] [Category K] [Category P]
  [EnrichedOrdinaryCategory V X] [EnrichedOrdinaryCategory V K] [EnrichedOrdinaryCategory V P]
  {F : X ⥤ P} {N : K ⥤ P}
  (f : HomAction (V := V) F) (n : HomAction (V := V) N)

private abbrev cmpEnrichment : EnrichedOrdinaryCategory V (invertibleComparison F N).FullSubcategory :=
  letI := EnrichedConcrete.ordinaryEnrichment f n
  inferInstanceAs (EnrichedOrdinaryCategory V (invertibleComparison F N).FullSubcategory)

local notation "Cpair" => ObjectProperty.FullSubcategory (invertibleComparison F N)
local notation "p₁" => concreteModelProjection f n
local notation "p₂" => concreteCarrierProjection f n

private def cmpModelAction :
    letI := cmpEnrichment f n
    HomAction (V := V) ((invertibleComparison F N).ι ⋙ Comma.fst F N) :=
  letI := cmpEnrichment f n
  { map := fun M P ↦ p₁ M.obj P.obj
    map_id := fun M ↦ EnrichedConcrete.id_model f n M.obj
    map_comp := fun M P Q ↦ EnrichedConcrete.comp_model f n M.obj P.obj Q.obj
    map_unit := fun g ↦ by
      change EnrichedConcrete.unitMap f n g.hom ≫ _ = _
      simp only [EnrichedConcrete.unitMap, EnrichedConcrete.lift_model]
      rfl }

private def cmpCarrierAction :
    letI := cmpEnrichment f n
    HomAction (V := V) ((invertibleComparison F N).ι ⋙ Comma.snd F N) :=
  letI := cmpEnrichment f n
  { map := fun M P ↦ p₂ M.obj P.obj
    map_id := fun M ↦ EnrichedConcrete.id_carrier f n M.obj
    map_comp := fun M P Q ↦ EnrichedConcrete.comp_carrier f n M.obj P.obj Q.obj
    map_unit := fun g ↦ by
      change EnrichedConcrete.unitMap f n g.hom ≫ _ = _
      simp only [EnrichedConcrete.unitMap, EnrichedConcrete.lift_carrier]
      rfl }

private theorem comparisonPre_isIso (hn : ∀ c d : K, IsIso (n.map c d))
    (M P : Cpair) :
    IsIso (n.map M.obj.right P.obj.right ≫ eHomWhiskerRight V M.obj.hom (N.obj P.obj.right)) := by
  have : IsIso (n.map M.obj.right P.obj.right) := hn _ _
  have : IsIso M.obj.hom := M.property
  have h : IsIso (eHomWhiskerRight V M.obj.hom (N.obj P.obj.right)) := by
    change IsIso (((eHomFunctor V _).map M.obj.hom.op).app (N.obj P.obj.right))
    infer_instance
  infer_instance

private theorem uniqueCompatibleCarrier (hn : ∀ c d : K, IsIso (n.map c d))
    (M P : Cpair) (Z : V) (m : Z ⟶ M.obj.left ⟶[V] P.obj.left) :
    ∃! k : Z ⟶ M.obj.right ⟶[V] P.obj.right,
      m ≫ f.map M.obj.left P.obj.left ≫ eHomWhiskerLeft V (F.obj M.obj.left) P.obj.hom =
      k ≫ n.map M.obj.right P.obj.right ≫ eHomWhiskerRight V M.obj.hom (N.obj P.obj.right) := by
  let post := f.map M.obj.left P.obj.left ≫ eHomWhiskerLeft V (F.obj M.obj.left) P.obj.hom
  let pre := n.map M.obj.right P.obj.right ≫ eHomWhiskerRight V M.obj.hom (N.obj P.obj.right)
  have : IsIso pre := comparisonPre_isIso n hn M P
  change ∃! k, m ≫ post = k ≫ pre
  refine ⟨(m ≫ post) ≫ inv pre, ?_, ?_⟩
  · change m ≫ post = ((m ≫ post) ≫ inv pre) ≫ pre
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · intro k hk
    change m ≫ post = k ≫ pre at hk
    apply (cancel_mono pre).mp
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hk.symm

private theorem cmpModelProjection_isIso (hn : ∀ c d : K, IsIso (n.map c d)) (M P : Cpair) :
    IsIso (p₁ M.obj P.obj) := by
  obtain ⟨k, hk, hku⟩ := uniqueCompatibleCarrier f n hn M P
    (M.obj.left ⟶[V] P.obj.left) (𝟙 _)
  let u := EnrichedConcrete.lift f n (X := M.obj) (Y := P.obj) (𝟙 _) k hk
  have hu : u ≫ p₁ M.obj P.obj = 𝟙 _ := EnrichedConcrete.lift_model f n _ _ _
  refine ⟨⟨u, ?_, hu⟩⟩
  apply EnrichedConcrete.hom_ext f n
  · rw [Category.assoc, hu, Category.comp_id, Category.id_comp]
  · let g := n.map M.obj.right P.obj.right ≫ eHomWhiskerRight V M.obj.hom (N.obj P.obj.right)
    have : IsIso g := comparisonPre_isIso n hn M P
    apply (cancel_mono g).mp
    have hc := EnrichedConcrete.condition f n M.obj P.obj
    have hv : u ≫ p₂ M.obj P.obj = k := EnrichedConcrete.lift_carrier f n _ _ _
    simp only [Category.assoc, Category.id_comp]
    rw [reassoc_of% hv]
    have hk' : k ≫ g = f.map M.obj.left P.obj.left ≫ eHomWhiskerLeft V (F.obj M.obj.left) P.obj.hom := by
      simpa only [Category.id_comp, Category.assoc] using hk.symm
    rw [hk']
    simpa only [g, Category.assoc] using hc

variable {Y Q : Type*} [Category Y] [Category Q]
  [EnrichedOrdinaryCategory V Y] [EnrichedOrdinaryCategory V Q]
  {G : Y ⥤ Q} {N₀ : K ⥤ Q} {R : P ⥤ Q} {U : X ⥤ Y}
  (g : HomAction (V := V) G) (n₀ : HomAction (V := V) N₀) (u : HomAction (V := V) U)
  (σ : F ⋙ R ≅ U ⋙ G) (τ : N ⋙ R ≅ N₀)

local notation "LC" => restrictInvertibleComparison σ τ

set_option maxHeartbeats 1000000 in
private def concreteAction
    (hc : ∀ M P : Cpair,
      p₁ M.obj P.obj ≫ u.map M.obj.left P.obj.left ≫
        g.map (U.obj M.obj.left) (U.obj P.obj.left) ≫
          eHomWhiskerLeft V (G.obj (U.obj M.obj.left)) ((LC).obj P).obj.hom =
      p₂ M.obj P.obj ≫ n₀.map M.obj.right P.obj.right ≫
        eHomWhiskerRight V ((LC).obj M).obj.hom (N₀.obj P.obj.right)) :
    letI := cmpEnrichment f n
    letI := cmpEnrichment g n₀
    HomAction (V := V) LC :=
  letI := cmpEnrichment f n
  letI := cmpEnrichment g n₀
  let L := LC
  let m (M P : Cpair) := EnrichedConcrete.lift g n₀
    (p₁ M.obj P.obj ≫ u.map M.obj.left P.obj.left) (p₂ M.obj P.obj)
    (by simpa only [L, Category.assoc] using! hc M P)
  have hm (M P : Cpair) : m M P ≫ concreteModelProjection g n₀ (L.obj M).obj (L.obj P).obj =
      p₁ M.obj P.obj ≫ u.map M.obj.left P.obj.left := EnrichedConcrete.lift_model g n₀ _ _ _
  have hcarr (M P : Cpair) : m M P ≫ concreteCarrierProjection g n₀ (L.obj M).obj (L.obj P).obj =
      p₂ M.obj P.obj := EnrichedConcrete.lift_carrier g n₀ _ _ _
  { map := m
    map_id := fun M ↦ by
      apply EnrichedConcrete.hom_ext g n₀
      · change (EnrichedConcrete.id f n M.obj ≫ m M M) ≫ _ =
          EnrichedConcrete.id g n₀ (L.obj M).obj ≫ _
        rw [Category.assoc, hm, ← Category.assoc,
          EnrichedConcrete.id_model f n M.obj, u.map_id, EnrichedConcrete.id_model g n₀ (L.obj M).obj]
        rfl
      · change (EnrichedConcrete.id f n M.obj ≫ m M M) ≫ _ =
          EnrichedConcrete.id g n₀ (L.obj M).obj ≫ _
        rw [Category.assoc, hcarr, EnrichedConcrete.id_carrier, EnrichedConcrete.id_carrier]
        rfl
    map_comp := fun M P Q ↦ by
      apply EnrichedConcrete.hom_ext g n₀
      · change (EnrichedConcrete.comp f n M.obj P.obj Q.obj ≫ m M Q) ≫ _ =
          ((m M P ⊗ₘ m P Q) ≫ EnrichedConcrete.comp g n₀ (L.obj M).obj (L.obj P).obj (L.obj Q).obj) ≫ _
        rw [Category.assoc, hm, ← Category.assoc, EnrichedConcrete.comp_model f n M.obj P.obj Q.obj,
          Category.assoc, u.map_comp, Category.assoc,
          EnrichedConcrete.comp_model g n₀ (L.obj M).obj (L.obj P).obj (L.obj Q).obj,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hm, hm]
        rfl
      · change (EnrichedConcrete.comp f n M.obj P.obj Q.obj ≫ m M Q) ≫ _ =
          ((m M P ⊗ₘ m P Q) ≫ EnrichedConcrete.comp g n₀ (L.obj M).obj (L.obj P).obj (L.obj Q).obj) ≫ _
        rw [Category.assoc, hcarr, EnrichedConcrete.comp_carrier, Category.assoc,
          EnrichedConcrete.comp_carrier, tensorHom_comp_tensorHom_assoc, hcarr, hcarr]
        rfl
    map_unit := fun {M P} k ↦ by
      apply EnrichedConcrete.hom_ext g n₀
      · change (EnrichedConcrete.unitMap f n k.hom ≫ m M P) ≫ _ =
          EnrichedConcrete.unitMap g n₀ (L.map k).hom ≫ _
        rw [Category.assoc, hm, ← Category.assoc, EnrichedConcrete.unitMap,
          EnrichedConcrete.lift_model, u.map_unit, EnrichedConcrete.unitMap, EnrichedConcrete.lift_model]
        rfl
      · change (EnrichedConcrete.unitMap f n k.hom ≫ m M P) ≫ _ =
          EnrichedConcrete.unitMap g n₀ (L.map k).hom ≫ _
        rw [Category.assoc, hcarr, EnrichedConcrete.unitMap, EnrichedConcrete.lift_carrier,
          EnrichedConcrete.unitMap, EnrichedConcrete.lift_carrier]
        rfl }

end ConcreteHoms

section EnrichedSquares

open EnrichedNaturalHomSpec

variable {X Y : Type*} [Category X] [Category Y]
  [EnrichedOrdinaryCategory V X] [EnrichedOrdinaryCategory V Y]

@[reassoc]
private theorem map_whiskerLeft {F : X ⥤ Y} (f : HomAction (V := V) F)
    (x : X) {y z : X} (h : y ⟶ z) :
    eHomWhiskerLeft V x h ≫ f.map x z = f.map x y ≫ eHomWhiskerLeft V (F.obj x) (F.map h) := by
  simp only [eHomWhiskerLeft, Category.assoc, f.map_comp]
  rw [whiskerLeft_comp_tensorHom_assoc, f.map_unit, rightUnitor_inv_naturality_assoc,
    tensorHom_def_assoc]

@[reassoc]
private theorem map_whiskerRight {F : X ⥤ Y} (f : HomAction (V := V) F)
    {x y : X} (h : x ⟶ y) (z : X) :
    eHomWhiskerRight V h z ≫ f.map x z = f.map y z ≫ eHomWhiskerRight V (F.map h) (F.obj z) := by
  simp only [eHomWhiskerRight, Category.assoc, f.map_comp]
  rw [whiskerRight_comp_tensorHom_assoc, f.map_unit, leftUnitor_inv_naturality_assoc,
    tensorHom_def'_assoc]

private theorem whiskers_of_heq {Z : V} {x y x' y' : Y} (ex : x = x') (ey : y = y')
    {m : Z ⟶ x ⟶[V] y} {m' : Z ⟶ x' ⟶[V] y'} (h : HEq m m') :
    m' = m ≫ eHomWhiskerRight V (eqToHom ex.symm) y ≫ eHomWhiskerLeft V x' (eqToHom ey) := by
  subst ex
  subst ey
  change m' = m ≫ eHomWhiskerRight V (𝟙 x) y ≫ eHomWhiskerLeft V x (𝟙 y)
  rw [eHomWhiskerRight_id, eHomWhiskerLeft_id, Category.id_comp, Category.comp_id]
  exact (eq_of_heq h).symm

private theorem hom_heq_of_small_components {D : Type i} [EnrichedCategory V D]
    [E : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V D V)]
    (π : ∀ F G : StrictEnrichedFunctor V D V,
      (F ⟶[V] G) = homObj F.toEnrichedFunctor G.toEnrichedFunctor)
    {Z : V} {F G F' G' : StrictEnrichedFunctor V D V} (hx : F = F') (hy : G = G')
    {m : Z ⟶ F ⟶[V] G} {n : Z ⟶ F' ⟶[V] G'}
    (he : ∀ d : D, HEq (m ≫ eqToHom (π F G) ≫ proj F.toEnrichedFunctor G.toEnrichedFunctor d)
      (n ≫ eqToHom (π F' G') ≫ proj F'.toEnrichedFunctor G'.toEnrichedFunctor d)) : HEq m n := by
  subst hx
  subst hy
  apply heq_of_eq
  apply (cancel_mono (eqToHom (π F G))).mp
  apply NaturalHom.hom_ext
  intro d
  simpa only [← proj_eq_π, Category.assoc] using eq_of_heq (he d)

end EnrichedSquares

section ComparisonSquares

open CategoryTheory.Limits
local instance : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V

variable {X Y K P Q : Type*} [Category X] [Category Y] [Category K] [Category P] [Category Q]
    [EnrichedOrdinaryCategory V X] [EnrichedOrdinaryCategory V Y] [EnrichedOrdinaryCategory V K]
    [EnrichedOrdinaryCategory V P] [EnrichedOrdinaryCategory V Q]
    {F : X ⥤ P} {G : Y ⥤ Q} {N : K ⥤ P} {N₀ : K ⥤ Q} {R : P ⥤ Q} {U : X ⥤ Y}
    (f : HomAction (V := V) F) (g : HomAction (V := V) G)
    (n : HomAction (V := V) N) (n₀ : HomAction (V := V) N₀)
    (r : HomAction (V := V) R) (u : HomAction (V := V) U)
    (σ : F ⋙ R ≅ U ⋙ G) (τ : N ⋙ R ≅ N₀)

private theorem comparisonSquares_preservePairs
    (hσ : ∀ x y : X, u.map x y ≫ g.map (U.obj x) (U.obj y) =
      f.map x y ≫ r.map (F.obj x) (F.obj y) ≫
        eHomWhiskerRight V (σ.inv.app x) (R.obj (F.obj y)) ≫
        eHomWhiskerLeft V (G.obj (U.obj x)) (σ.hom.app y))
    (hτ : ∀ c d : K, n₀.map c d =
      n.map c d ≫ r.map (N.obj c) (N.obj d) ≫
        eHomWhiskerRight V (τ.inv.app c) (R.obj (N.obj d)) ≫
        eHomWhiskerLeft V (N₀.obj c) (τ.hom.app d))
    (M P : (invertibleComparison F N).FullSubcategory) :
    let L := restrictInvertibleComparison σ τ
    concreteModelProjection f n M.obj P.obj ≫ u.map M.obj.left P.obj.left ≫
      g.map (U.obj M.obj.left) (U.obj P.obj.left) ≫
        eHomWhiskerLeft V (G.obj (U.obj M.obj.left)) (L.obj P).obj.hom =
    concreteCarrierProjection f n M.obj P.obj ≫ n₀.map M.obj.right P.obj.right ≫
        eHomWhiskerRight V (L.obj M).obj.hom (N₀.obj P.obj.right) := by
  let x := M.obj.left
  let y := P.obj.left
  let c := M.obj.right
  let d := P.obj.right
  let a := M.obj.hom
  let b := P.obj.hom
  let p := concreteModelProjection f n M.obj P.obj
  let q := concreteCarrierProjection f n M.obj P.obj
  let s := σ.inv.app x
  let t := τ.hom.app d
  have h := congrArg (fun m ↦ m ≫ r.map (F.obj x) (N.obj d)) (EnrichedConcrete.condition f n M.obj P.obj)
  change (p ≫ f.map x y ≫ eHomWhiskerLeft V (F.obj x) b) ≫ r.map (F.obj x) (N.obj d) =
    (q ≫ n.map c d ≫ eHomWhiskerRight V a (N.obj d)) ≫ r.map (F.obj x) (N.obj d) at h
  simp only [Category.assoc] at h
  rw [map_whiskerLeft r (F.obj x) b, map_whiskerRight r a (N.obj d)] at h
  change p ≫ u.map x y ≫ g.map _ _ ≫
      eHomWhiskerLeft V _ (σ.inv.app y ≫ R.map b ≫ t) =
    q ≫ n₀.map c d ≫ eHomWhiskerRight V (s ≫ R.map a ≫ τ.hom.app c) _
  rw [reassoc_of% (hσ x y), hτ c d]
  simp only [Category.assoc, eHomWhiskerLeft_comp, eHomWhiskerRight_comp]
  rw [← eHomWhiskerLeft_comp_assoc, Iso.hom_inv_id_app σ y]
  erw [eHomWhiskerLeft_id V (G.obj (U.obj x)) (R.obj (F.obj y)), Category.id_comp]
  erw [← eHom_whisker_exchange_assoc (V := V) (σ.inv.app x) (R.map b)]
  erw [eHom_whisker_exchange_assoc (V := V) (τ.hom.app c) t]
  erw [← eHomWhiskerRight_comp_assoc (V := V) (τ.hom.app c) (τ.inv.app c) (R.obj (N.obj d)),
    Iso.hom_inv_id_app τ c]
  erw [eHomWhiskerRight_id V (R.obj (N.obj c)) (R.obj (N.obj d)), Category.id_comp]
  erw [eHom_whisker_exchange_assoc (V := V) (R.map a) t,
    eHom_whisker_exchange (V := V) s t]
  simpa only [Category.assoc, Functor.comp_obj] using!
    congrArg (fun m ↦ m ≫ eHomWhiskerRight V s (R.obj (N.obj d)) ≫ eHomWhiskerLeft V _ t) h

end ComparisonSquares

section SmallActions

open EnrichedNaturalHomSpec
open private precompositionMap_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions
open private fullyFaithful_of_flatPresentations from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

variable {A₀ : Type i} [EnrichedCategory V A₀] {Φ : Class.{w,v,i} V}
  (E₀ : Lawvere (A := A₀) Φ)
  (eA : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V A₀ᵒᵖ V))
  (eL : EnrichedOrdinaryCategory V (StrictEnrichedFunctor V E₀.L V))
  (ha : eA = NaturalHom.enrichedOrdinaryCategory) (hl : eL = NaturalHom.enrichedOrdinaryCategory)

private def smallArityAction :
    @HomAction V _ _ (Model E₀) (StrictEnrichedFunctor V A₀ᵒᵖ V) _ _
      (modelEnrichment E₀ eL) eA (restriction E₀) := by
  subst eA
  subst eL
  exact modelRestrictionAction E₀

private theorem smallArityAction_proj
    (a : ∀ F G : StrictEnrichedFunctor V A₀ᵒᵖ V,
      eA.toEnrichedCategory.Hom F G = homObj F.toEnrichedFunctor G.toEnrichedFunctor)
    (l : ∀ F G : StrictEnrichedFunctor V E₀.L V,
      eL.toEnrichedCategory.Hom F G = homObj F.toEnrichedFunctor G.toEnrichedFunctor)
    (M P : Model E₀) (d : A₀ᵒᵖ) :
    letI := modelEnrichment E₀ eL
    letI := eA
    (smallArityAction E₀ eA eL ha hl).map M P ≫ eqToHom (a ((restriction E₀).obj M) ((restriction E₀).obj P)) ≫
      proj ((restriction E₀).obj M).toEnrichedFunctor ((restriction E₀).obj P).toEnrichedFunctor d =
      eqToHom (l M.obj P.obj) ≫ proj M.obj.toEnrichedFunctor P.obj.toEnrichedFunctor (E₀.lawvereArity.obj d) := by
  subst eA
  subst eL
  change (modelRestrictionAction E₀).map M P ≫ 𝟙 _ ≫ _ = 𝟙 _ ≫ _
  rw [Category.id_comp, Category.id_comp]
  exact precompositionMap_π E₀.lawvereArity M.obj P.obj d

variable {K : Type u} [EnrichedCategory V K] (I : EnrichedFunctor V A₀ K)

private def smallNerveAction :
    @HomAction V _ _ (ForgetEnrichment V K) (StrictEnrichedFunctor V A₀ᵒᵖ V) _ _
      inferInstance eA (arityNerveFunctor I) := by
  subst eA
  exact arityNerveAction I

private theorem smallNerveAction_proj
    (a : ∀ F G : StrictEnrichedFunctor V A₀ᵒᵖ V,
      eA.toEnrichedCategory.Hom F G = homObj F.toEnrichedFunctor G.toEnrichedFunctor)
    (x y : ForgetEnrichment V K) (d : A₀ᵒᵖ) :
    letI := eA
    (smallNerveAction eA ha I).map x y ≫
        eqToHom (a ((arityNerveFunctor I).obj x) ((arityNerveFunctor I).obj y)) ≫
        proj ((arityNerveFunctor I).obj x).toEnrichedFunctor ((arityNerveFunctor I).obj y).toEnrichedFunctor d =
      (homFrom (V := V) (I.obj d.unop)).map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) := by
  subst eA
  change (arityNerveAction I).map x y ≫ 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  exact sectionsFunctor_map_π (opposite I) (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) d

private theorem smallNerveAction_fullyFaithful (hI : ArityHypotheses Φ I) :
    letI := eA
    ∀ x y, IsIso ((smallNerveAction eA ha I).map x y) := by
  subst eA
  intro x y
  exact fullyFaithful_of_flatPresentations I Φ hI (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)

end SmallActions

section ModelSquares

open EnrichedNaturalHomSpec

variable {K : Type u} [EnrichedCategory V K] {A₀ : Type i} [EnrichedCategory V A₀]
    {Φ : Class.{w,v,i} V} {I : EnrichedFunctor V A₀ K} (hI : ArityHypotheses Φ I)
    {E : Lawvere (A := AllArities (K := K) Φ) Φ}
    (S : SmallTheory (smallInclusion hI) E) (h : modelTest S)
    (RA : PresheafRestriction (opposite (smallInclusion hI))) (RB : PresheafRestriction S.incl)
    (ha : RA.smallEnrichment = NaturalHom.enrichedOrdinaryCategory)
    (hb : RB.smallEnrichment = NaturalHom.enrichedOrdinaryCategory)

local notation "ι" => fullInclusion (V := V) (K := K) (Presentable Φ)
local notation "ra" => RestrictionEquivalence.action (PresheafRestriction.enriched RA)
local notation "ma" => RestrictionEquivalence.action (modelRestrictionComparison S h RB)
local notation "fa" => largeArityAction S RA RB
local notation "ga" => smallArityAction S.theory RA.smallEnrichment RB.smallEnrichment ha hb
local notation "na" => largeNerveAction RA ι
local notation "n₀a" => smallNerveAction RA.smallEnrichment ha I
local notation "R" => precompose (U := V) (opposite (smallInclusion hI))
local notation "U" => restrictModels S h
local notation "σ" => eqToIso (modelAritySquare S h)
local notation "τ" => eqToIso (nerveSquare_eq hI)

private theorem modelSquare_hom :
    letI := RA.fullEnrichment
    letI := RA.smallEnrichment
    letI := RB.fullEnrichment
    letI := RB.smallEnrichment
    letI := modelEnrichment E RB.fullEnrichment
    letI := modelEnrichment S.theory RB.smallEnrichment
    ∀ M P : Model E,
      (ma).map M P ≫ (ga).map ((U).obj M) ((U).obj P) =
        (fa).map M P ≫ (ra).map ((restriction E).obj M) ((restriction E).obj P) ≫
          eHomWhiskerRight V ((σ).inv.app M) ((R).obj ((restriction E).obj P)) ≫
          eHomWhiskerLeft V ((restriction S.theory).obj ((U).obj M)) ((σ).hom.app P) := by
  letI := RA.fullEnrichment
  letI := RA.smallEnrichment
  letI := RB.fullEnrichment
  letI := RB.smallEnrichment
  letI := modelEnrichment E RB.fullEnrichment
  letI := modelEnrichment S.theory RB.smallEnrichment
  intro M P
  let q (X : Model E) := congrArg (fun F : Model E ⥤ _ ↦ F.obj X) (modelAritySquare S h)
  let F := restriction E
  let F₀ := restriction S.theory
  have invM : (σ).inv.app M = eqToHom (q M).symm := eqToHom_app (modelAritySquare S h).symm M
  have homP : (σ).hom.app P = eqToHom (q P) := eqToHom_app (modelAritySquare S h) P
  rw [invM, homP, ← Category.assoc ((fa).map M P)]
  apply whiskers_of_heq (V := V) (q M) (q P)
  apply hom_heq_of_small_components RA.smallHom (q M) (q P)
  intro d
  have hleft : (fa).map M P ≫ (ra).map (F.obj M) (F.obj P) ≫
      eqToHom (RA.smallHom ((R).obj (F.obj M)) ((R).obj (F.obj P))) ≫
        proj ((R).obj (F.obj M)).toEnrichedFunctor ((R).obj (F.obj P)).toEnrichedFunctor d =
      RB.families.component M.obj P.obj (E.lawvereArity.obj ((opposite (smallInclusion hI)).obj d)) := by
    have hh := RA.enriched_component (F.obj M) (F.obj P) d
    exact (congrArg ((fa).map M P ≫ ·) hh).trans
      (largeArityAction_component S RA RB M P ((opposite (smallInclusion hI)).obj d))
  have hright : (ma).map M P ≫ (ga).map ((U).obj M) ((U).obj P) ≫
      eqToHom (RA.smallHom (F₀.obj ((U).obj M)) (F₀.obj ((U).obj P))) ≫
        proj (F₀.obj ((U).obj M)).toEnrichedFunctor (F₀.obj ((U).obj P)).toEnrichedFunctor d =
      RB.families.component M.obj P.obj (S.incl.obj (S.theory.lawvereArity.obj d)) := by
    have hg := smallArityAction_proj S.theory RA.smallEnrichment RB.smallEnrichment ha hb
      RA.smallHom RB.smallHom ((U).obj M) ((U).obj P) d
    exact (congrArg ((ma).map M P ≫ ·) hg).trans
      (RB.enriched_component M.obj P.obj (S.theory.lawvereArity.obj d))
  have od : E.lawvereArity.obj ((opposite (smallInclusion hI)).obj d) =
      S.incl.obj (S.theory.lawvereArity.obj d) :=
    congrArg (fun H : EnrichedFunctor V A₀ᵒᵖ E.L ↦ H.obj d) S.square
  have hcomp := (heq_of_eq hleft).trans
    ((show ∀ {x y : E.L}, x = y →
      HEq (RB.families.component M.obj P.obj x) (RB.families.component M.obj P.obj y)
      from fun e ↦ by cases e; rfl) od)
  simpa only [Category.assoc, Functor.comp_obj] using! hcomp.trans (heq_of_eq hright).symm

private theorem nerveSquare_hom :
    letI := RA.fullEnrichment
    letI := RA.smallEnrichment
    ∀ x y : ForgetEnrichment V K,
      (n₀a).map x y = (na).map x y ≫ (ra).map ((arityNerveFunctor ι).obj x) ((arityNerveFunctor ι).obj y) ≫
        eHomWhiskerRight V ((τ).inv.app x) ((R).obj ((arityNerveFunctor ι).obj y)) ≫
        eHomWhiskerLeft V ((arityNerveFunctor I).obj x) ((τ).hom.app y) := by
  letI := RA.fullEnrichment
  letI := RA.smallEnrichment
  intro x y
  let p (x : ForgetEnrichment V K) := congrArg
    (fun F : ForgetEnrichment V K ⥤ _ ↦ F.obj x) (nerveSquare_eq hI)
  let N := arityNerveFunctor ι
  let N₀ := arityNerveFunctor I
  have invX : (τ).inv.app x = eqToHom (p x).symm := eqToHom_app (nerveSquare_eq hI).symm x
  have homY : (τ).hom.app y = eqToHom (p y) := eqToHom_app (nerveSquare_eq hI) y
  rw [invX, homY, ← Category.assoc ((na).map x y)]
  apply whiskers_of_heq (V := V) (p x) (p y)
  apply hom_heq_of_small_components RA.smallHom (p x) (p y)
  intro d
  have hleft : (na).map x y ≫ (ra).map (N.obj x) (N.obj y) ≫
      eqToHom (RA.smallHom ((R).obj (N.obj x)) ((R).obj (N.obj y))) ≫
        proj ((R).obj (N.obj x)).toEnrichedFunctor ((R).obj (N.obj y)).toEnrichedFunctor d =
      (homFrom (V := V) (I.obj d.unop)).map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y) := by
    have hh := RA.enriched_component (N.obj x) (N.obj y) d
    exact (congrArg ((na).map x y ≫ ·) hh).trans
      (largeNerveAction_component RA ι x y ((opposite (smallInclusion hI)).obj d))
  have hright := smallNerveAction_proj RA.smallEnrichment ha I RA.smallHom x y d
  simpa only [Category.assoc, Functor.comp_obj] using! (heq_of_eq hleft).trans (heq_of_eq hright).symm

open CategoryTheory.Limits
local instance : HasLimitsOfSize.{0,0} V := hasLimitsOfSizeShrink V

include ha hb in
set_option maxHeartbeats 1000000 in
private theorem modelRestrictionData :
    Nonempty (ModelRestriction ι I S h RA RB) := by
  letI := RA.fullEnrichment
  letI := RA.smallEnrichment
  letI := RB.fullEnrichment
  letI := RB.smallEnrichment
  letI := modelEnrichment E RB.fullEnrichment
  letI := modelEnrichment S.theory RB.smallEnrichment
  let f := fa
  let g := ga
  let N := na
  let N₀ := n₀a
  let r := ra
  let u := ma
  let s := σ
  let t := τ
  have hn := largeNerveAction_fullyFaithful hI RA
  have hn₀ := smallNerveAction_fullyFaithful RA.smallEnrichment ha I hI
  let l := restrictInvertibleComparison s t
  letI : (R).IsEquivalence := RA.enriched.ordinary
  letI : (U).IsEquivalence := modelRestriction_isEquivalence S h RB
  have hl : l.IsEquivalence := restrictInvertibleComparison_isEquivalence s t
  let L := concreteAction f N g N₀ u s t (fun X Y ↦
    comparisonSquares_preservePairs f g N N₀ r u s t
      (modelSquare_hom hI S h RA RB ha hb) (nerveSquare_hom hI RA ha) X Y)
  letI := cmpEnrichment f N
  letI : EnrichedOrdinaryCategory V (Concrete E (arityNerveFunctor ι)) := cmpEnrichment f N
  letI := cmpEnrichment g N₀
  letI : EnrichedOrdinaryCategory V (Concrete S.theory (arityNerveFunctor I)) := cmpEnrichment g N₀
  have hL (X Y : Concrete E (arityNerveFunctor ι)) : IsIso (L.map X Y) := by
    let p := concreteModelProjection g N₀ (l.obj X).obj (l.obj Y).obj
    have : IsIso p := cmpModelProjection_isIso g N₀ hn₀ (l.obj X) (l.obj Y)
    have : IsIso (concreteModelProjection f N X.obj Y.obj) := cmpModelProjection_isIso f N hn X Y
    have : IsIso (u.map X.obj.left Y.obj.left) := (modelRestrictionComparison S h RB).fullyFaithful _ _
    have eq : L.map X Y ≫ p =
        concreteModelProjection f N X.obj Y.obj ≫ u.map X.obj.left Y.obj.left := by
      dsimp only [L, concreteAction, p]
      exact EnrichedConcrete.lift_model g N₀ _ _ _
    have : IsIso (L.map X Y ≫ p) := by
      rw [eq]
      infer_instance
    exact IsIso.of_isIso_comp_right (L.map X Y) p
  refine ⟨{
    fullModel := modelEnrichment E RB.fullEnrichment
    smallModel := modelEnrichment S.theory RB.smallEnrichment
    fullForget := modelInclusionAction E RB.fullEnrichment
    smallForget := modelInclusionAction S.theory RB.smallEnrichment
    fullForget_fullyFaithful := fun M P ↦ (IsIso.id (M.obj ⟶[V] P.obj))
    smallForget_fullyFaithful := fun M P ↦ (IsIso.id (M.obj ⟶[V] P.obj))
    models := modelRestrictionComparison S h RB
    models_action := ?_
    nerveFunctor := arityNerveFunctor ι
    smallNerveFunctor := arityNerveFunctor I
    isNerve := isNerve_arityNerveFunctor ι
    isSmallNerve := isNerve_arityNerveFunctor I
    nerveSquare := t
    aritySquare := s
    nerveAction := N
    nerveFullyFaithful := hn
    nerve_component := fun x y d ↦ heq_of_eq (largeNerveAction_component RA ι x y d)
    arityAction := f
    arity_component := ?_
    oneCarrier := fun X Y Z p ↦ uniqueCompatibleCarrier f N hn X Y Z p
    fullConcrete := cmpEnrichment f N
    smallConcrete := cmpEnrichment g N₀
    concrete := l
    concreteEnriched := ⟨hl, L, hL⟩
    overCarrier := rfl
    overModel := rfl
    comparison_action := fun _ ↦ HEq.rfl
    modelAction := cmpModelAction f N
    smallModelAction := cmpModelAction g N₀
    modelAction_fullyFaithful := cmpModelProjection_isIso f N hn
    smallModelAction_fullyFaithful := cmpModelProjection_isIso g N₀ hn₀
    carrierAction := cmpCarrierAction f N
    smallCarrierAction := cmpCarrierAction g N₀
    concrete_compatible := fun X Y ↦ EnrichedConcrete.condition f N X.obj Y.obj
    overCarrier_hom := fun X Y ↦ by
      apply heq_of_eq
      dsimp only [L, concreteAction, cmpCarrierAction]
      exact EnrichedConcrete.lift_carrier g N₀ _ _ _
  }⟩
  · intro M P
    apply heq_of_eq
    change u.map M P ≫ 𝟙 _ = 𝟙 _ ≫ u.map M P
    rw [Category.comp_id, Category.id_comp]
  · intro M P d
    rw [largeArityAction_component]
    exact (Category.id_comp _).symm

end ModelSquares

set_option maxHeartbeats 500000 in
/-- The restriction comparison, conditional on the three assigned upstream
statements in their original quantification. -/
theorem fullModelRestriction_conditional.{w₀,v₀,i₀,u₀}
    (arityExistence : WeightedArityExistenceSpec.ArityExistence.{w₀,v₀,i₀,u₀})
    (absolutePresentations : AbsolutePresentations.{w₀,v₀,i₀,u₀,v₀})
    (presentableColimits : PresentableColimits.{w₀,v₀,i₀,u₀}) :
    FullModelRestriction.{w₀,v₀,i₀,u₀} := by
  intro V _ _ _ K _ A₀ _ Φ I hLoc hSat hAx hB hI
  have hK : SmallWeightedCocomplete (V := V) K := by
    intro D _ W
    exact (arityExistence (K := K) Φ hLoc hSat hAx hB).1 W
  have hA : Cocontinuous Φ (fullInclusion (K := K) (Presentable Φ)) :=
    (presentableColimits (K := K) Φ hLoc hSat hAx hB).2
  let RA := arityPresheafRestriction hI absolutePresentations hLoc hSat hAx hB
  refine ⟨RA, ?_, ?_, ?_⟩
  · intro E
    exact ⟨smallTheory (smallInclusion hI) E (smallInclusion_opposite_continuous hI)⟩
  · intro E S
    let RB := theoryPresheafRestriction hI absolutePresentations hLoc hSat hAx hB S
    let M := modelTest_of_arity_restriction hI hLoc hSat hAx hK hA RA.recovery S
    exact ⟨M, RB, modelRestrictionData hI S M RA RB rfl rfl⟩
  · intro E E' S S' h h' f
    exact modelRestriction_natural S h S' h' f

end TopicsUA.FullWeightedModelRestriction

universe v8_closure_deb23f33ac283b99_u0 v8_closure_deb23f33ac283b99_u1 v8_closure_deb23f33ac283b99_u2 v8_closure_deb23f33ac283b99_u3
theorem _root_.«TopicsUA».«FullWeightedModelRestriction».«fullModelRestriction» : _root_.«TopicsUA».«FullWeightedModelRestrictionSpec».«FullModelRestriction».{v8_closure_deb23f33ac283b99_u0, v8_closure_deb23f33ac283b99_u1, v8_closure_deb23f33ac283b99_u2, v8_closure_deb23f33ac283b99_u3} :=
  @_root_.«TopicsUA».«FullWeightedModelRestriction».«fullModelRestriction_conditional».{v8_closure_deb23f33ac283b99_u0, v8_closure_deb23f33ac283b99_u1, v8_closure_deb23f33ac283b99_u2, v8_closure_deb23f33ac283b99_u3} (@_root_.«TopicsUA».«WeightedArityExistence».«arityExistence».{v8_closure_deb23f33ac283b99_u0, v8_closure_deb23f33ac283b99_u1, v8_closure_deb23f33ac283b99_u2, v8_closure_deb23f33ac283b99_u3}) (@_root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«absolutePresentations».{v8_closure_deb23f33ac283b99_u0, v8_closure_deb23f33ac283b99_u1, v8_closure_deb23f33ac283b99_u2, v8_closure_deb23f33ac283b99_u3, v8_closure_deb23f33ac283b99_u1}) (@_root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«presentableColimits».{v8_closure_deb23f33ac283b99_u0, v8_closure_deb23f33ac283b99_u1, v8_closure_deb23f33ac283b99_u2, v8_closure_deb23f33ac283b99_u3})

import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.ContinuousFunctorReflection
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedChangeOfIndex

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.FreeWeightedCompletion
/-! Enriched reflection through a small free weighted-limit completion. -/

noncomputable section

namespace TopicsUA.ContinuousFunctorReflection

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry)
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightedLimits
open EnrichedChangeOfIndexSpec FreeWeightedCompletionSpec ContinuousFunctorReflectionSpec

universe w v i u

set_option backward.isDefEq.respectTransparency false

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]

open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private family_ext whiskerIso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private functor_eq_of_uncurry colimitAction colimitAction_ι from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
open private fromOppositePresheaf representedAdjunction leftFunctor from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedChangeOfIndex

section Limits

variable {K : Type u} [EnrichedCategory V K]
  {J : Type i} [EnrichedCategory V J]

/-- A base arrow can also be read as a unit-shaped arrow in the reversed self-enrichment. -/
private def reverseHom {x y : V} (f : x ⟶ y) :
    ForgetEnrichment.of V (Opposite.op y) ⟶ ForgetEnrichment.of V (Opposite.op x) :=
  ForgetEnrichment.homOf V (MonoidalClosed.curry' f)

@[reassoc]
private theorem reverseHom_comp {x y z : V} (f : x ⟶ y) (g : y ⟶ z) :
    reverseHom g ≫ reverseHom f = reverseHom (f ≫ g) := by
  unfold reverseHom
  rw [← ForgetEnrichment.homOf_comp]
  congr 1
  rw [eComp_op_eq]
  change (λ_ (𝟙_ V)).inv ≫ (MonoidalClosed.curry' g ⊗ₘ MonoidalClosed.curry' f) ≫
    (β_ ((ihom y).obj z) ((ihom x).obj y)).hom ≫ eComp V x y z = _
  rw [braiding_naturality_assoc]
  simp only [braiding_tensorUnit_left, Category.assoc]
  rw [show (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv from (unitors_inv_equal (C := V)).symm,
    Iso.inv_hom_id_assoc]
  exact (MonoidalClosed.curry'_comp f g).symm

private theorem reverseHom_id (x : V) : reverseHom (𝟙 x) = 𝟙 _ := by
  rw [reverseHom, MonoidalClosed.curry'_id]
  exact ForgetEnrichment.homOf_eId V (Opposite.op x)

private def reverseIso {x y : V} (f : x ≅ y) :
    ForgetEnrichment.of V (Opposite.op y) ≅ ForgetEnrichment.of V (Opposite.op x) where
  hom := reverseHom f.hom
  inv := reverseHom f.inv
  hom_inv_id := by rw [reverseHom_comp, f.inv_hom_id, reverseHom_id]
  inv_hom_id := by rw [reverseHom_comp, f.hom_inv_id, reverseHom_id]

private theorem reverseHom_whisker {x y : V} (f : x ⟶ y) (z : V) :
    eHomWhiskerLeft V (ForgetEnrichment.of V (Opposite.op z)) (reverseHom f) =
      (MonoidalClosed.pre f).app z := by
  change (ρ_ ((ihom y).obj z)).inv ≫ _ ◁ MonoidalClosed.curry' f ≫
    eComp V (Opposite.op z) (Opposite.op y) (Opposite.op x) = _
  rw [eComp_op_eq]
  change (ρ_ ((ihom y).obj z)).inv ≫ (ihom y).obj z ◁ MonoidalClosed.curry' f ≫
    (β_ ((ihom y).obj z) ((ihom x).obj y)).hom ≫ eComp V x y z = _
  simp only [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight V f z

/-- Covariant representables preserve the weighted limits of their domain. -/
private theorem homFrom_preserves (a : K) (U : EnrichedFunctor V J V)
    (H : EnrichedFunctor V J K) : PreservesLimit (homFrom a) U H := by
  apply (preservesLimit_iff _ _ _).mpr
  intro x c hc
  let Ha := H.comp V (homFrom a)
  have hHa : sections (doubleOpposite H) (Opposite.op a) = Ha := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    rw [eqToHom_refl, Category.comp_id]
    change H.map j k ≫ curry
      ((β_ ((a ⟶[V] H.obj j)) ((H.obj j ⟶[V] H.obj k))).hom ≫
       (β_ ((H.obj j ⟶[V] H.obj k)) ((a ⟶[V] H.obj j))).hom ≫
        eComp V a (H.obj j) (H.obj k)) = _
    rw [SymmetricCategory.symmetry_assoc]
    rfl
  have exists_q (F : EnrichedFunctor V J V)
      (hF : sections (doubleOpposite H) (Opposite.op a) = F) :
      ∃ q : (a ⟶[V] x) ⟶ EnrichedTensorCoendSpec.limitObj U F, IsIso q ∧
        ∀ j, HEq (q ≫ NaturalHom.π U F j)
          (curry (leg c j ▷ (a ⟶[V] x) ≫
            (β_ (x ⟶[V] H.obj j) (a ⟶[V] x)).hom ≫ eComp V a x (H.obj j))) := by
    subst F
    exact ⟨limitComparison c a, (isWeightedLimit_iff c).mp hc a,
      fun j ↦ heq_of_eq (limitComparison_π c a j)⟩
  obtain ⟨q, hq, hp⟩ := exists_q Ha hHa
  have hp' (j : J) : q ≫ NaturalHom.π U Ha j =
      curry (leg c j ▷ (a ⟶[V] x) ≫
        (β_ (x ⟶[V] H.obj j) (a ⟶[V] x)).hom ≫ eComp V a x (H.obj j)) :=
    eq_of_heq (hp j)
  let d := EnrichedTensorCoend.cone U Ha
  let iso := reverseIso (asIso q)
  have he : mapCone (homFrom a) c = changeVertex d iso.hom := by
    apply family_ext
    intro j
    change leg (mapCone (homFrom a) c) j = leg (changeVertex d iso.hom) j
    rw [mapCone_leg, changeVertex_leg, EnrichedTensorCoend.cone_leg]
    change leg c j ≫ curry (eComp V a x (H.obj j)) =
      _ ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (Opposite.op (Ha.obj j))) (reverseHom q)
    rw [reverseHom_whisker]
    apply MonoidalClosed.uncurry_injective
    change uncurry (leg c j ≫ curry (eComp V a x (H.obj j))) =
      uncurry (curry ((β_ (NaturalHom.obj U Ha) (U.obj j)).hom ≫ uncurry (NaturalHom.π U Ha j)) ≫
        (MonoidalClosed.pre q).app (a ⟶[V] H.obj j))
    erw [MonoidalClosed.uncurry_pre_app]
    rw [MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hp', MonoidalClosed.uncurry_curry]
    let f : U.obj j ⟶ (x ⟶[V] H.obj j) := leg c j
    change (a ⟶[V] x) ◁ f ≫ eComp V a x (H.obj j) =
      (β_ (a ⟶[V] x) (U.obj j)).hom ≫ (f ▷ (a ⟶[V] x)) ≫
        (β_ (x ⟶[V] H.obj j) (a ⟶[V] x)).hom ≫ eComp V a x (H.obj j)
    rw [braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc]
  rw [he]
  exact isUniversal_changeVertex d iso (EnrichedTensorCoend.isLimit_cone U Ha)

private theorem isLimit_congr_leg {U : EnrichedFunctor V J V}
    {H₁ H₂ : EnrichedFunctor V J K} (he : H₁ = H₂)
    {z : K} {c₁ : Cone U H₁ z} {c₂ : Cone U H₂ z}
    (hl : ∀ j, HEq (leg c₁ j) (leg c₂ j)) (hc : IsLimit c₂) : IsLimit c₁ := by
  subst H₂
  have h : c₁ = c₂ := family_ext fun j ↦ eq_of_heq (hl j)
  exact h.symm ▸ hc

private theorem preservesLimit_comp {L : Type*} [EnrichedCategory V L]
    {M : Type*} [EnrichedCategory V M] (F : EnrichedFunctor V K L) (G : EnrichedFunctor V L M)
    (U : EnrichedFunctor V J V) (H : EnrichedFunctor V J K)
    (hF : PreservesLimit F U H) (hG : PreservesLimit G U (H.comp V F)) :
    PreservesLimit (F.comp V G) U H := by
  apply (preservesLimit_iff _ _ _).mpr
  intro x c hc
  have hF := (preservesLimit_iff _ _ _).mp hF x c hc
  have hG := (preservesLimit_iff _ _ _).mp hG _ _ hF
  apply isLimit_congr_leg _ _ hG
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, Category.assoc]
    rfl
  · intro j
    apply heq_of_eq
    simp only [mapCone_leg, EnrichedFunctor.comp_map, Category.assoc]
    rfl

variable {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]

/-- The diagram assigning to each b the covariant Kan extension kernel B(r-,b). -/
private abbrev kernelFunctor (r : EnrichedFunctor V A B) :=
  sectionsFunctor (opposite r)

private theorem kernel_preserves (r : EnrichedFunctor V A B) (U : EnrichedFunctor V J V)
    (H : EnrichedFunctor V J B) : PreservesLimit (kernelFunctor r) U H := by
  apply (preservesLimit_iff _ _ _).mpr
  intro x c hc
  apply (EnrichedPointwise.isLimit_iff_evaluation _).mpr
  intro a
  let ev := NaturalHom.evaluation (V := V) (C := V) a
  have h := (preservesLimit_iff _ _ _).mp (homFrom_preserves (r.obj a.unop) U H) x c hc
  have hh : (H.comp V (kernelFunctor r)).comp V ev = H.comp V (homFrom (r.obj a.unop)) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro j k
    rw [eqToHom_refl, Category.comp_id]
    simp only [EnrichedFunctor.comp_map, Category.assoc]
    change H.map j k ≫ (kernelFunctor r).map (H.obj j) (H.obj k) ≫
      NaturalHom.π (sections (opposite r) (H.obj j)) (sections (opposite r) (H.obj k)) a =
      H.map j k ≫ (homFrom (r.obj a.unop)).map (H.obj j) (H.obj k)
    rw [sectionsFunctor_map_π]
    rfl
  apply isLimit_congr_leg hh _ h
  intro j
  apply heq_of_eq
  simp only [mapCone_leg, Category.assoc]
  congr 1
  exact sectionsFunctor_map_π (opposite r) x (H.obj j) a

end Limits

section KanExtension

variable {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]

private abbrev opop {T : Type*} (a : T) : Tᵒᵖᵒᵖ := Opposite.op (Opposite.op a)

private theorem opposite_action (a b c : B) :
    (homTo (V := V) (Opposite.op a)).map (opop b) (opop c) =
      (homFrom a).map b c := by
  change curry (eComp V (opop a) (opop b) (opop c)) = curry (eComp V a b c)
  simp only [eComp_op_eq]
  change curry ((β_ (a ⟶[V] b) (b ⟶[V] c)).hom ≫
    (β_ (b ⟶[V] c) (a ⟶[V] b)).hom ≫ eComp V a b c) = _
  rw [SymmetricCategory.symmetry_assoc]

private abbrev lan (r : EnrichedFunctor V A B) (G : EnrichedFunctor V A V) :=
  fromOppositePresheaf (EnrichedChangeOfIndex.extension (opposite r) (asOppositePresheaf G))

private theorem lan_eq (r : EnrichedFunctor V A B) (G : EnrichedFunctor V A V) :
    lan r G = (kernelFunctor r).comp V (WeightClass.colimitOperation (WeightClassSpec.liftWeight G)) := by
  refine functor_eq_of_uncurry (F := lan r G) (G := _) (fun _ ↦ rfl) ?_
  intro b c
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id]
  apply EnrichedTensorCoend.tensor_hom_ext
  intro a
  let W := asOppositePresheaf G
  let H := kernelFunctor r
  let Pb := (H.obj b)
  let Pc := (H.obj c)
  let βb := Opposite.op b
  let βc := Opposite.op c
  have h := (EnrichedChangeOfIndex.extensionFormula (opposite r) W).action βb βc a
  simp only [eqToHom_refl, Category.comp_id] at h
  change (EnrichedTensorCoendSpec.ι W Pb.toEnrichedFunctor a ▷ (b ⟶[V] c)) ≫
    uncurry ((lan r G).map b c) =
    (EnrichedTensorCoendSpec.ι W Pb.toEnrichedFunctor a ▷ (b ⟶[V] c)) ≫
      uncurry (H.map b c ≫ (WeightClass.colimitOperation W).map Pb Pc)
  rw [MonoidalClosed.uncurry_natural_left, ← whisker_exchange_assoc]
  change _ = (W.obj (Opposite.op a) ⊗ Pb.toEnrichedFunctor.obj a) ◁ H.map b c ≫
    (EnrichedTensorCoendSpec.ι W Pb.toEnrichedFunctor a ▷ (Pb ⟶[V] Pc)) ≫
    uncurry (curry (colimitAction W Pb Pc))
  rw [MonoidalClosed.uncurry_curry]
  erw [colimitAction_ι, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← MonoidalClosed.uncurry_natural_left, sectionsFunctor_map_π]
  refine h.trans ?_
  exact congrArg (fun m ↦ (α_ (W.obj (Opposite.op a)) (r.obj a.unop ⟶[V] b) (b ⟶[V] c)).hom ≫
    W.obj (Opposite.op a) ◁ uncurry m ≫ EnrichedTensorCoendSpec.ι W Pc.toEnrichedFunctor a)
    (opposite_action (r.obj a.unop) b c)

private theorem lan_continuous {Φ : WeightClassSpec.Class.{w,v,i} V}
    (hA : WeightClassSpec.Complete Φ A) (hAx : WeightClassSpec.AxiomA Φ)
    (r : EnrichedFunctor V A B) (G : EnrichedFunctor V A V) (hG : WeightClassSpec.Continuous Φ G) :
    WeightClassSpec.Continuous Φ (lan r G) := by
  have hFlat : WeightClassSpec.Flat Φ (WeightClassSpec.liftWeight G) := hAx (A := A) hA G hG
  have hF : WeightClassSpec.Continuous Φ
      (WeightClass.colimitOperation (D := Aᵒᵖ) (WeightClassSpec.liftWeight G)) :=
    (WeightClass.presheafFlat_iff (D := Aᵒᵖ) (WeightClassSpec.liftWeight G) Φ).mp hFlat
  rw [lan_eq]
  intro J _ U hU H
  exact preservesLimit_comp _ _ U H (kernel_preserves r U H) (hF U hU _)

private def reindexHom {T : Type i} [EnrichedCategory V T]
    (F G : EnrichedFunctor V T V) :
    NaturalHom.obj F G ≅ NaturalHom.obj (asOppositePresheaf F) (asOppositePresheaf G) where
  hom := NaturalHom.lift
    (fun d ↦ NaturalHom.π F G d.unop.unop)
    (fun d e ↦ NaturalHom.naturality F G d.unop.unop e.unop.unop)
  inv := NaturalHom.lift
    (fun d ↦ NaturalHom.π (asOppositePresheaf F) (asOppositePresheaf G) (opop d))
    (fun d e ↦ NaturalHom.naturality (asOppositePresheaf F) (asOppositePresheaf G) (opop d) (opop e))
  hom_inv_id := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, NaturalHom.lift_π, Category.id_comp]
  inv_hom_id := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, NaturalHom.lift_π, Category.id_comp]

@[reassoc (attr := simp)]
private theorem reindexHom_π {T : Type i} [EnrichedCategory V T]
    (F G : EnrichedFunctor V T V) (d : Tᵒᵖᵒᵖ) :
    (reindexHom F G).hom ≫ NaturalHom.π (asOppositePresheaf F) (asOppositePresheaf G) d =
      NaturalHom.π F G d.unop.unop :=
  NaturalHom.lift_π _ (fun d e ↦ NaturalHom.naturality F G d.unop.unop e.unop.unop) _

private def reindex {T : Type i} [EnrichedCategory V T] :
    EnrichedFunctor V (EnrichedFunctorCategory V T V) (EnrichedPresheaf V Tᵒᵖ) where
  obj F := .of (asOppositePresheaf F.toEnrichedFunctor)
  map F G := (reindexHom F.toEnrichedFunctor G.toEnrichedFunctor).hom
  map_id F := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, reindexHom_π, EnrichedPointwise.eId_π]
    rfl
  map_comp F G H := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, reindexHom_π, EnrichedPointwise.eComp_π, tensorHom_comp_tensorHom_assoc]
    rfl

private abbrev reindexObj (T : Type i) [EnrichedCategory V T] :=
  (reindex (V := V) (T := T)).obj

private theorem reindex_restriction (r : EnrichedFunctor V A B)
    (F G : EnrichedFunctorCategory V B V) :
    (EnrichedPointwise.restriction r).map F G ≫
      (reindex (T := A)).map ((EnrichedPointwise.restriction r).obj F)
        ((EnrichedPointwise.restriction r).obj G) =
    (reindex (T := B)).map F G ≫
      (EnrichedChangeOfIndex.restrictionFunctor (opposite r)).map
        (reindexObj B F) (reindexObj B G) := by
  apply NaturalHom.hom_ext
  intro (d : Aᵒᵖᵒᵖ)
  let R := EnrichedPointwise.restriction (K := V) r
  let S := EnrichedChangeOfIndex.restrictionFunctor (opposite r)
  let P := (R.obj F).toEnrichedFunctor
  let Q := (R.obj G).toEnrichedFunctor
  change (R.map F G ≫ (reindexHom P Q).hom) ≫
    NaturalHom.π (asOppositePresheaf P) (asOppositePresheaf Q) d =
    ((reindexHom F.toEnrichedFunctor G.toEnrichedFunctor).hom ≫
      S.map (reindexObj B F) (reindexObj B G)) ≫
    NaturalHom.π (asOppositePresheaf P) (asOppositePresheaf Q) d
  simp only [Category.assoc]
  rw [reindexHom_π, EnrichedPointwise.restriction_map_π]
  have h := EnrichedPointwise.restriction_map_π (K := V) (opposite (opposite r))
    (reindexObj (V := V) B F) (reindexObj (V := V) B G) d
  refine (reindexHom_π F.toEnrichedFunctor G.toEnrichedFunctor
    ((opposite (opposite r)).obj d)).symm.trans ?_
  exact congrArg ((reindexHom F.toEnrichedFunctor G.toEnrichedFunctor).hom ≫ ·) h.symm

set_option maxHeartbeats 800000 in
private abbrev lanHom (r : EnrichedFunctor V A B) (G : EnrichedFunctorCategory V A V)
    (F : EnrichedFunctorCategory V B V) :
    (StrictEnrichedFunctor.of (lan r G.toEnrichedFunctor) ⟶[V] F) ≅
      (G ⟶[V] (EnrichedPointwise.restriction r).obj F) :=
  (reindexHom (lan r G.toEnrichedFunctor) F.toEnrichedFunctor) ≪≫
    (EnrichedChangeOfIndex.extensionAdjunction (opposite r)).homIso
      (reindexObj (V := V) A G) (reindexObj (V := V) B F) ≪≫
    (reindexHom G.toEnrichedFunctor (r.comp V F.toEnrichedFunctor)).symm

private theorem lanHom_natural (r : EnrichedFunctor V A B)
    (G : EnrichedFunctorCategory V A V) (F F' : EnrichedFunctorCategory V B V) :
    eComp V (StrictEnrichedFunctor.of (lan r G.toEnrichedFunctor)) F F' ≫ (lanHom r G F').hom =
      ((lanHom r G F).hom ⊗ₘ (EnrichedPointwise.restriction r).map F F') ≫
        eComp V G ((EnrichedPointwise.restriction r).obj F) ((EnrichedPointwise.restriction r).obj F') := by
  let I := reindex (V := V) (T := A)
  let J := reindex (V := V) (T := B)
  let R := EnrichedPointwise.restriction (K := V) r
  let P := StrictEnrichedFunctor.of (lan r G.toEnrichedFunctor)
  let a := EnrichedChangeOfIndex.extensionAdjunction (opposite r)
  let Q := reindexHom G.toEnrichedFunctor (R.obj F').toEnrichedFunctor
  apply (cancel_mono Q.hom).mp
  change (eComp V P F F' ≫ J.map P F' ≫
      (a.homIso (I.obj G) (J.obj F')).hom ≫ Q.inv) ≫ Q.hom =
    (((J.map P F ≫ (a.homIso (I.obj G) (J.obj F)).hom ≫
      (reindexHom G.toEnrichedFunctor (R.obj F).toEnrichedFunctor).inv) ⊗ₘ R.map F F') ≫
        eComp V G (R.obj F) (R.obj F')) ≫ Q.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = _ ≫ eComp V G (R.obj F) (R.obj F') ≫ I.map G (R.obj F')
  rw [J.map_comp_assoc]
  erw [a.naturality_right, I.map_comp, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, show I.map G (R.obj F) =
    (reindexHom G.toEnrichedFunctor (R.obj F).toEnrichedFunctor).hom from rfl,
    Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f ↦ ((J.map P F ≫ (a.homIso (I.obj G) (J.obj F)).hom) ⊗ₘ f) ≫
    eComp V (I.obj G) (I.obj (R.obj F)) (I.obj (R.obj F'))) (reindex_restriction r F F').symm

end KanExtension

section Adjunctions

variable {C : Type*} [EnrichedCategory V C] {D : Type*} [EnrichedCategory V D]
  {E : Type*} [EnrichedCategory V E]

open private whisker_middle comp_precomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
open private transpose_naturality_right from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedChangeOfIndex

private def componentIso {F G : EnrichedFunctor V C D} (a : StrictNatIso F G) (x : C) :
    ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (G.obj x) :=
  a.forget.app (ForgetEnrichment.of V x)

private def postcompIso (x : C) {y z : C}
    (a : ForgetEnrichment.of V y ≅ ForgetEnrichment.of V z) :
    (x ⟶[V] y) ≅ (x ⟶[V] z) where
  hom := eHomWhiskerLeft V (ForgetEnrichment.of V x) a.hom
  inv := eHomWhiskerLeft V (ForgetEnrichment.of V x) a.inv
  hom_inv_id := by
    rw [← eHomWhiskerLeft_comp, a.hom_inv_id]
    exact eHomWhiskerLeft_id V (ForgetEnrichment.of V x) (ForgetEnrichment.of V y)
  inv_hom_id := by
    rw [← eHomWhiskerLeft_comp, a.inv_hom_id]
    exact eHomWhiskerLeft_id V (ForgetEnrichment.of V x) (ForgetEnrichment.of V z)

private def precompIso {x y : C}
    (a : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V y) (z : C) :
    (y ⟶[V] z) ≅ (x ⟶[V] z) where
  hom := eHomWhiskerRight V a.hom (ForgetEnrichment.of V z)
  inv := eHomWhiskerRight V a.inv (ForgetEnrichment.of V z)
  hom_inv_id := by rw [← eHomWhiskerRight_comp, a.inv_hom_id, eHomWhiskerRight_id]; rfl
  inv_hom_id := by rw [← eHomWhiskerRight_comp, a.hom_inv_id, eHomWhiskerRight_id]; rfl

omit [EnrichedBase V] in
private theorem isIso_map_of_iso {F G : EnrichedFunctor V C D} (e : StrictNatIso F G)
    (x y : C) (h : IsIso (F.map x y)) : IsIso (G.map x y) := by
  let p := postcompIso (F.obj x) (componentIso e y)
  let q := precompIso (componentIso e x) (G.obj y)
  have h' : G.map x y ≫ q.hom = F.map x y ≫ p.hom := (e.hom.naturality x y).symm
  exact IsIso.of_isIso_fac_right h'

omit [EnrichedBase V] in
private theorem equivalenceMap_isIso (e : EnrichedEquivalence V C D) (x y : C) :
    IsIso (e.functor.map x y) := by
  let F := e.functor
  let G := e.inverse
  let f := F.map x y
  let g := G.map (F.obj x) (F.obj y)
  let h := F.map (G.obj (F.obj x)) (G.obj (F.obj y))
  have : IsIso (f ≫ g) := isIso_map_of_iso e.unitIso x y (by
    change IsIso (𝟙 _)
    infer_instance)
  have : IsIso (g ≫ h) := isIso_map_of_iso
    ⟨e.counitIso.inv, e.counitIso.hom, e.counitIso.inv_hom_id, e.counitIso.hom_inv_id⟩
    (F.obj x) (F.obj y) (by
      change IsIso (𝟙 _)
      infer_instance)
  have : Mono g := mono_of_mono g h
  have : IsSplitEpi g := IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsIso g := isIso_of_mono_of_isSplitEpi g
  exact IsIso.of_isIso_comp_right f g

private def representationAdjunction
    (R : EnrichedFunctor V D C) (L₀ : C → D)
    (T : ∀ x y, (L₀ x ⟶[V] y) ≅ (x ⟶[V] R.obj y))
    (hn : ∀ x y y', eComp V (L₀ x) y y' ≫ (T x y').hom =
      ((T x y).hom ⊗ₘ R.map y y') ≫ eComp V x (R.obj y) (R.obj y')) :
    Σ L : EnrichedFunctor V C D, EnrichedAdjunction L R := by
  let η (x : C) := eId V (L₀ x) ≫ (T x (L₀ x)).hom
  have hT (x : C) (y : D) : (T x y).hom =
      R.map (L₀ x) y ≫ enrichedPrecomp (η x) (R.obj y) := by
    change _ = R.map _ _ ≫ (λ_ _).inv ≫ η x ▷ _ ≫ eComp V _ _ _
    rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc,
      ← whiskerRight_comp_tensorHom_assoc, ← hn, e_id_comp_assoc]
  exact ⟨leftFunctor R L₀ T η hT (fun _ ↦ rfl),
    representedAdjunction R L₀ T η hT (fun _ ↦ rfl)⟩

private def equivalenceHomIso (e : EnrichedEquivalence V C D) (x : D) (y : C) :
    (e.inverse.obj x ⟶[V] y) ≅ (x ⟶[V] e.functor.obj y) := by
  letI := equivalenceMap_isIso e (e.inverse.obj x) y
  exact asIso (e.functor.map (e.inverse.obj x) y) ≪≫
    precompIso (componentIso
      (F := EnrichedFunctor.id V D) (G := e.inverse.comp V e.functor)
      ⟨e.counitIso.inv, e.counitIso.hom, e.counitIso.inv_hom_id, e.counitIso.hom_inv_id⟩ x)
      (e.functor.obj y)

private def equivalenceAdjunction (e : EnrichedEquivalence V C D) :
    EnrichedAdjunction e.inverse e.functor where
  homIso := equivalenceHomIso e
  naturality_right := transpose_naturality_right e.functor e.inverse.obj
    (equivalenceHomIso e) e.counitIso.inv.app (fun _ _ ↦ rfl)
  naturality_left x x' y := by
    change (e.inverse.map x x' ▷ _) ≫ eComp V (e.inverse.obj x) (e.inverse.obj x') y ≫
        e.functor.map _ _ ≫ enrichedPrecomp (e.counitIso.inv.app x) (e.functor.obj y) =
      _ ◁ (e.functor.map _ _ ≫ enrichedPrecomp (e.counitIso.inv.app x') (e.functor.obj y)) ≫
        eComp V x x' (e.functor.obj y)
    rw [e.functor.map_comp_assoc, whiskerRight_comp_tensorHom_assoc]
    rw [show e.inverse.map x x' ≫ e.functor.map _ _ =
      (e.inverse.comp V e.functor).map x x' from rfl]
    erw [comp_precomp]
    erw [tensorHom_def'_assoc, ← comp_whiskerRight_assoc, ← e.counitIso.inv.naturality_hom]
    simp only [EnrichedFunctor.id_map, Category.id_comp]
    erw [whisker_middle, ← whiskerLeft_comp_assoc]
    rfl

private def composeAdjunction {F : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    {G : EnrichedFunctor V D E} {S : EnrichedFunctor V E D}
    (a : EnrichedAdjunction F R) (b : EnrichedAdjunction G S) :
    EnrichedAdjunction (F.comp V G) (S.comp V R) where
  homIso x y := b.homIso (F.obj x) y ≪≫ a.homIso x (S.obj y)
  naturality_left x x' y := by
    change ((F.map x x' ≫ G.map (F.obj x) (F.obj x')) ▷ _) ≫
        eComp V (G.obj (F.obj x)) (G.obj (F.obj x')) y ≫
        (b.homIso (F.obj x) y).hom ≫ (a.homIso x (S.obj y)).hom =
      _ ◁ ((b.homIso (F.obj x') y).hom ≫ (a.homIso x' (S.obj y)).hom) ≫ eComp V x x' _
    rw [comp_whiskerRight_assoc, b.naturality_left_assoc, ← whisker_exchange_assoc,
      a.naturality_left, ← whiskerLeft_comp_assoc]
  naturality_right x y y' := by
    change eComp V (G.obj (F.obj x)) y y' ≫ (b.homIso (F.obj x) y').hom ≫
        (a.homIso x (S.obj y')).hom =
      (((b.homIso (F.obj x) y).hom ≫ (a.homIso x (S.obj y)).hom) ⊗ₘ
        (S.map y y' ≫ R.map (S.obj y) (S.obj y'))) ≫ eComp V x _ _
    rw [b.naturality_right_assoc, a.naturality_right, ← tensorHom_comp_tensorHom_assoc]

private def changeRightAdjunction {F : EnrichedFunctor V C D} {R R' : EnrichedFunctor V D C}
    (a : EnrichedAdjunction F R) (s : StrictNatIso R R') : EnrichedAdjunction F R' where
  homIso x y := a.homIso x y ≪≫ postcompIso x (componentIso s y)
  naturality_left x x' y := by
    change _ ≫ _ ≫ (a.homIso x y).hom ≫ enrichedPostcomp x (s.hom.app y) =
      _ ◁ ((a.homIso x' y).hom ≫ enrichedPostcomp x' (s.hom.app y)) ≫ eComp V x x' _
    rw [a.naturality_left_assoc, whiskerLeft_comp_assoc]
    exact congrArg (_ ≫ ·) (eComp_eHomWhiskerLeft V (ForgetEnrichment.of V x)
      (ForgetEnrichment.of V x') (ForgetEnrichment.homOf V (s.hom.app y)))
  naturality_right x y y' := by
    change eComp V (F.obj x) y y' ≫ (a.homIso x y').hom ≫ enrichedPostcomp x (s.hom.app y') =
      (((a.homIso x y).hom ≫ enrichedPostcomp x (s.hom.app y)) ⊗ₘ R'.map y y') ≫ eComp V x _ _
    have h : eComp V x (R.obj y) (R.obj y') ≫ enrichedPostcomp x (s.hom.app y') =
        (x ⟶[V] R.obj y) ◁ enrichedPostcomp (R.obj y) (s.hom.app y') ≫
          eComp V x (R.obj y) (R'.obj y') :=
      eComp_eHomWhiskerLeft V (ForgetEnrichment.of V x) (ForgetEnrichment.of V (R.obj y))
        (ForgetEnrichment.homOf V (s.hom.app y'))
    rw [a.naturality_right_assoc, tensorHom_def_assoc, h, ← whiskerLeft_comp_assoc]
    change _ ≫ _ ◁ (R.map y y' ≫ enrichedPostcomp (R.obj y) (s.hom.app y')) ≫ _ = _
    rw [s.hom.naturality_hom, whiskerLeft_comp_assoc, ← whisker_middle,
      tensorHom_def'_assoc, comp_whiskerRight_assoc]
    simp only [← whisker_exchange_assoc]


private def strictIsoOfComponents {F G : EnrichedFunctor V C D} (a : StrictNatTrans F G)
    (h : ∀ x, IsIso (ForgetEnrichment.homOf V (a.app x))) : StrictNatIso F G := by
  let γ (x : C) : ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (G.obj x) :=
    asIso (ForgetEnrichment.homOf V (a.app x))
  let b : StrictNatTrans G F := {
    app := fun x ↦ ForgetEnrichment.homTo V (γ x).inv
    naturality := by
      intro x y
      let U := ForgetEnrichment.of V (F.obj x)
      let U' := ForgetEnrichment.of V (G.obj x)
      let T := ForgetEnrichment.of V (F.obj y)
      let T' := ForgetEnrichment.of V (G.obj y)
      let p := precompIso (γ x) (F.obj y)
      apply (cancel_mono p.hom).mp
      have ha : F.map x y ≫ eHomWhiskerLeft V U (γ y).hom =
          G.map x y ≫ eHomWhiskerRight V (γ x).hom T' := a.naturality x y
      change (G.map x y ≫ eHomWhiskerLeft V U' (γ y).inv) ≫
          eHomWhiskerRight V (γ x).hom T =
        (F.map x y ≫ eHomWhiskerRight V (γ x).inv T) ≫ eHomWhiskerRight V (γ x).hom T
      have h₁ := eHom_whisker_exchange V (γ x).hom (γ y).inv
      have h₂ : eHomWhiskerLeft V U (γ y).hom ≫ eHomWhiskerLeft V U (γ y).inv = 𝟙 _ := by
        rw [← eHomWhiskerLeft_comp, (γ y).hom_inv_id]
        exact eHomWhiskerLeft_id V U T
      have h₃ : eHomWhiskerRight V (γ x).inv T ≫ eHomWhiskerRight V (γ x).hom T = 𝟙 _ := by
        rw [← eHomWhiskerRight_comp, (γ x).hom_inv_id]
        exact eHomWhiskerRight_id V U T
      calc
        _ = G.map x y ≫ (eHomWhiskerLeft V U' (γ y).inv ≫ eHomWhiskerRight V (γ x).hom T) :=
          Category.assoc _ _ _
        _ = (G.map x y ≫ eHomWhiskerRight V (γ x).hom T') ≫ eHomWhiskerLeft V U (γ y).inv :=
          (congrArg (G.map x y ≫ ·) h₁).trans (Category.assoc _ _ _).symm
        _ = (F.map x y ≫ eHomWhiskerLeft V U (γ y).hom) ≫ eHomWhiskerLeft V U (γ y).inv :=
          congrArg (· ≫ eHomWhiskerLeft V U (γ y).inv) ha.symm
        _ = F.map x y := (Category.assoc _ _ _).trans
          ((congrArg (F.map x y ≫ ·) h₂).trans (Category.comp_id _))
        _ = _ := ((Category.assoc _ _ _).trans
          ((congrArg (F.map x y ≫ ·) h₃).trans (Category.comp_id _))).symm
      }
  refine ⟨a, b, ?_, ?_⟩
  · apply StrictNatTrans.ext
    funext x
    have hh := congrArg (ForgetEnrichment.homTo V) (γ x).hom_inv_id
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id] at hh
    simpa only [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app, Category.assoc] using! hh
  · apply StrictNatTrans.ext
    funext x
    have hh := congrArg (ForgetEnrichment.homTo V) (γ x).inv_hom_id
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id] at hh
    simpa only [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app, Category.assoc] using! hh

omit [EnrichedBase V] in
private theorem counit_precomp {F : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (a : EnrichedAdjunction F R) (y z : D) :
    enrichedPrecomp (a.counitApp y) z = R.map y z ≫ (a.homIso (R.obj y) z).inv := by
  have h := a.counit.naturality_hom y z
  change (R.map y z ≫ F.map (R.obj y) (R.obj z)) ≫
      enrichedPostcomp (F.obj (R.obj y)) (a.counitApp z) =
    𝟙 _ ≫ enrichedPrecomp (a.counitApp y) z at h
  rw [Category.id_comp, Category.assoc, ← a.inv_eq] at h
  exact h.symm

private def counitIso {F : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (a : EnrichedAdjunction F R) (hR : ∀ y z, IsIso (R.map y z)) :
    StrictNatIso (R.comp V F) (EnrichedFunctor.id V D) :=
  strictIsoOfComponents a.counit (fun y ↦ by
    change IsIso (ForgetEnrichment.homOf V (a.counitApp y))
    apply isIso_of_coyoneda_map_bijective
    intro z
    let z' := ForgetEnrichment.to V z
    have h : IsIso (enrichedPrecomp (a.counitApp y) z') := by
      rw [counit_precomp]
      have := hR y z'
      infer_instance
    let e := asIso (enrichedPrecomp (a.counitApp y) z')
    have he : Function.Bijective (fun g : 𝟙_ V ⟶ (y ⟶[V] z') ↦
        g ≫ enrichedPrecomp (a.counitApp y) z') :=
      ((CategoryTheory.coyoneda.obj (Opposite.op (𝟙_ V))).mapIso e).toEquiv.bijective
    have heq : (fun g : 𝟙_ V ⟶ (y ⟶[V] z') ↦
        ForgetEnrichment.homTo V (ForgetEnrichment.homOf V (a.counitApp y) ≫
          ForgetEnrichment.homOf V g)) = (fun g ↦ g ≫ enrichedPrecomp (a.counitApp y) z') := by
      funext g
      rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
      change _ = g ≫ (λ_ _).inv ≫ a.counitApp y ▷ _ ≫ eComp V _ _ _
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
      exact Category.assoc _ _ _
    change Function.Bijective (fun g : 𝟙_ V ⟶ (y ⟶[V] z') ↦
      ForgetEnrichment.homTo V (ForgetEnrichment.homOf V (a.counitApp y) ≫ ForgetEnrichment.homOf V g))
    rw [heq]
    exact he)

private theorem oppositePostcomp {x y z : C} (f : 𝟙_ V ⟶ x ⟶[V] y) :
    enrichedPostcomp (Opposite.op z) (Y := Opposite.op y) (Z := Opposite.op x) f =
      enrichedPrecomp f z := by
  change (ρ_ (y ⟶[V] z)).inv ≫ (y ⟶[V] z) ◁ f ≫
    eComp V (Opposite.op z) (Opposite.op y) (Opposite.op x) = _
  rw [eComp_op_eq]
  change (ρ_ (y ⟶[V] z)).inv ≫ (y ⟶[V] z) ◁ f ≫
    (β_ (y ⟶[V] z) (x ⟶[V] y)).hom ≫ eComp V x y z = _
  simp only [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc]
  rfl

private theorem oppositePrecomp {x y z : C} (f : 𝟙_ V ⟶ x ⟶[V] y) :
    enrichedPrecomp (X := Opposite.op y) (Y := Opposite.op x) f (Opposite.op z) =
      enrichedPostcomp z f := by
  change (λ_ (z ⟶[V] x)).inv ≫ (f ▷ (z ⟶[V] x)) ≫
    eComp V (Opposite.op y) (Opposite.op x) (Opposite.op z) = _
  rw [eComp_op_eq]
  change (λ_ (z ⟶[V] x)).inv ≫ (f ▷ (z ⟶[V] x)) ≫
    (β_ (x ⟶[V] y) (z ⟶[V] x)).hom ≫ eComp V z x y = _
  simp only [braiding_naturality_left_assoc, braiding_tensorUnit_left, Category.assoc,
    Iso.inv_hom_id_assoc]
  rfl

private def oppositeTransformation {F G : EnrichedFunctor V C D} (a : StrictNatTrans F G) :
    StrictNatTrans (opposite G) (opposite F) where
  app x := a.app x.unop
  naturality := by
    intro x y
    change G.map y.unop x.unop ≫ enrichedPostcomp (Opposite.op (G.obj x.unop))
      (Y := Opposite.op (G.obj y.unop)) (Z := Opposite.op (F.obj y.unop)) (a.app y.unop) =
      F.map y.unop x.unop ≫ enrichedPrecomp (X := Opposite.op (G.obj x.unop))
        (Y := Opposite.op (F.obj x.unop)) (a.app x.unop) (Opposite.op (F.obj y.unop))
    rw [oppositePostcomp, oppositePrecomp]
    exact (a.naturality y.unop x.unop).symm

private theorem opposite_unit_comp {x y z : D}
    (f : 𝟙_ V ⟶ x ⟶[V] y) (g : 𝟙_ V ⟶ y ⟶[V] z) :
    (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ f) ≫ eComp V (Opposite.op z) (Opposite.op y) (Opposite.op x) =
    (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V x y z := by
  rw [eComp_op_eq]
  change (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ f) ≫
    (β_ (y ⟶[V] z) (x ⟶[V] y)).hom ≫ eComp V x y z = _
  rw [braiding_naturality_assoc]
  simp only [braiding_tensorUnit_left, Category.assoc]
  rw [show (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv from (unitors_inv_equal (C := V)).symm,
    Iso.inv_hom_id_assoc]

private def oppositeIso {F G : EnrichedFunctor V C D} (a : StrictNatIso F G) :
    StrictNatIso (opposite F) (opposite G) where
  hom := oppositeTransformation a.inv
  inv := oppositeTransformation a.hom
  hom_inv_id := by
    apply StrictNatTrans.ext
    funext x
    change (λ_ (𝟙_ V)).inv ≫ (a.inv.app x.unop ⊗ₘ a.hom.app x.unop) ≫
      eComp V (Opposite.op (F.obj x.unop)) (Opposite.op (G.obj x.unop)) (Opposite.op (F.obj x.unop)) =
        eId V (F.obj x.unop)
    rw [opposite_unit_comp]
    exact congrArg (fun f : StrictNatTrans F F ↦ f.app x.unop) a.hom_inv_id
  inv_hom_id := by
    apply StrictNatTrans.ext
    funext x
    change (λ_ (𝟙_ V)).inv ≫ (a.hom.app x.unop ⊗ₘ a.inv.app x.unop) ≫
      eComp V (Opposite.op (G.obj x.unop)) (Opposite.op (F.obj x.unop)) (Opposite.op (G.obj x.unop)) =
        eId V (G.obj x.unop)
    rw [opposite_unit_comp]
    exact congrArg (fun f : StrictNatTrans G G ↦ f.app x.unop) a.inv_hom_id

end Adjunctions

section Restriction

variable {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {Φ : WeightClassSpec.Class.{w,v,i} V}

local notation "ops" => NaturalHom.pointwiseOperations

open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics

local instance continuousCategory {T : Type i} [EnrichedCategory V T] :
    EnrichedCategory V (ContinuousFunctors Φ T V) :=
  continuousEnrichment (Φ := Φ) ops

private def restrictContinuous (r : EnrichedFunctor V A B) (hr : WeightClassSpec.Continuous Φ r) :
    EnrichedFunctor V (ContinuousFunctors Φ B V) (ContinuousFunctors Φ A V) where
  obj F := ⟨.of (r.comp V F.obj.toEnrichedFunctor), by
    intro J _ U hU H
    exact preservesLimit_comp _ _ U H (hr U hU H) (F.property U hU _)⟩
  map F G := (EnrichedPointwise.restriction (K := V) r).map F.obj G.obj
  map_id F := (EnrichedPointwise.restriction (K := V) r).map_id F.obj
  map_comp F G H := (EnrichedPointwise.restriction (K := V) r).map_comp F.obj G.obj H.obj

private def continuousLanObject (r : EnrichedFunctor V A B)
    (hA : WeightClassSpec.Complete Φ A) (hAx : WeightClassSpec.AxiomA Φ)
    (G : ContinuousFunctors Φ A V) : ContinuousFunctors Φ B V :=
  ⟨.of (lan r G.obj.toEnrichedFunctor), lan_continuous hA hAx r _ G.property⟩

private abbrev continuousLan (r : EnrichedFunctor V A B) (hr : WeightClassSpec.Continuous Φ r)
    (hA : WeightClassSpec.Complete Φ A) (hAx : WeightClassSpec.AxiomA Φ) :
    Σ L : EnrichedFunctor V (ContinuousFunctors Φ A V) (ContinuousFunctors Φ B V),
      EnrichedAdjunction L (restrictContinuous r hr) :=
  representationAdjunction (restrictContinuous r hr) (continuousLanObject r hA hAx)
    (fun G F ↦ by
      change (StrictEnrichedFunctor.of (lan r G.obj.toEnrichedFunctor) ⟶[V] F.obj) ≅
        (G.obj ⟶[V] (EnrichedPointwise.restriction (K := V) r).obj F.obj)
      exact lanHom r G.obj F.obj)
    (fun G F F' ↦ by
      change eComp V (StrictEnrichedFunctor.of (lan r G.obj.toEnrichedFunctor)) F.obj F'.obj ≫
          (lanHom r G.obj F'.obj).hom =
        ((lanHom r G.obj F.obj).hom ⊗ₘ (EnrichedPointwise.restriction (K := V) r).map F.obj F'.obj) ≫
          eComp V G.obj ((EnrichedPointwise.restriction (K := V) r).obj F.obj)
            ((EnrichedPointwise.restriction (K := V) r).obj F'.obj)
      exact lanHom_natural r G.obj F.obj F'.obj)

open private familyAdjunction uncurry_restrictFamily ι_extendComponent uncurry_extendFamily
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedChangeOfIndex

private theorem lan_formula (r : EnrichedFunctor V A B) (G : EnrichedFunctor V A V) :
    ∃ p : PointwiseFormula (opposite r) (asOppositePresheaf G) (asOppositePresheaf (lan r G)),
      PointwiseUniversal p := by
  let j := opposite r
  let W := asOppositePresheaf G
  let p := EnrichedChangeOfIndex.extensionFormula j W
  refine ⟨p, ?_⟩
  intro M Z
  refine ⟨familyAdjunction j W M Z, ?_, ?_⟩
  · intro s a
    erw [uncurry_restrictFamily]
    rfl
  · intro t b a
    erw [uncurry_extendFamily]
    simpa only [PointwiseFormula.inclusion, p, EnrichedChangeOfIndex.extensionFormula,
      eqToHom_refl, Category.comp_id] using ι_extendComponent j W M t (Opposite.op b) a

private theorem homMap_ext {P P' Q Q' : EnrichedFunctorCategory V B V} (hp : P = P') (hq : Q = Q')
    {Z : V} {f : Z ⟶ P ⟶[V] Q} {g : Z ⟶ P' ⟶[V] Q'}
    (h : ∀ d, HEq (f ≫ NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor d)
      (g ≫ NaturalHom.π P'.toEnrichedFunctor Q'.toEnrichedFunctor d)) :
    f ≫ eqToHom (by rw [hp, hq]) = g := by
  subst P'
  subst Q'
  rw [eqToHom_refl, Category.comp_id]
  exact NaturalHom.hom_ext fun d ↦ eq_of_heq (h d)

private theorem restrictionFunctor_ext {C : Type*} [EnrichedCategory V C]
    {F G : EnrichedFunctor V C (EnrichedFunctorCategory V B V)}
    (h : ∀ x, F.obj x = G.obj x)
    (hm : ∀ x y d, HEq (F.map x y ≫ NaturalHom.π (F.obj x).toEnrichedFunctor (F.obj y).toEnrichedFunctor d)
      (G.map x y ≫ NaturalHom.π (G.obj x).toEnrichedFunctor (G.obj y).toEnrichedFunctor d)) :
    F = G :=
  EnrichedFunctor.ext V h fun x y ↦ homMap_ext (h x) (h y) (hm x y)

private theorem parametric_naturality {F G : EnrichedFunctor V B V} {Z : V}
    {x y : B} (f : 𝟙_ V ⟶ x ⟶[V] y) (n : ∀ b, Z ⟶ (ihom (F.obj b)).obj (G.obj b))
    (hn : IsNatural F G n) :
    n x ≫ enrichedPostcomp (F.obj x) (f ≫ G.map x y) =
    n y ≫ enrichedPrecomp (f ≫ F.map x y) (G.obj y) := by
  have h := congrArg (fun k ↦ (ρ_ Z).inv ≫ Z ◁ f ≫ k) (hn x y)
  change _ ≫ _ ≫ (β_ Z (x ⟶[V] y)).hom ≫ _ ≫ _ = _ at h
  rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc] at h
  change n x ≫ (ρ_ _).inv ≫ _ ◁ (f ≫ G.map x y) ≫ _ =
    n y ≫ (λ_ _).inv ≫ (f ≫ F.map x y) ▷ _ ≫ _
  rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc]
  rw [← tensorHom_def_assoc, ← tensorHom_def'_assoc]
  exact h.symm

private def restrictTransformation {k l : EnrichedFunctor V A B} (a : StrictNatTrans k l) :
    StrictNatTrans (EnrichedPointwise.restriction (K := V) k) (EnrichedPointwise.restriction l) where
  app F := NaturalHom.strictEquiv _ _ (a.whiskerRight F.toEnrichedFunctor)
  naturality := by
    intro F G
    let R := EnrichedPointwise.restriction (K := V) k
    let S := EnrichedPointwise.restriction (K := V) l
    let η (F : EnrichedFunctorCategory V B V) :=
      NaturalHom.strictEquiv _ _ (a.whiskerRight F.toEnrichedFunctor)
    change R.map F G ≫ enrichedPostcomp (R.obj F) (η G) =
      S.map F G ≫ enrichedPrecomp (η F) (S.obj G)
    apply NaturalHom.hom_ext
    intro d
    let ev := NaturalHom.evaluation (V := V) (C := V) d
    change (R.map F G ≫ enrichedPostcomp (R.obj F) (η G)) ≫ ev.map (R.obj F) (S.obj G) =
      (S.map F G ≫ enrichedPrecomp (η F) (S.obj G)) ≫ ev.map (R.obj F) (S.obj G)
    rw [Category.assoc, Category.assoc]
    have he := map_postcomp ev (R.obj F) (η G)
    have he' := map_precomp ev (η F) (S.obj G)
    have eh : enrichedPostcomp (R.obj F) (η G) ≫ ev.map (R.obj F) (S.obj G) =
        ev.map (R.obj F) (R.obj G) ≫ enrichedPostcomp (ev.obj (R.obj F))
          (η G ≫ ev.map (R.obj G) (S.obj G)) := he
    have eh' : enrichedPrecomp (η F) (S.obj G) ≫ ev.map (R.obj F) (S.obj G) =
        ev.map (S.obj F) (S.obj G) ≫ enrichedPrecomp
          (η F ≫ ev.map (R.obj F) (S.obj F)) (ev.obj (S.obj G)) := he'
    rw [eh, eh']
    change (R.map F G) ≫ NaturalHom.π _ _ d ≫
        enrichedPostcomp _ (η G ≫ NaturalHom.π _ _ d) =
      (S.map F G) ≫ NaturalHom.π _ _ d ≫ enrichedPrecomp (η F ≫ NaturalHom.π _ _ d) _
    rw [EnrichedPointwise.restriction_map_π_assoc, EnrichedPointwise.restriction_map_π_assoc,
      NaturalHom.strictEquiv_π, NaturalHom.strictEquiv_π]
    exact parametric_naturality (a.app d) (NaturalHom.π F.toEnrichedFunctor G.toEnrichedFunctor)
      (NaturalHom.naturality _ _)

private def restrictIso {k l : EnrichedFunctor V A B} (a : StrictNatIso k l) :
    StrictNatIso (EnrichedPointwise.restriction (K := V) k) (EnrichedPointwise.restriction l) :=
  strictIsoOfComponents (restrictTransformation a.hom) fun F ↦ by
    let e := (whiskerIso a F.toEnrichedFunctor).toIso
    change IsIso ((ForgetEnrichment.equivInverse V (EnrichedFunctorCategory V A V)).map e.hom)
    infer_instance

section ReflectionConstruction

variable (k : EnrichedFunctor V B A) (r : EnrichedFunctor V A B)
  (hr : WeightClassSpec.Continuous Φ r)

private theorem restriction_id_comp (F : EnrichedFunctor V B V) :
    (EnrichedFunctor.id V B).comp V F = F := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro x y
  simp only [EnrichedFunctor.comp_map, EnrichedFunctor.id_map, eqToHom_refl, Category.id_comp,
    Category.comp_id]
  rfl

private def inclusionRestrictionIso
    (e : EnrichedEquivalence V (ContinuousFunctors Φ A V) (EnrichedFunctorCategory V B V))
    (he : ∀ G, (e.functor.obj G).toEnrichedFunctor = k.comp V G.obj.toEnrichedFunctor)
    (hm : ∀ F G d, HEq
      (e.functor.map F G ≫ proj (e.functor.obj F).toEnrichedFunctor (e.functor.obj G).toEnrichedFunctor d)
      (proj F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor (k.obj d)))
    (s : StrictNatIso (EnrichedFunctor.id V B) (k.comp V r)) :
    StrictNatIso ((restrictContinuous r hr).comp V e.functor) (inclusion (Φ := Φ) ops) := by
  let inc := inclusion (D := B) (Φ := Φ) ops
  let incA := inclusion (D := A) (Φ := Φ) ops
  let resK := EnrichedPointwise.restriction (K := V) k
  let resKR := EnrichedPointwise.restriction (K := V) (k.comp V r)
  let resId := EnrichedPointwise.restriction (K := V) (EnrichedFunctor.id V B)
  let R := restrictContinuous r hr
  have hk : e.functor = incA.comp V resK := by
    apply restrictionFunctor_ext
    · exact he
    · intro F G d
      refine (hm F G d).trans (heq_of_eq ?_)
      change NaturalHom.π F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor (k.obj d) =
        (𝟙 _ ≫ resK.map F.obj G.obj) ≫
          NaturalHom.π (resK.obj F.obj).toEnrichedFunctor (resK.obj G.obj).toEnrichedFunctor d
      rw [Category.id_comp]
      exact (EnrichedPointwise.restriction_map_π k F.obj G.obj d).symm
  have hcomp : R.comp V e.functor = inc.comp V resKR := by
    rw [hk]
    apply restrictionFunctor_ext
    · intro F
      change k.comp V (r.comp V F.obj.toEnrichedFunctor) =
        (k.comp V r).comp V F.obj.toEnrichedFunctor
      refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
      intro x y
      simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, Category.assoc]
      rfl
    · intro F G d
      apply heq_of_eq
      let resR := EnrichedPointwise.restriction (K := V) r
      change (resR.map F.obj G.obj ≫ 𝟙 _ ≫ resK.map (resR.obj F.obj) (resR.obj G.obj)) ≫
          NaturalHom.π (resK.obj (resR.obj F.obj)).toEnrichedFunctor
            (resK.obj (resR.obj G.obj)).toEnrichedFunctor d =
        (𝟙 _ ≫ resKR.map F.obj G.obj) ≫
          NaturalHom.π (resKR.obj F.obj).toEnrichedFunctor (resKR.obj G.obj).toEnrichedFunctor d
      simp only [Category.id_comp, Category.assoc]
      have h₁ := EnrichedPointwise.restriction_map_π k (resR.obj F.obj) (resR.obj G.obj) d
      have h₂ := EnrichedPointwise.restriction_map_π r F.obj G.obj (k.obj d)
      have h₃ := EnrichedPointwise.restriction_map_π (k.comp V r) F.obj G.obj d
      exact ((congrArg (resR.map F.obj G.obj ≫ ·) h₁).trans h₂).trans h₃.symm
  have hid : inc.comp V resId = inc := by
    apply restrictionFunctor_ext
    · intro F
      exact restriction_id_comp F.obj.toEnrichedFunctor
    · intro F G d
      apply heq_of_eq
      change (𝟙 _ ≫ resId.map F.obj G.obj) ≫
          NaturalHom.π (resId.obj F.obj).toEnrichedFunctor (resId.obj G.obj).toEnrichedFunctor d =
        𝟙 _ ≫ NaturalHom.π F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor d
      simp only [Category.id_comp]
      exact EnrichedPointwise.restriction_map_π (EnrichedFunctor.id V B) F.obj G.obj d
  change StrictNatIso (R.comp V e.functor) inc
  let t := restrictIso s
  let u : StrictNatIso (inc.comp V resKR) (inc.comp V resId) :=
    ⟨t.inv.whiskerLeft inc, t.hom.whiskerLeft inc,
      StrictNatTrans.ext (funext fun F ↦ congrArg (fun a ↦ a.app (inc.obj F)) t.inv_hom_id),
      StrictNatTrans.ext (funext fun F ↦ congrArg (fun a ↦ a.app (inc.obj F)) t.hom_inv_id)⟩
  exact (congrArg₂ (fun f g ↦ StrictNatIso f g) hcomp.symm hid).mp u

private theorem reflected_colimits
    {L : EnrichedFunctor V (EnrichedFunctorCategory V B V) (ContinuousFunctors Φ B V)}
    (adj : EnrichedAdjunction L (inclusion (Φ := Φ) ops))
    {J : Type i} [EnrichedCategory V J] (W : EnrichedFunctor V Jᵒᵖ V) :
    HasColimitsOfWeight (ContinuousFunctors Φ B V) W := by
  intro H
  let F := H.comp V (inclusion (Φ := Φ) ops)
  let c := EnrichedPointwise.pointwiseCocone W F
  have hc := EnrichedPointwise.isColimit_pointwiseCocone W F
  obtain ⟨c', h, _⟩ := (adj.preservesColimits W) F _ c hc
  let cIso := counitIso adj (fun _ _ ↦ by
    change IsIso (𝟙 _)
    infer_instance)
  let t := oppositeIso cIso
  let a := StrictNatTrans.whiskerLeft (opposite H) t.hom
  let b := StrictNatTrans.whiskerLeft (opposite H) t.inv
  let s : StrictNatIso ((opposite H).comp V (opposite ((inclusion (Φ := Φ) ops).comp V L)))
      ((opposite H).comp V (opposite (EnrichedFunctor.id V (ContinuousFunctors Φ B V)))) :=
    ⟨a, b,
      StrictNatTrans.ext (funext fun j ↦ congrArg (fun f ↦ f.app ((opposite H).obj j)) t.hom_inv_id),
      StrictNatTrans.ext (funext fun j ↦ congrArg (fun f ↦ f.app ((opposite H).obj j)) t.inv_hom_id)⟩
  have ha : (opposite H).comp V (opposite ((inclusion (Φ := Φ) ops).comp V L)) =
      opposite (F.comp V L) := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    rw [eqToHom_refl, Category.comp_id]
    change H.map y.unop x.unop ≫ (_ ≫ L.map _ _) = (H.map y.unop x.unop ≫ _) ≫ L.map _ _
    exact (Category.assoc _ _ _).symm
  have hb : (opposite H).comp V (opposite (EnrichedFunctor.id V (ContinuousFunctors Φ B V))) =
      opposite H := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
    intro x y
    rw [eqToHom_refl, Category.comp_id]
    exact Category.comp_id _
  let s' : StrictNatIso (opposite (F.comp V L)) (opposite H) :=
    (congrArg₂ (fun f g ↦ StrictNatIso f g) ha hb).mp s
  exact ⟨_, changeDiagram c' s'.hom, isUniversal_changeDiagram c' s' h⟩

end ReflectionConstruction

end Restriction

set_option maxHeartbeats 1000000 in
/-- Conditional construction of the enriched reflector and its weighted colimits. -/
theorem reflection_conditional :
    FreeWeightedCompletionSpec.CompatibleLimits.{w,v,i} →
    FreeWeightedCompletionSpec.ExistsCompletion.{w,v,i} →
    FreeWeightedCompletionSpec.RestrictionEquivalence.{w,v,i,v} →
    FreeWeightedCompletionSpec.RightAdjoint.{w,v,i} →
    ContinuousFunctorReflectionSpec.Reflection.{w,v,i} := by
  intro compatible existsCompletion restrictionEquivalence rightAdjoint V _ _ _ D _ Φ ops hsmall hsat hAx hD
  cases ops_unique ops
  let opsD := NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)
  obtain ⟨X⟩ := existsCompletion Φ opsD hsmall
  let := X.limitEnrichment
  have hX : WeightClassSpec.Complete Φ X.LimitCategory := (compatible X hsat).1
  obtain ⟨r, ar, sk, _, _⟩ := rightAdjoint X hsat hD
  have hr : WeightClassSpec.Continuous Φ r := by
    intro J _ U _
    exact EnrichedAdjunction.preservesLimits ar U
  let opsX := NaturalHom.pointwiseOperations (V := V) (D := X.LimitCategory) (C := V)
  have hV : WeightClassSpec.Complete Φ V := by
    intro J _ U _ H
    exact ⟨_, EnrichedTensorCoend.cone U H, EnrichedTensorCoend.isLimit_cone U H⟩
  let := continuousEnrichment (Φ := Φ) opsD
  let := continuousEnrichment (Φ := Φ) opsX
  obtain ⟨e, he, hm, _⟩ := restrictionEquivalence X hsat hV opsD opsX
  let R := restrictContinuous r hr
  let K := (continuousLan r hr hX hAx).1
  let a := (continuousLan r hr hX hAx).2
  let S := inclusionRestrictionIso X.k r hr e he hm sk
  let L := e.inverse.comp V K
  have aL : EnrichedAdjunction L (inclusion (Φ := Φ) opsD) :=
    changeRightAdjunction (composeAdjunction (equivalenceAdjunction e) a) S
  refine ⟨⟨L, ⟨aL⟩, ?_⟩, fun W ↦ reflected_colimits aL W⟩
  refine ⟨X, r, opsX, ⟨ar⟩, e, R, K, he, hm, fun _ ↦ rfl, ?_, ⟨S⟩, ⟨a⟩, ?_⟩
  · intro F G p
    exact heq_of_eq (EnrichedPointwise.restriction_map_π r F.obj G.obj p)
  · intro G
    refine ⟨lan_formula r G.obj.toEnrichedFunctor, ?_⟩
    let eG := componentIso e.unitIso G
    let inc := inclusion (Φ := Φ) opsD
    let α := ((K.comp V inc).forget.mapIso eG).symm
    let β := (ForgetEnrichment.equivFunctor V (EnrichedFunctorCategory V D V)).mapIso α
    exact ⟨⟨β.hom, β.inv, β.hom_inv_id, β.inv_hom_id⟩⟩

end TopicsUA.ContinuousFunctorReflection

universe v8_closure_a94c3ed55ff533c9_u0 v8_closure_a94c3ed55ff533c9_u1 v8_closure_a94c3ed55ff533c9_u2
theorem _root_.«TopicsUA».«ContinuousFunctorReflection».«reflection» : _root_.«TopicsUA».«ContinuousFunctorReflectionSpec».«Reflection».{v8_closure_a94c3ed55ff533c9_u0, v8_closure_a94c3ed55ff533c9_u1, v8_closure_a94c3ed55ff533c9_u2} :=
  @_root_.«TopicsUA».«ContinuousFunctorReflection».«reflection_conditional».{v8_closure_a94c3ed55ff533c9_u0, v8_closure_a94c3ed55ff533c9_u1, v8_closure_a94c3ed55ff533c9_u2} (@_root_.«TopicsUA».«FreeWeightedCompletion».«compatibleLimits».{v8_closure_a94c3ed55ff533c9_u0, v8_closure_a94c3ed55ff533c9_u1, v8_closure_a94c3ed55ff533c9_u2}) (@_root_.«TopicsUA».«FreeWeightedCompletion».«existsCompletion».{v8_closure_a94c3ed55ff533c9_u0, v8_closure_a94c3ed55ff533c9_u1, v8_closure_a94c3ed55ff533c9_u2}) (@_root_.«TopicsUA».«FreeWeightedCompletion».«restrictionEquivalence».{v8_closure_a94c3ed55ff533c9_u0, v8_closure_a94c3ed55ff533c9_u1, v8_closure_a94c3ed55ff533c9_u2, v8_closure_a94c3ed55ff533c9_u1}) (@_root_.«TopicsUA».«FreeWeightedCompletion».«rightAdjoint».{v8_closure_a94c3ed55ff533c9_u0, v8_closure_a94c3ed55ff533c9_u1, v8_closure_a94c3ed55ff533c9_u2})

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedYoneda
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FreeWeightedCompletion
import Mathlib.CategoryTheory.Enriched.HomCongr
import Batteries.Tactic.OpenPrivate

/-! Free weighted limit completion via the small opposite presheaf closure. -/

noncomputable section

namespace TopicsUA.FreeWeightedCompletion

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open FreeWeightedCompletionSpec WeightedLimitsSpec WeightedLimits
open scoped MonoidalClosed
open MonoidalClosed (curry uncurry)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

universe w v i a b

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {A : Type a} [EnrichedCategory V A] {B : Type b} [EnrichedCategory V B]

section Conjugation

local notation "U" => ForgetEnrichment V B

@[reassoc]
private theorem unit_precomp {x y z : U} (f : x ⟶ y) (g : y ⟶ z) :
    eHomEquiv V g ≫ eHomWhiskerRight V f z = eHomEquiv V (f ≫ g) := by
  rw [eHomWhiskerRight, leftUnitor_inv_naturality_assoc, eHomEquiv_comp,
    tensorHom_def']
  simp only [Category.assoc]

@[reassoc]
private theorem unit_postcomp {x y z : U} (f : x ⟶ y) (g : y ⟶ z) :
    eHomEquiv V f ≫ eHomWhiskerLeft V x g = eHomEquiv V (f ≫ g) := by
  rw [eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, eHomEquiv_comp,
    tensorHom_def, unitors_inv_equal]
  simp only [Category.assoc]

private theorem congr_identity {x y : U} (s : x ≅ y) :
    eId V x ≫ (s.eHomCongr V s).hom = eId V y := by
  rw [Iso.eHomCongr_hom, ← eHomEquiv_id, unit_precomp_assoc, unit_postcomp,
    Category.comp_id, s.inv_hom_id, eHomEquiv_id]

private theorem congr_composition {x y z x' y' z' : U}
    (s : x ≅ x') (t : y ≅ y') (u : z ≅ z') :
    eComp V x y z ≫ (s.eHomCongr V u).hom =
      ((s.eHomCongr V t).hom ⊗ₘ (t.eHomCongr V u).hom) ≫ eComp V x' y' z' := by
  simp only [Iso.eHomCongr_hom]
  rw [tensorHom_def_assoc, comp_whiskerRight_assoc, whiskerLeft_comp_assoc,
    ← eComp_eHomWhiskerLeft, eHom_whisker_cancel_assoc, ← eComp_eHomWhiskerRight_assoc]

/-- Replace the objects of an enriched functor by isomorphic objects, conjugating
its maps on hom-objects. -/
private def conjugate (F : EnrichedFunctor V A B) (obj : A → B)
    (s : ∀ x, ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (obj x)) :
    EnrichedFunctor V A B where
  obj := obj
  map x y := F.map x y ≫ ((s x).eHomCongr V (s y)).hom
  map_id x := by
    rw [F.map_id_assoc]
    exact congr_identity (s x)
  map_comp x y z := by
    rw [F.map_comp_assoc]
    have h := congrArg (fun f ↦ (F.map x y ⊗ₘ F.map y z) ≫ f)
      (congr_composition (s x) (s y) (s z))
    simpa only [tensorHom_comp_tensorHom_assoc] using! h

private theorem conjugate_hom_natural (F : EnrichedFunctor V A B) (obj : A → B)
    (s : ∀ x, ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (obj x)) :
    StrictNaturality F (conjugate F obj s) (fun x ↦ ForgetEnrichment.homTo V (s x).hom) := by
  intro x y
  change F.map x y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj x)) (s y).hom =
    (F.map x y ≫ ((s x).eHomCongr V (s y)).hom) ≫
      eHomWhiskerRight V (s x).hom (ForgetEnrichment.of V (obj y))
  rw [Iso.eHomCongr_hom, Category.assoc, Category.assoc, eHom_whisker_exchange,
    ← eHomWhiskerRight_comp_assoc, (s x).hom_inv_id, eHomWhiskerRight_id, Category.id_comp]

private theorem conjugate_inv_natural (F : EnrichedFunctor V A B) (obj : A → B)
    (s : ∀ x, ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (obj x)) :
    StrictNaturality (conjugate F obj s) F (fun x ↦ ForgetEnrichment.homTo V (s x).inv) := by
  intro x y
  change (F.map x y ≫ ((s x).eHomCongr V (s y)).hom) ≫
      eHomWhiskerLeft V (ForgetEnrichment.of V (obj x)) (s y).inv =
    F.map x y ≫ eHomWhiskerRight V (s x).inv (ForgetEnrichment.of V (F.obj y))
  rw [Iso.eHomCongr_hom, Category.assoc, Category.assoc,
    ← eHomWhiskerLeft_comp, (s y).hom_inv_id, eHomWhiskerLeft_id, Category.comp_id]

private def conjugateIso (F : EnrichedFunctor V A B) (obj : A → B)
    (s : ∀ x, ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (obj x)) :
    StrictNatIso F (conjugate F obj s) where
  hom := ⟨_, conjugate_hom_natural F obj s⟩
  inv := ⟨_, conjugate_inv_natural F obj s⟩
  hom_inv_id := by
    ext x
    change (λ_ (𝟙_ V)).inv ≫ (eHomEquiv V (s x).hom ⊗ₘ eHomEquiv V (s x).inv) ≫
      eComp V (ForgetEnrichment.of V (F.obj x)) (ForgetEnrichment.of V (obj x))
        (ForgetEnrichment.of V (F.obj x)) = eId V (ForgetEnrichment.of V (F.obj x))
    rw [← eHomEquiv_comp, (s x).hom_inv_id, eHomEquiv_id]
  inv_hom_id := by
    ext x
    change (λ_ (𝟙_ V)).inv ≫ (eHomEquiv V (s x).inv ⊗ₘ eHomEquiv V (s x).hom) ≫
      eComp V (ForgetEnrichment.of V (obj x)) (ForgetEnrichment.of V (F.obj x))
        (ForgetEnrichment.of V (obj x)) = eId V (ForgetEnrichment.of V (obj x))
    rw [← eHomEquiv_comp, (s x).inv_hom_id, eHomEquiv_id]

/-- An enriched natural isomorphism induces isomorphisms in the underlying category. -/
private def isoApp {F G : EnrichedFunctor V A B} (s : StrictNatIso F G) (x : A) :
    ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (G.obj x) where
  hom := ForgetEnrichment.homOf V (s.hom.app x)
  inv := ForgetEnrichment.homOf V (s.inv.app x)
  hom_inv_id := by
    have h := congrArg (fun a : StrictNatTrans F F ↦ a.app x) s.hom_inv_id
    rw [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app] at h
    rw [← ForgetEnrichment.homOf_comp, h, ForgetEnrichment.homOf_eId]
  inv_hom_id := by
    have h := congrArg (fun a : StrictNatTrans G G ↦ a.app x) s.inv_hom_id
    rw [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app] at h
    rw [← ForgetEnrichment.homOf_comp, h, ForgetEnrichment.homOf_eId]

private theorem isoApp_conjugates {F G : EnrichedFunctor V A B} (s : StrictNatIso F G) (x y : A) :
    F.map x y ≫ ((isoApp s x).eHomCongr V (isoApp s y)).hom = G.map x y := by
  let a := isoApp s x
  let b := isoApp s y
  have h := s.hom.naturality_hom x y
  change F.map x y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj x)) b.hom =
    G.map x y ≫ eHomWhiskerRight V a.hom (ForgetEnrichment.of V (G.obj y)) at h
  change F.map x y ≫ (a.eHomCongr V b).hom = G.map x y
  rw [Iso.eHomCongr_hom, ← eHom_whisker_exchange, ← Category.assoc, h, Category.assoc,
    ← eHomWhiskerRight_comp, a.inv_hom_id, eHomWhiskerRight_id]
  exact Category.comp_id _

private def strictIsoOfIsoComponents {F G : EnrichedFunctor V A B} (α : StrictNatTrans F G)
    (s : ∀ x, ForgetEnrichment.of V (F.obj x) ≅ ForgetEnrichment.of V (G.obj x))
    (hs : ∀ x, ForgetEnrichment.homTo V (s x).hom = α.app x) :
    StrictNatIso F G where
  hom := α
  inv := { app x := ForgetEnrichment.homTo V (s x).inv
           naturality := by
             intro x y
             have hn := α.naturality_hom x y
             rw [← hs x, ← hs y] at hn
             change F.map x y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj x)) (s y).hom =
               G.map x y ≫ eHomWhiskerRight V (s x).hom (ForgetEnrichment.of V (G.obj y)) at hn
             change G.map x y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (G.obj x)) (s y).inv =
               F.map x y ≫ eHomWhiskerRight V (s x).inv (ForgetEnrichment.of V (F.obj y))
             have h := congrArg (fun f ↦ f ≫
               eHomWhiskerRight V (s x).inv (ForgetEnrichment.of V (G.obj y)) ≫
               eHomWhiskerLeft V (ForgetEnrichment.of V (G.obj x)) (s y).inv) hn
             simp only [Category.assoc] at h
             rw [← eHomWhiskerRight_comp_assoc, (s x).inv_hom_id, eHomWhiskerRight_id,
               Category.id_comp] at h
             rw [eHom_whisker_exchange_assoc, ← eHomWhiskerLeft_comp, (s y).hom_inv_id] at h
             change F.map x y ≫ eHomWhiskerRight V (s x).inv (ForgetEnrichment.of V (F.obj y)) ≫
               eHomWhiskerLeft V (ForgetEnrichment.of V (G.obj x))
                 (𝟙 (ForgetEnrichment.of V (F.obj y))) = _ at h
             rw [eHomWhiskerLeft_id, Category.comp_id] at h
             exact h.symm }
  hom_inv_id := by
    ext x
    rw [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app, ← hs x]
    change (λ_ (𝟙_ V)).inv ≫ (eHomEquiv V (s x).hom ⊗ₘ eHomEquiv V (s x).inv) ≫
      eComp V (ForgetEnrichment.of V (F.obj x)) (ForgetEnrichment.of V (G.obj x))
        (ForgetEnrichment.of V (F.obj x)) = eId V (ForgetEnrichment.of V (F.obj x))
    rw [← eHomEquiv_comp, (s x).hom_inv_id, eHomEquiv_id]
  inv_hom_id := by
    ext x
    rw [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app, ← hs x]
    change (λ_ (𝟙_ V)).inv ≫ (eHomEquiv V (s x).inv ⊗ₘ eHomEquiv V (s x).hom) ≫
      eComp V (ForgetEnrichment.of V (G.obj x)) (ForgetEnrichment.of V (F.obj x))
        (ForgetEnrichment.of V (G.obj x)) = eId V (ForgetEnrichment.of V (G.obj x))
    rw [← eHomEquiv_comp, (s x).inv_hom_id, eHomEquiv_id]

private theorem unit_postcomp_eq {F : EnrichedFunctor V A B} {G : EnrichedFunctor V B A}
    (a : EnrichedAdjunction F G) (x y : A) :
    enrichedPostcomp x (a.unitApp y) = F.map x y ≫ (a.homIso x (F.obj y)).hom := by
  change (ρ_ (x ⟶[V] y)).inv ≫ _ ◁ (eId V (F.obj y) ≫ (a.homIso y (F.obj y)).hom) ≫
    eComp V x y (G.obj (F.obj y)) = _
  calc
    _ = (ρ_ (x ⟶[V] y)).inv ≫ (𝟙 (x ⟶[V] y) ⊗ₘ eId V (F.obj y)) ≫
        ((x ⟶[V] y) ◁ (a.homIso y (F.obj y)).hom) ≫ eComp V x y (G.obj (F.obj y)) := by
      rw [id_tensorHom, whiskerLeft_comp_assoc]
    _ = _ := by
      rw [← a.naturality_left, tensorHom_comp_whiskerRight_assoc, Category.id_comp,
        tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id_assoc]

private def unitComponentIso {F : EnrichedFunctor V A B} {G : EnrichedFunctor V B A}
    (a : EnrichedAdjunction F G) (hF : EnrichedFullyFaithful F) (y : A) :
    ForgetEnrichment.of V y ≅ ForgetEnrichment.of V (G.obj (F.obj y)) := by
  letI (x y : A) : IsIso (enrichedPostcomp x (a.unitApp y)) := by
    rw [unit_postcomp_eq]
    letI := hF x y
    infer_instance
  let z := G.obj (F.obj y)
  let f := ForgetEnrichment.homOf V (a.unitApp y)
  let g := ForgetEnrichment.homOf V (eId V z ≫ inv (enrichedPostcomp z (a.unitApp y)))
  have hg : g ≫ f = 𝟙 (ForgetEnrichment.of V z) := by
    apply (eHomEquiv V).injective
    rw [eHomEquiv_id]
    rw [← unit_postcomp, show eHomEquiv V g =
      eId V z ≫ inv (enrichedPostcomp z (a.unitApp y)) from rfl]
    change (eId V z ≫ inv (enrichedPostcomp z (a.unitApp y))) ≫
      enrichedPostcomp z (a.unitApp y) = eId V z
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hf : f ≫ g = 𝟙 (ForgetEnrichment.of V y) := by
    apply (eHomEquiv V).injective
    apply (cancel_mono (enrichedPostcomp y (a.unitApp y))).1
    change eHomEquiv V (f ≫ g) ≫ eHomWhiskerLeft V (ForgetEnrichment.of V y) f =
      eHomEquiv V (𝟙 (ForgetEnrichment.of V y)) ≫ eHomWhiskerLeft V (ForgetEnrichment.of V y) f
    rw [unit_postcomp, unit_postcomp, Category.assoc, hg, Category.comp_id, Category.id_comp]
  exact ⟨f, g, hf, hg⟩

private def unitIsoOfFullyFaithful {F : EnrichedFunctor V A B} {G : EnrichedFunctor V B A}
    (a : EnrichedAdjunction F G) (hF : EnrichedFullyFaithful F) :
    StrictNatIso (EnrichedFunctor.id V A) (F.comp V G) :=
  strictIsoOfIsoComponents a.unit (unitComponentIso a hF) (fun _ ↦ rfl)

private theorem isIso_whiskerRight {x y : U} (s : x ≅ y) (z : U) :
    IsIso (eHomWhiskerRight V s.hom z) := by
  refine ⟨⟨eHomWhiskerRight V s.inv z, ?_, ?_⟩⟩
  · rw [← eHomWhiskerRight_comp, s.inv_hom_id, eHomWhiskerRight_id]
  · rw [← eHomWhiskerRight_comp, s.hom_inv_id, eHomWhiskerRight_id]

end Conjugation

section Opposites

variable [SymmetricCategory V]

@[reassoc]
private theorem double_op_comp (x y z : B) :
    eComp V (Opposite.op (Opposite.op x) : Bᵒᵖᵒᵖ)
      (Opposite.op (Opposite.op y)) (Opposite.op (Opposite.op z)) = eComp V x y z := by
  simp only [eComp_op_eq]
  change (β_ (x ⟶[V] y) (y ⟶[V] z)).hom ≫
    (β_ (y ⟶[V] z) (x ⟶[V] y)).hom ≫ _ = _
  rw [SymmetricCategory.symmetry_assoc]

private theorem opposite_postcomp (x y z : B) (f : 𝟙_ V ⟶ x ⟶[V] y) :
    enrichedPostcomp (D := Bᵒᵖ) (Opposite.op z) (Y := Opposite.op y) (Z := Opposite.op x) f =
      enrichedPrecomp f z := by
  change (ρ_ (y ⟶[V] z)).inv ≫ (y ⟶[V] z) ◁ f ≫
      (β_ (y ⟶[V] z) (x ⟶[V] y)).hom ≫ eComp V x y z =
    (λ_ (y ⟶[V] z)).inv ≫ f ▷ (y ⟶[V] z) ≫ eComp V x y z
  simp only [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc]

private theorem opposite_precomp (x y z : B) (f : 𝟙_ V ⟶ x ⟶[V] y) :
    enrichedPrecomp (D := Bᵒᵖ) (X := Opposite.op y) (Y := Opposite.op x) f (Opposite.op z) =
      enrichedPostcomp z f := by
  change (λ_ (z ⟶[V] x)).inv ≫ f ▷ (z ⟶[V] x) ≫
      (β_ (x ⟶[V] y) (z ⟶[V] x)).hom ≫ eComp V z x y =
    (ρ_ (z ⟶[V] x)).inv ≫ (z ⟶[V] x) ◁ f ≫ eComp V z x y
  simp only [braiding_naturality_left_assoc, braiding_tensorUnit_left, Category.assoc,
    Iso.inv_hom_id_assoc]

private def oppositeNatTrans {F G : EnrichedFunctor V A B} (α : StrictNatTrans F G) :
    StrictNatTrans (opposite G) (opposite F) where
  app x := α.app x.unop
  naturality x y := by
    change G.map y.unop x.unop ≫ enrichedPostcomp (D := Bᵒᵖ)
        (Opposite.op (G.obj x.unop)) (α.app y.unop) =
      F.map y.unop x.unop ≫ enrichedPrecomp (D := Bᵒᵖ)
        (α.app x.unop) (Opposite.op (F.obj y.unop))
    rw [opposite_postcomp, opposite_precomp]
    exact (α.naturality_hom y.unop x.unop).symm

private theorem tensor_unit_braiding :
    (λ_ (𝟙_ V)).inv ≫ (β_ (𝟙_ V) (𝟙_ V)).hom = (λ_ (𝟙_ V)).inv := by
  rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
  exact (unitors_inv_equal (C := V)).symm

private theorem oppositeNatTrans_comp {F G H : EnrichedFunctor V A B}
    (α : StrictNatTrans F G) (β : StrictNatTrans G H) (x : Aᵒᵖ) :
    (EnrichedBasicsSpec.comp (oppositeNatTrans β) (oppositeNatTrans α)).app x =
      (EnrichedBasicsSpec.comp α β).app x.unop := by
  simp only [EnrichedBasicsSpec.comp_app]
  change (λ_ (𝟙_ V)).inv ≫ (β.app x.unop ⊗ₘ α.app x.unop) ≫ eComp V
      (Opposite.op (H.obj x.unop)) (Opposite.op (G.obj x.unop)) (Opposite.op (F.obj x.unop)) = _
  rw [tensorHom_eComp_op_eq, ← Category.assoc (λ_ (𝟙_ V)).inv, tensor_unit_braiding]

private def oppositeNatIso {F G : EnrichedFunctor V A B} (α : StrictNatIso F G) :
    StrictNatIso (opposite G) (opposite F) where
  hom := oppositeNatTrans α.hom
  inv := oppositeNatTrans α.inv
  hom_inv_id := by
    ext x
    rw [oppositeNatTrans_comp, α.inv_hom_id]
    rfl
  inv_hom_id := by
    ext x
    rw [oppositeNatTrans_comp, α.hom_inv_id]
    rfl

end Opposites

section Yoneda

variable [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D]

open EnrichedNaturalHomSpec (homObj proj)
open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private covariantYoneda from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
open private extension_natural from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedYoneda

private theorem covariantYoneda_inv_proj (x : D) (F : EnrichedFunctor V D V) (z : D) :
    (covariantYoneda x F).inv ≫ proj (homFrom x) F z =
      curry ((β_ (x ⟶[V] z) (F.obj x)).hom ≫ uncurry (F.map x z)) :=
  NaturalHom.lift_π _ (extension_natural F x) z

private theorem covariantYoneda_map_proj (x y : Dᵒᵖ) (z : D) :
    (covariantYoneda x.unop (homFrom y.unop)).inv ≫ proj (homFrom x.unop) (homFrom y.unop) z =
      curry (eComp V (Opposite.op z) x y) := by
  rw [covariantYoneda_inv_proj, eComp_op_eq, MonoidalClosed.uncurry_curry]

private def covariantEmbedding : EnrichedFunctor V Dᵒᵖ (EnrichedFunctorCategory V D V) where
  obj x := StrictEnrichedFunctor.of (homFrom x.unop)
  map x y := (covariantYoneda x.unop (homFrom y.unop)).inv
  map_id x := by
    apply NaturalHom.hom_ext
    intro z
    simp only [Category.assoc, EnrichedPointwise.eId_π]
    change eId V x ≫ (covariantYoneda x.unop (homFrom x.unop)).inv ≫
      proj (homFrom x.unop) (homFrom x.unop) z = _
    rw [covariantYoneda_map_proj x x z]
    exact (homFrom (V := V) (Opposite.op z)).map_id x
  map_comp x y t := by
    apply NaturalHom.hom_ext
    intro z
    simp only [Category.assoc, EnrichedPointwise.eComp_π, tensorHom_comp_tensorHom_assoc]
    change eComp V x y t ≫ ((covariantYoneda x.unop (homFrom t.unop)).inv ≫
      proj (homFrom x.unop) (homFrom t.unop) z) =
      (((covariantYoneda x.unop (homFrom y.unop)).inv ≫ proj (homFrom x.unop) (homFrom y.unop) z) ⊗ₘ
        ((covariantYoneda y.unop (homFrom t.unop)).inv ≫ proj (homFrom y.unop) (homFrom t.unop) z)) ≫ _
    rw [covariantYoneda_map_proj x t z, covariantYoneda_map_proj x y z,
      covariantYoneda_map_proj y t z]
    exact (homFrom (V := V) (Opposite.op z)).map_comp x y t

private theorem isCovariantEmbedding :
    IsCovariantYoneda (V := V) NaturalHom.pointwiseOperations (covariantEmbedding (D := D)) :=
  ⟨fun _ ↦ rfl, fun x y z ↦ heq_of_eq (covariantYoneda_map_proj x y z)⟩

private def underlyingIso {F G : EnrichedFunctorCategory V D V} (e : F ≅ G) :
    ForgetEnrichment.of V F ≅ ForgetEnrichment.of V G where
  hom := ForgetEnrichment.homOf V (eHomEquiv V e.hom)
  inv := ForgetEnrichment.homOf V (eHomEquiv V e.inv)
  hom_inv_id := by
    rw [← ForgetEnrichment.homOf_comp, ← eHomEquiv_comp, e.hom_inv_id,
      eHomEquiv_id, ForgetEnrichment.homOf_eId]
  inv_hom_id := by
    rw [← ForgetEnrichment.homOf_comp, ← eHomEquiv_comp, e.inv_hom_id,
      eHomEquiv_id, ForgetEnrichment.homOf_eId]

private def liftToPresentation {Φ : WeightClass.{w,v,i} V}
    (P : SmallPresentation Φ D) (Y : EnrichedFunctor V Dᵒᵖ (EnrichedFunctorCategory V D V))
    (s : Dᵒᵖ → P.Carrier)
    (e : ∀ x, ForgetEnrichment.of V (Y.obj x) ≅ ForgetEnrichment.of V (P.rep (s x))) :
    letI := P.enrichment NaturalHom.pointwiseOperations
    EnrichedFunctor V Dᵒᵖ P.Carrier := by
  letI := P.enrichment NaturalHom.pointwiseOperations
  let Y' := conjugate Y (P.rep ∘ s) e
  exact { obj := s, map := Y'.map, map_id := Y'.map_id, map_comp := Y'.map_comp }

private theorem liftToPresentation_comp {Φ : WeightClass.{w,v,i} V}
    (P : SmallPresentation Φ D) (Y : EnrichedFunctor V Dᵒᵖ (EnrichedFunctorCategory V D V))
    (s : Dᵒᵖ → P.Carrier)
    (e : ∀ x, ForgetEnrichment.of V (Y.obj x) ≅ ForgetEnrichment.of V (P.rep (s x))) :
    letI := P.enrichment NaturalHom.pointwiseOperations
    (liftToPresentation P Y s e).comp V (P.inclusion NaturalHom.pointwiseOperations) =
      conjugate Y (P.rep ∘ s) e := by
  letI := P.enrichment NaturalHom.pointwiseOperations
  refine EnrichedFunctor.ext V (F := (liftToPresentation P Y s e).comp V
    (P.inclusion NaturalHom.pointwiseOperations)) (G := conjugate Y (P.rep ∘ s) e)
    (fun _ ↦ rfl) ?_
  intro x y
  change ((conjugate Y (P.rep ∘ s) e).map x y ≫ 𝟙 _) ≫ eqToHom _ =
    (conjugate Y (P.rep ∘ s) e).map x y
  simp only [eqToHom_refl, Category.comp_id]

/-- A chosen small family of representatives gives the small Yoneda inclusion. -/
theorem existsCompletion : ExistsCompletion.{w,v,i} := by
  intro V _ _ _ D _ Φ ops hsmall
  cases ops_unique ops
  obtain ⟨S, rep, hm, hc⟩ := hsmall D
  let P : SmallPresentation Φ D := ⟨S, rep, hm, hc⟩
  let Y := covariantEmbedding (V := V) (D := D)
  have hY (x : Dᵒᵖ) : WeightClassSpec.Saturation Φ D (Y.obj x).toEnrichedFunctor :=
    ⟨NaturalHom.pointwiseOperations, WeightClassSpec.Closure.representable x.unop⟩
  have hp (x : Dᵒᵖ) : ∃ s : P.Carrier, Nonempty (P.rep s ≅ Y.obj x) := P.covers _ (hY x)
  let s (x : Dᵒᵖ) := (hp x).choose
  let e (x : Dᵒᵖ) := underlyingIso (Nonempty.some (hp x).choose_spec).symm
  refine ⟨⟨P, Y, isCovariantEmbedding, liftToPresentation P Y s e, ?_⟩⟩
  rw [liftToPresentation_comp]
  let iso := conjugateIso Y (P.rep ∘ s) e
  exact ⟨iso.inv, iso.hom, iso.inv_hom_id, iso.hom_inv_id⟩

private theorem natural_hom_transport {P Q P' Q' : EnrichedFunctor V D V}
    {Z : V} (hP : P = P') (hQ : Q = Q') (f : Z ⟶ homObj P Q) (g : Z ⟶ homObj P' Q')
    (h : ∀ z, HEq (f ≫ proj P Q z) (g ≫ proj P' Q' z)) :
    f ≫ eqToHom (by rw [hP, hQ]) = g := by
  subst P'
  subst Q'
  rw [eqToHom_refl, Category.comp_id]
  exact NaturalHom.hom_ext fun z ↦ eq_of_heq (h z)

private theorem yoneda_unique {Y : EnrichedFunctor V Dᵒᵖ (EnrichedFunctorCategory V D V)}
    (h : IsCovariantYoneda NaturalHom.pointwiseOperations Y) : Y = covariantEmbedding := by
  have hobj (x : Dᵒᵖ) : Y.obj x = covariantEmbedding.obj x := h.1 x
  refine EnrichedFunctor.ext V hobj ?_
  intro x y
  exact natural_hom_transport (h.1 x) (h.1 y) (Y.map x y) (covariantEmbedding.map x y)
    (fun z ↦ (h.2 x y z).trans (isCovariantEmbedding.2 x y z).symm)

end Yoneda

section Completeness

variable [EnrichedBase.{w,v,i} V]
  {D J : Type i} [EnrichedCategory V D] [EnrichedCategory V J]
  {Φ : WeightClass.{w,v,i} V}

open private contractIndex contractFamily contractFamily_universal unDoubleTarget
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private theorem ambientColimit (W : EnrichedFunctor V J V)
    (T : EnrichedFunctor V J (EnrichedFunctorCategory V D V)ᵒᵖ) :
    ∃ (p : EnrichedFunctorCategory V D V) (c : SectionCone W T p), IsUniversal c := by
  let H := unDoubleTarget (opposite T)
  let U := WeightClassSpec.liftWeight W
  have hT : contractIndex (opposite H) = T := by
    refine EnrichedFunctor.ext V (F := contractIndex (opposite H)) (G := T) (fun _ ↦ rfl) ?_
    intro a b
    change T.map a b ≫ eqToHom _ = T.map a b
    simp only [eqToHom_refl, Category.comp_id]
  rw [← hT]
  exact ⟨_, contractFamily (EnrichedPointwise.pointwiseCocone U H),
    contractFamily_universal _ (EnrichedPointwise.isColimit_pointwiseCocone U H)⟩

variable (P : SmallPresentation Φ D)

local notation "ops" => (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V))

local instance : EnrichedCategory V P.Carrier := P.enrichment ops

private def ambientDiagram (T : EnrichedFunctor V J P.Carrierᵒᵖ) :
    EnrichedFunctor V J (EnrichedFunctorCategory V D V)ᵒᵖ where
  obj j := Opposite.op (P.rep (T.obj j).unop)
  map := T.map
  map_id := T.map_id
  map_comp := T.map_comp

private theorem ambientRepresentative (W : EnrichedFunctor V J V) (hW : Φ J W)
    (T : EnrichedFunctor V J P.Carrierᵒᵖ) :
    ∃ (p : P.Carrier) (c : SectionCone W (ambientDiagram P T) (P.rep p)), IsUniversal c := by
  let T' := ambientDiagram P T
  obtain ⟨q, cq, hq⟩ := ambientColimit W T'
  have hmem : WeightClassSpec.Saturation Φ D q.toEnrichedFunctor :=
    ⟨ops, .colimit W hW T' (fun j ↦ (WeightClass.mem_saturation_iff Φ _).1
      (P.mem (T.obj j).unop)) cq hq⟩
  obtain ⟨p, ⟨e⟩⟩ := P.covers q hmem
  exact ⟨p, changeVertex cq (underlyingIso e).inv,
    isUniversal_changeVertex cq (underlyingIso e).symm hq⟩

private theorem presentationCocomplete :
    WeightClassSpec.Cocomplete Φ P.Carrier := by
  intro I _ W hW T
  obtain ⟨p, c, hc⟩ := ambientRepresentative P W hW T
  exact ⟨p, c, fun y ↦ hc (P.rep y)⟩

private theorem double_sections {S : Type*} [EnrichedCategory V S]
    (T : EnrichedFunctor V J Sᵒᵖ) (p : S) :
    sections (K := Sᵒᵖᵒᵖ) (doubleOpposite T) (Opposite.op (Opposite.op p)) = sections T p := by
  refine EnrichedFunctor.ext V (F := sections (doubleOpposite T) (Opposite.op (Opposite.op p)))
    (G := sections T p) (fun _ ↦ rfl) ?_
  intro a b
  change (T.map a b ≫ curry (eComp V
    (Opposite.op (Opposite.op (Opposite.op p)) : Sᵒᵖᵒᵖᵒᵖ)
    (Opposite.op (Opposite.op (T.obj a))) (Opposite.op (Opposite.op (T.obj b))))) ≫ eqToHom _ =
      T.map a b ≫ curry (eComp V (Opposite.op p) (T.obj a) (T.obj b))
  simp only [double_op_comp, eqToHom_refl, Category.comp_id]

private def transportTrans {W F G : EnrichedFunctor V J V}
    (h : F = G) (c : StrictNatTrans W F) : StrictNatTrans W G := h ▸ c

private theorem transportTrans_app {W F G : EnrichedFunctor V J V}
    (h : F = G) (c : StrictNatTrans W F) (j : J) :
    HEq ((transportTrans h c).app j) (c.app j) := by
  cases h
  rfl

private theorem transport_proj {W F G : EnrichedFunctor V J V} {Z : V}
    (h : F = G) (f : Z ⟶ EnrichedNaturalHomSpec.homObj W F) (j : J) :
    HEq ((f ≫ eqToHom (congrArg (EnrichedNaturalHomSpec.homObj W) h)) ≫
      EnrichedNaturalHomSpec.proj W G j) (f ≫ EnrichedNaturalHomSpec.proj W F j) := by
  cases h
  simp only [eqToHom_refl, Category.comp_id, heq_eq_eq]

private theorem colimitToLimitWithLegs {S : Type*} [EnrichedCategory V S]
    {T : EnrichedFunctor V J Sᵒᵖ} {W : EnrichedFunctor V J V} {p : S}
    (c : SectionCone W T p) (hc : IsUniversal c) :
    ∃ d : Cone W T (Opposite.op p), IsLimit d ∧ ∀ j, leg d j = leg c j := by
  let d : Cone W T (Opposite.op p) := transportTrans (double_sections T p).symm c
  have hd (j : J) : leg d j = leg c j := by
    exact congrArg MonoidalClosed.uncurry' (eq_of_heq (transportTrans_app _ c j))
  refine ⟨d, ?_, hd⟩
  rintro ⟨⟨y⟩⟩
  obtain ⟨f, hf, hi⟩ := hc y
  let h := (double_sections T y).symm
  let f' := f ≫ eqToHom (congrArg (EnrichedNaturalHomSpec.homObj W) h)
  refine ⟨f', ?_, inferInstance⟩
  intro j
  have hproj := eq_of_heq (transport_proj h f j)
  change f' ≫ EnrichedNaturalHomSpec.proj W _ j = _
  rw [hproj, hf j]
  change curry (leg c j ▷ _ ≫ eComp V (T.obj j).unop p y) =
    curry (leg d j ▷ _ ≫ eComp V (Opposite.op (T.obj j))
      (Opposite.op (Opposite.op p)) (Opposite.op (Opposite.op y)))
  rw [hd j, double_op_comp]
  rfl

private theorem presentationComplete :
    WeightClassSpec.Complete Φ P.Carrierᵒᵖ := by
  intro I _ W hW T
  obtain ⟨p, c, hc⟩ := presentationCocomplete P W hW T
  obtain ⟨d, hd, _⟩ := colimitToLimitWithLegs c hc
  exact ⟨Opposite.op p, d, hd⟩

open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open EnrichedNaturalHomSpec (proj)

private theorem restriction_double_isIso (F G : EnrichedFunctorCategory V Dᵒᵖᵒᵖ V) :
    IsIso ((EnrichedPointwise.restriction
      (doubleOpposite (EnrichedFunctor.id V D))).map F G) := by
  let R := EnrichedPointwise.restriction (K := V) (doubleOpposite (EnrichedFunctor.id V D))
  let F' := (R.obj F).toEnrichedFunctor
  let G' := (R.obj G).toEnrichedFunctor
  let a (d : Dᵒᵖᵒᵖ) := NaturalHom.π F' G' d.unop.unop
  have ha : EnrichedNaturalHomSpec.IsNatural F.toEnrichedFunctor G.toEnrichedFunctor a := by
    intro d e
    obtain ⟨⟨d⟩⟩ := d
    obtain ⟨⟨e⟩⟩ := e
    have h := NaturalHom.naturality F' G' d e
    let d' : Dᵒᵖᵒᵖ := Opposite.op (Opposite.op d)
    let e' : Dᵒᵖᵒᵖ := Opposite.op (Opposite.op e)
    change (β_ _ (d ⟶[V] e)).hom ≫
        ((𝟙 _ ≫ F.toEnrichedFunctor.map d' e') ⊗ₘ a e') ≫ eComp V _ _ _ =
      (a d' ⊗ₘ (𝟙 _ ≫ G.toEnrichedFunctor.map d' e')) ≫ eComp V _ _ _ at h
    rw [Category.id_comp, Category.id_comp] at h
    exact h
  let g := NaturalHom.lift a ha
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply NaturalHom.hom_ext
    rintro ⟨⟨d⟩⟩
    simp only [Category.assoc, g, NaturalHom.lift_π, a, Category.id_comp]
    exact EnrichedPointwise.restriction_map_π _ F G d
  · apply NaturalHom.hom_ext
    intro d
    have hr := EnrichedPointwise.restriction_map_π
      (doubleOpposite (EnrichedFunctor.id V D)) F G d
    change (g ≫ R.map F G) ≫ NaturalHom.π F' G' d = _
    rw [Category.assoc, hr, Category.id_comp]
    exact NaturalHom.lift_π a ha (Opposite.op (Opposite.op d))

private theorem ambientDensity
    (Y : EnrichedFunctor V Dᵒᵖ (EnrichedFunctorCategory V D V))
    (hY : IsCovariantYoneda ops Y) (W : EnrichedFunctorCategory V D V) :
    ∃ c : SectionCone W.toEnrichedFunctor (contractIndex (opposite Y)) W,
      IsUniversal c ∧ ∀ d, IsIso (leg c d) := by
  let S := doubleOpposite (EnrichedFunctor.id V D)
  let R := EnrichedPointwise.restriction (K := V) S
  let Y₀ := EnrichedYoneda.embedding (V := V) (A := Dᵒᵖ)
  let U := WeightClassSpec.liftWeight W.toEnrichedFunctor
  let U' := StrictEnrichedFunctor.of U
  have hobj (x : Dᵒᵖ) :
      ((Y₀.comp V R).obj x).toEnrichedFunctor = homFrom x.unop := by
    refine EnrichedFunctor.ext V (F := ((Y₀.comp V R).obj x).toEnrichedFunctor)
      (G := homFrom x.unop) (fun _ ↦ rfl) ?_
    intro a b
    change ((𝟙 _ ≫ _) ≫ eqToHom _) = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change curry (eComp V (Opposite.op x : Dᵒᵖᵒᵖ)
      (Opposite.op (Opposite.op a)) (Opposite.op (Opposite.op b))) = curry (eComp V x.unop a b)
    exact congrArg MonoidalClosed.curry (double_op_comp x.unop a b)
  have hYe : Y₀.comp V R = Y := by
    apply (yoneda_unique ?_).trans (yoneda_unique hY).symm
    refine ⟨hobj, fun x y z ↦ ?_⟩
    apply heq_of_eq
    change (Y₀.map x y ≫ R.map (Y₀.obj x) (Y₀.obj y)) ≫
      proj (R.obj (Y₀.obj x)).toEnrichedFunctor (R.obj (Y₀.obj y)).toEnrichedFunctor z = _
    have hr : R.map (Y₀.obj x) (Y₀.obj y) ≫
        proj (R.obj (Y₀.obj x)).toEnrichedFunctor (R.obj (Y₀.obj y)).toEnrichedFunctor z =
        proj (Y₀.obj x).toEnrichedFunctor (Y₀.obj y).toEnrichedFunctor (S.obj z) :=
      EnrichedPointwise.restriction_map_π S (Y₀.obj x) (Y₀.obj y) z
    rw [Category.assoc]
    exact (congrArg (Y₀.map x y ≫ ·) hr).trans
      (EnrichedYoneda.embedding_map_π x y (Opposite.op z))
  have hW : R.obj U' = W := by
    change (S.comp V U) = W.toEnrichedFunctor
    refine EnrichedFunctor.ext V (F := S.comp V U) (G := W.toEnrichedFunctor) (fun _ ↦ rfl) ?_
    intro a b
    change (𝟙 _ ≫ W.toEnrichedFunctor.map a b) ≫ eqToHom _ = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain ⟨q, hq, hqLeg⟩ := EnrichedPointwise.restriction_preservesColimit S Y₀ U U'
    (EnrichedYoneda.densityCocone U') (EnrichedYoneda.isColimit_densityCocone U')
  have h := contractFamily_universal q hq
  have hU : contractIndex U = W.toEnrichedFunctor := rfl
  have ec : ∃ c : SectionCone (contractIndex U) (contractIndex (opposite (Y₀.comp V R))) (R.obj U'),
      IsUniversal c ∧ ∀ d, IsIso (leg c d) := by
    refine ⟨contractFamily q, h, fun d ↦ ?_⟩
    let d' : Dᵒᵖᵒᵖ := Opposite.op (Opposite.op d)
    have hleg : leg (contractFamily q) d = leg q d' := ofLegs_leg _ _
    rw [hleg, hqLeg d']
    have hi : IsIso (leg (EnrichedYoneda.densityCocone U') d') := by
      rw [EnrichedYoneda.densityCocone_leg]
      exact (EnrichedYoneda.evaluation (Opposite.op d) U).isIso_inv
    letI := restriction_double_isIso (Y₀.obj (Opposite.op d)) U'
    infer_instance
  rwa [hU, hYe, hW] at ec

private def contractIso {C : Type*} [EnrichedCategory V C]
    {F G : EnrichedFunctor V Dᵒᵖᵒᵖ C} (e : StrictNatIso F G) :
    StrictNatIso (contractIndex F) (contractIndex G) where
  hom := ⟨fun x ↦ e.hom.app (Opposite.op (Opposite.op x)),
    fun x y ↦ e.hom.naturality_hom (Opposite.op (Opposite.op x)) (Opposite.op (Opposite.op y))⟩
  inv := ⟨fun x ↦ e.inv.app (Opposite.op (Opposite.op x)),
    fun x y ↦ e.inv.naturality_hom (Opposite.op (Opposite.op x)) (Opposite.op (Opposite.op y))⟩
  hom_inv_id := by
    ext x
    exact congrArg (fun a : StrictNatTrans F F ↦ a.app (Opposite.op (Opposite.op x))) e.hom_inv_id
  inv_hom_id := by
    ext x
    exact congrArg (fun a : StrictNatTrans G G ↦ a.app (Opposite.op (Opposite.op x))) e.inv_hom_id

variable (X : Completion Φ D (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)))
open private covariantYoneda from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private theorem embeddingFF : ∀ a b, letI := X.limitEnrichment; IsIso (X.k.map a b) := by
  intro a b
  letI := X.presentation.enrichment ops
  let u : Dᵒᵖ := Opposite.op b
  let v : Dᵒᵖ := Opposite.op a
  have hy : IsIso (X.yoneda.map u v) := by
    have hY := yoneda_unique (V := V) (D := D) (Y := X.yoneda) X.isYoneda
    exact hY.symm ▸ (covariantYoneda u.unop (homFrom v.unop)).isIso_inv
  let L := X.liftYoneda.comp V (X.presentation.inclusion ops)
  let e := X.factorization
  have he := isoApp_conjugates e u v
  have hcomp : IsIso (L.map u v ≫ ((isoApp e u).eHomCongr V (isoApp e v)).hom) := by
    rw [he]
    exact hy
  have hl : IsIso (L.map u v) :=
    IsIso.of_isIso_comp_right (L.map u v) ((isoApp e u).eHomCongr V (isoApp e v)).hom
  change IsIso (X.liftYoneda.map u v)
  change IsIso (X.liftYoneda.map u v ≫ 𝟙 _) at hl
  simpa only [Category.comp_id] using hl

private theorem presentationDensity (p : X.presentation.Carrier) :
    letI := X.limitEnrichment
    ∃ c : Cone (X.presentation.rep p).toEnrichedFunctor X.k (Opposite.op p),
      IsLimit c ∧ ∀ d, IsIso (leg c d) := by
  letI := X.presentation.enrichment ops
  letI := X.limitEnrichment
  let L := X.liftYoneda.comp V (X.presentation.inclusion ops)
  let W := X.presentation.rep p
  obtain ⟨c, hc, hcLeg⟩ := ambientDensity (V := V) (D := D) X.yoneda X.isYoneda W
  let iso := contractIso (oppositeNatIso X.factorization)
  let q := changeDiagram c iso.hom
  have hq := isUniversal_changeDiagram c iso hc
  have hL : contractIndex (opposite L) = ambientDiagram X.presentation X.k := by
    refine EnrichedFunctor.ext V (F := contractIndex (opposite L))
      (G := ambientDiagram X.presentation X.k) (fun _ ↦ rfl) ?_
    intro x y
    change (X.k.map x y ≫ 𝟙 _) ≫ eqToHom _ = X.k.map x y
    simp only [eqToHom_refl, Category.comp_id]
  have hqLeg (d : D) : IsIso (leg q d) := by
    letI := hcLeg d
    rw [changeDiagram_leg]
    let e := ((forgetEnrichmentOppositeEquivalence V (EnrichedFunctorCategory V D V)).functor.mapIso
      (isoApp iso d)).unop
    have hi : IsIso (enrichedPrecomp (X := ((contractIndex (opposite L)).obj d).unop)
        (Y := ((contractIndex (opposite X.yoneda)).obj d).unop) (iso.hom.app d) W) :=
      isIso_whiskerRight e (ForgetEnrichment.of V W)
    infer_instance
  have haux : ∃ q : SectionCone W.toEnrichedFunctor (contractIndex (opposite L)) W,
      IsUniversal q ∧ ∀ d, IsIso (leg q d) := ⟨q, hq, hqLeg⟩
  rw [hL] at haux
  obtain ⟨q', hq', hlegs⟩ := haux
  let q'' : SectionCone W.toEnrichedFunctor X.k p := q'
  have hq'' : IsUniversal q'' := fun y ↦ hq' (X.presentation.rep y)
  obtain ⟨b, hb, he⟩ := colimitToLimitWithLegs q'' hq''
  exact ⟨b, hb, fun d ↦ (he d).symm ▸ hlegs d⟩

/-- The small completion has the indicated limits, with Yoneda fully faithful
and every object presented by its own weight. -/
theorem compatibleLimits : CompatibleLimits.{w,v,i} := by
  intro V _ _ _ D _ Φ operations X _
  cases ops_unique operations
  exact ⟨presentationComplete X.presentation, embeddingFF X,
    fun p ↦ by
      obtain ⟨c, hc, _⟩ := presentationDensity X p.unop
      exact ⟨c, hc⟩⟩

open private isoOfComponents from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

/-- The intrinsic weight of a vertex along the Yoneda inclusion. -/
private abbrev intrinsicWeight {E : Type*} [EnrichedCategory V E]
    (k : EnrichedFunctor V D E) (p : E) :=
  sections (K := Eᵒᵖ) (doubleOpposite k) (Opposite.op p)

private abbrev intrinsicCone {E : Type*} [EnrichedCategory V E]
    (k : EnrichedFunctor V D E) (p : E) : Cone (intrinsicWeight k p) k p :=
  EnrichedBasicsSpec.id _

@[simp]
private theorem intrinsicCone_leg {E : Type*} [EnrichedCategory V E]
    (k : EnrichedFunctor V D E) (p : E) (d : D) : leg (intrinsicCone k p) d = 𝟙 _ := by
  change MonoidalClosed.uncurry' (MonoidalClosed.id _) = _
  rw [← MonoidalClosed.curry'_id, MonoidalClosed.uncurry'_curry']

private theorem intrinsicPresentation (hΦ : WeightClass.Saturated Φ) (p : X.LimitCategory) :
    letI := X.limitEnrichment
    Φ D (intrinsicWeight X.k p) ∧ IsLimit (intrinsicCone X.k p) := by
  letI := X.limitEnrichment
  obtain ⟨c, hc, hi⟩ := presentationDensity X p.unop
  let e : StrictNatIso (X.presentation.rep p.unop).toEnrichedFunctor (intrinsicWeight X.k p) :=
    isoOfComponents (leg c) (by
      have happ : (fun d ↦ MonoidalClosed.curry' (leg c d)) = c.app := by
        funext d
        exact MonoidalClosed.curry'_uncurry' (c.app d)
      exact happ.symm ▸ c.naturality) hi
  have eh : e.hom = c := by
    ext d
    exact MonoidalClosed.curry'_uncurry' (c.app d)
  have hmem := (WeightClass.mem_saturation_iff Φ _).1 (X.presentation.mem p.unop)
  refine ⟨(hΦ D _).2 ((WeightClass.mem_saturation_iff Φ _).2
    (WeightClassSpec.Closure.iso hmem e.toIso)), ?_⟩
  have hu := isUniversal_changeWeight c e.toIso.symm hc
  change IsUniversal (EnrichedBasicsSpec.comp e.inv c) at hu
  rw [← eh, e.inv_hom_id] at hu
  exact hu

end Completeness

section Restriction

variable [EnrichedBase.{w,v,i} V]
  {D E : Type i} [EnrichedCategory V D] [EnrichedCategory V E]
  {C : Type a} [EnrichedCategory V C]
  {Φ : WeightClass.{w,v,i} V}

open EnrichedNaturalHomSpec (PointwiseOperations proj)
open EnrichedPointwise (restriction restriction_map_π)

private theorem operations_unique (ops : PointwiseOperations (V := V) (D := D) (C := C)) :
    ops = NaturalHom.pointwiseOperations := by
  cases ops with
  | mk id comp hid hc =>
    have hi : id = NaturalHom.pointwiseOperations.identity := by
      funext F
      exact NaturalHom.hom_ext (fun d ↦ (hid F d).trans (NaturalHom.identity_π F d).symm)
    have hm : comp = NaturalHom.pointwiseOperations.compose := by
      funext F G H
      exact NaturalHom.hom_ext (fun d ↦ (hc F G H d).trans (NaturalHom.compose_π F G H d).symm)
    subst id comp
    rfl

local notation "opsD" => (NaturalHom.pointwiseOperations (V := V) (D := D) (C := C))
local notation "opsE" => (NaturalHom.pointwiseOperations (V := V) (D := E) (C := C))

private def restrictContinuous (k : EnrichedFunctor V D E) :
    letI := continuousEnrichment (Φ := Φ) opsE
    letI := functorEnrichment opsD
    EnrichedFunctor V (ContinuousFunctors Φ E C) (EnrichedFunctorCategory V D C) := by
  letI := continuousEnrichment (Φ := Φ) opsE
  letI := functorEnrichment opsD
  exact (NaturalHom.fullSubcategoryInclusion _).comp V (restriction k)

private theorem restrictContinuous_proj (k : EnrichedFunctor V D E)
    (F G : ContinuousFunctors Φ E C) (d : D) :
    letI := continuousEnrichment (Φ := Φ) opsE
    letI := functorEnrichment opsD
    (restrictContinuous k).map F G ≫ proj (k.comp V F.obj.toEnrichedFunctor)
      (k.comp V G.obj.toEnrichedFunctor) d =
      proj F.obj.toEnrichedFunctor G.obj.toEnrichedFunctor (k.obj d) := by
  change (𝟙 _ ≫ (restriction k).map F.obj G.obj) ≫
    proj (k.comp V F.obj.toEnrichedFunctor) (k.comp V G.obj.toEnrichedFunctor) d = _
  rw [Category.id_comp]
  exact restriction_map_π k F.obj G.obj d

end Restriction

section ChosenLimits

variable [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D]
  {C : Type a} [EnrichedCategory V C]
  {Φ : WeightClass.{w,v,i} V}

variable (X : Completion Φ D (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)))
variable (f : EnrichedFunctor V D C)

local instance : EnrichedCategory V X.LimitCategory := X.limitEnrichment

/-- Chosen limiting vertices with the enriched natural cones for the weights of the completion. -/
private structure ExtensionLimits where
  vertex : X.LimitCategory → C
  family (p : X.LimitCategory) : Cone (X.presentation.rep p.unop).toEnrichedFunctor f (vertex p)
  universal (p : X.LimitCategory) : IsLimit (family p)

private def chooseLimits (hs : WeightClass.Saturated Φ) (hC : WeightClass.Complete Φ C) :
    ExtensionLimits X f := by
  have h (p : X.LimitCategory) := hC _ ((hs D _).2 (X.presentation.mem p.unop)) f
  exact { vertex := fun p ↦ (h p).choose
          family := fun p ↦ (h p).choose_spec.choose
          universal := fun p ↦ (h p).choose_spec.choose_spec }

open private unDoubleTarget liftedMap_comparison from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private abbrev limitWeights :
    EnrichedFunctor V X.LimitCategory (EnrichedFunctorCategory V D V)ᵒᵖ :=
  ambientDiagram X.presentation (EnrichedFunctor.id V X.LimitCategory)

private def extend (L : ExtensionLimits X f) : EnrichedFunctor V X.LimitCategory C :=
  unDoubleTarget
    (WeightClass.substitutionDiagram (limitWeights X) (doubleOpposite f)
      (fun p ↦ Opposite.op (L.vertex p)) L.family L.universal)

private theorem extend_map_comparison (L : ExtensionLimits X f) (p q : X.LimitCategory) :
    (extend X f L).map p q ≫ comparison (L.family q) (Opposite.op (L.vertex p)) =
      (limitWeights X).map p q ≫ enrichedPostcomp (X.presentation.rep q.unop)
        (NaturalHom.strictEquiv _ _ (L.family p)) :=
  liftedMap_comparison (limitWeights X) (doubleOpposite f) _ L.family L.universal p q

end ChosenLimits

section IdentitySection

variable [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D] {Φ : WeightClass.{w,v,i} V}

open EnrichedNaturalHomSpec (proj)

private abbrev identityDiagram : EnrichedFunctor V D Dᵒᵖᵒᵖ :=
  doubleOpposite (EnrichedFunctor.id V D)

private theorem identitySections (d : Dᵒᵖ) :
    sections (identityDiagram (V := V)) d = homFrom d.unop := by
  refine EnrichedFunctor.ext V (F := sections identityDiagram d)
    (G := homFrom d.unop) (fun _ ↦ rfl) ?_
  intro x y
  change (𝟙 _ ≫ curry (eComp V (Opposite.op d : Dᵒᵖᵒᵖ)
    (Opposite.op (Opposite.op x)) (Opposite.op (Opposite.op y)))) ≫ eqToHom _ =
      curry (eComp V d.unop x y)
  rw [double_op_comp d.unop x y]
  simp only [Category.id_comp, eqToHom_refl, Category.comp_id]

private theorem identityYoneda :
    IsCovariantYoneda NaturalHom.pointwiseOperations
      (sectionsFunctor (identityDiagram (V := V) (D := D))) := by
  refine ⟨identitySections, fun d e x ↦ ?_⟩
  apply heq_of_eq
  change (sectionsFunctor identityDiagram).map d e ≫
    NaturalHom.π (sections identityDiagram d) (sections identityDiagram e) x =
    curry (eComp V (Opposite.op x) d e)
  exact sectionsFunctor_map_π identityDiagram d e x

private theorem identityYoneda_eq
    (X : Completion Φ D (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V))) :
    X.yoneda = sectionsFunctor (identityDiagram (V := V) (D := D)) :=
  (yoneda_unique (Y := X.yoneda) X.isYoneda).trans (yoneda_unique identityYoneda).symm

end IdentitySection

section Adjunction

variable [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D] {Φ : WeightClass.{w,v,i} V}
variable (X : Completion Φ D (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)))

local instance : EnrichedCategory V X.presentation.Carrier :=
  X.presentation.enrichment NaturalHom.pointwiseOperations
local instance : EnrichedCategory V X.LimitCategory := X.limitEnrichment

local notation "inc" => (X.presentation.inclusion NaturalHom.pointwiseOperations)
private abbrev liftedYoneda := X.liftYoneda.comp V inc

private def factorIdentityYoneda :
    StrictNatIso (liftedYoneda X) (sectionsFunctor (identityDiagram (V := V) (D := D))) :=
  identityYoneda_eq X ▸ X.factorization

private def completionHomIso
    (L : ExtensionLimits X (EnrichedFunctor.id V D)) (d : D) (p : X.LimitCategory) :
    (d ⟶[V] L.vertex p) ≅ (X.k.obj d ⟶[V] p) :=
  letI := (isUniversal_iff (L.family p)).1 (L.universal p) (Opposite.op d)
  (asIso (comparison (L.family p) (Opposite.op d))) ≪≫
    (Iso.refl (ForgetEnrichment.of V (X.presentation.rep p.unop))).eHomCongr V
      (isoApp (factorIdentityYoneda X) (Opposite.op d)).symm

private theorem completionHomIso_hom
    (L : ExtensionLimits X (EnrichedFunctor.id V D)) (d : D) (p : X.LimitCategory) :
    (completionHomIso X L d p).hom = comparison (L.family p) (Opposite.op d) ≫
      enrichedPostcomp (X.presentation.rep p.unop)
        ((factorIdentityYoneda X).inv.app (Opposite.op d)) := by
  unfold completionHomIso
  rw [Iso.trans_hom, Iso.eHomCongr_hom, Iso.refl_inv, eHomWhiskerRight_id, Category.id_comp]
  rfl

open private naturality_iff whiskerIso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private theorem completionHomIso_natural_left
    (L : ExtensionLimits X (EnrichedFunctor.id V D)) (d e : D) (p : X.LimitCategory) :
    eComp V d e (L.vertex p) ≫ (completionHomIso X L d p).hom =
      (X.k.map d e ⊗ₘ (completionHomIso X L e p).hom) ≫ eComp V
        (X.k.obj d) (X.k.obj e) p := by
  let W := X.presentation.rep p.unop
  let Yon := liftedYoneda X
  let iso := whiskerIso (factorIdentityYoneda X) (homFrom W)
  let F := representation W.toEnrichedFunctor identityDiagram
  let G := Yon.comp V (homFrom W)
  have ha := (naturality_iff (F := homTo (L.vertex p)) (G := F)
    (fun j ↦ comparison (L.family p) j)).1 (comparisonNat (L.family p)).naturality
      (Opposite.op e) (Opposite.op d)
  have hb := (naturality_iff (F := F) (G := G)
    (fun j ↦ enrichedPostcomp W ((factorIdentityYoneda X).inv.app j))).1
    (by
      have he (j : Dᵒᵖ) : iso.inv.app j = MonoidalClosed.curry'
          (enrichedPostcomp W ((factorIdentityYoneda X).inv.app j)) := by
        change (factorIdentityYoneda X).inv.app j ≫ curry _ = _
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
        change _ = (ρ_ _).hom ≫ (ρ_ _).inv ≫ _ ◁ ((factorIdentityYoneda X).inv.app j) ≫ _
        rw [Iso.hom_inv_id_assoc]
        rfl
      exact (funext he) ▸ iso.inv.naturality) (Opposite.op e) (Opposite.op d)
  have h := calc
    uncurry ((homTo (L.vertex p)).map (Opposite.op e) (Opposite.op d)) ≫
        (completionHomIso X L d p).hom =
        comparison (L.family p) (Opposite.op e) ▷ (d ⟶[V] e) ≫
          uncurry (F.map (Opposite.op e) (Opposite.op d)) ≫
          enrichedPostcomp W ((factorIdentityYoneda X).inv.app (Opposite.op d)) := by
      rw [completionHomIso_hom, ← Category.assoc, ha]
      simp only [Category.assoc]
      rfl
    _ = (completionHomIso X L e p).hom ▷ (d ⟶[V] e) ≫
        uncurry (G.map (Opposite.op e) (Opposite.op d)) := by
      rw [hb, completionHomIso_hom, comp_whiskerRight_assoc]
      rfl
  change uncurry (curry (eComp V (Opposite.op (L.vertex p)) (Opposite.op e) (Opposite.op d))) ≫
    (completionHomIso X L d p).hom = _ at h
  rw [MonoidalClosed.uncurry_curry, eComp_op_eq, Category.assoc] at h
  change (β_ (e ⟶[V] L.vertex p) (d ⟶[V] e)).hom ≫ _ = _ at h
  apply (cancel_epi (β_ (e ⟶[V] L.vertex p) (d ⟶[V] e)).hom).1
  rw [h]
  change (_ ▷ _) ≫ uncurry ((X.liftYoneda.map (Opposite.op e) (Opposite.op d) ≫ 𝟙 _) ≫
    curry (eComp V W (Yon.obj (Opposite.op e)) (Yon.obj (Opposite.op d)))) = _
  rw [Category.comp_id, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change (_ ▷ _) ≫ _ ◁ X.k.map d e ≫
      eComp V W (Yon.obj (Opposite.op e)) (Yon.obj (Opposite.op d)) =
    (β_ (e ⟶[V] L.vertex p) (d ⟶[V] e)).hom ≫
      (X.k.map d e ⊗ₘ (completionHomIso X L e p).hom) ≫
        (β_ _ _).hom ≫ eComp V W (Yon.obj (Opposite.op e)) (Yon.obj (Opposite.op d))
  rw [braiding_naturality_assoc, SymmetricCategory.symmetry_assoc, tensorHom_def_assoc]
  rfl

open private comparison_components_natural from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass

private theorem completionHomIso_natural_right
    (L : ExtensionLimits X (EnrichedFunctor.id V D)) (d : D)
    (p q : X.LimitCategory) :
    (d ⟶[V] L.vertex p) ◁ (extend X (EnrichedFunctor.id V D) L).map p q ≫
        eComp V d (L.vertex p) (L.vertex q) ≫ (completionHomIso X L d q).hom =
      ((completionHomIso X L d p).hom ▷ (p ⟶[V] q)) ≫ eComp V (X.k.obj d) p q := by
  let T := limitWeights X
  let G := WeightClass.substitutionDiagram T identityDiagram
    (fun p ↦ Opposite.op (L.vertex p)) L.family L.universal
  let W := X.presentation.rep p.unop
  let U := X.presentation.rep q.unop
  let Y := (sectionsFunctor (identityDiagram (V := V) (D := D))).obj (Opposite.op d)
  let Y' := (liftedYoneda X).obj (Opposite.op d)
  let f : 𝟙_ V ⟶ Y ⟶[V] Y' := (factorIdentityYoneda X).inv.app (Opposite.op d)
  have hn := comparison_components_natural T identityDiagram G L.family
    (extend_map_comparison X (EnrichedFunctor.id V D) L) (Opposite.op d)
  have h := (naturality_iff (F := sections G (Opposite.op d)) (G := sections T Y)
    (fun j ↦ comparison (L.family j) (Opposite.op d))).1 hn p q
  change uncurry (((extend X (EnrichedFunctor.id V D) L).map p q) ≫ curry
      (eComp V (Opposite.op (Opposite.op d) : Dᵒᵖᵒᵖ)
        (Opposite.op (Opposite.op (L.vertex p))) (Opposite.op (Opposite.op (L.vertex q))))) ≫
      comparison (L.family q) (Opposite.op d) =
    comparison (L.family p) (Opposite.op d) ▷ (p ⟶[V] q) ≫
      uncurry (𝟙 _ ≫ curry (eComp V (Opposite.op Y) (Opposite.op W) (Opposite.op U))) at h
  rw [double_op_comp, Category.id_comp, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, Category.assoc, eComp_op_eq] at h
  rw [completionHomIso_hom, completionHomIso_hom]
  change _ ◁ (extend X (EnrichedFunctor.id V D) L).map p q ≫
      eComp V d (L.vertex p) (L.vertex q) ≫ comparison (L.family q) (Opposite.op d) ≫
        enrichedPostcomp U f =
    ((comparison (L.family p) (Opposite.op d) ≫ enrichedPostcomp W f) ▷ (p ⟶[V] q)) ≫
      (β_ (W ⟶[V] Y') (U ⟶[V] W)).hom ≫ eComp V U W Y'
  change (d ⟶[V] L.vertex p) ◁ (extend X (EnrichedFunctor.id V D) L).map p q ≫
      eComp V d (L.vertex p) (L.vertex q) ≫ comparison (L.family q) (Opposite.op d) =
    (comparison (L.family p) (Opposite.op d) ▷ (p ⟶[V] q)) ≫
      (β_ (W ⟶[V] Y) (U ⟶[V] W)).hom ≫ eComp V U W Y at h
  rw [reassoc_of% h]
  simp only [Category.assoc, comp_whiskerRight_assoc]
  change _ ≫ (β_ (W ⟶[V] Y) (U ⟶[V] W)).hom ≫
      eComp V U W Y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V U) (ForgetEnrichment.homOf V f) =
    _ ≫ _
  have hs : eComp V U W Y ≫ enrichedPostcomp U f =
      (U ⟶[V] W) ◁ enrichedPostcomp W f ≫ eComp V U W Y' :=
    eComp_eHomWhiskerLeft V (ForgetEnrichment.of V U) (ForgetEnrichment.of V W)
      (ForgetEnrichment.homOf V f)
  change _ ≫ (β_ (W ⟶[V] Y) (U ⟶[V] W)).hom ≫
    eComp V U W Y ≫ enrichedPostcomp U f = _
  rw [hs, ← braiding_naturality_left_assoc]
  rfl

private def completionAdjunction (L : ExtensionLimits X (EnrichedFunctor.id V D)) :
    EnrichedAdjunction X.k (extend X (EnrichedFunctor.id V D) L) where
  homIso d p := (completionHomIso X L d p).symm
  naturality_left d e p := by
    apply (cancel_mono (completionHomIso X L d p).hom).1
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = (d ⟶[V] e) ◁ (completionHomIso X L e p).inv ≫ eComp V d e (L.vertex p) ≫ _
    rw [completionHomIso_natural_left X L d e p]
    rw [whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id]
  naturality_right d p q := by
    apply (cancel_mono (completionHomIso X L d q).hom).1
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change eComp V (X.k.obj d) p q =
      ((completionHomIso X L d p).inv ⊗ₘ (extend X (EnrichedFunctor.id V D) L).map p q) ≫
        eComp V d (L.vertex p) (L.vertex q) ≫ (completionHomIso X L d q).hom
    rw [tensorHom_def_assoc, completionHomIso_natural_right X L d p q,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The reflector onto the original objects is the weighted limit of the identity. -/
theorem rightAdjoint : RightAdjoint.{w,v,i} := by
  intro V _ _ _ D _ Φ ops X hs hD
  have hop := operations_unique ops
  subst ops
  let L := chooseLimits X (EnrichedFunctor.id V D) hs hD
  let a := completionAdjunction X L
  exact ⟨extend X (EnrichedFunctor.id V D) L, a, unitIsoOfFullyFaithful a (embeddingFF X),
    fun _ ↦ rfl, fun p ↦ ⟨L.family p, L.universal p⟩⟩

end Adjunction

section Preservation

variable [EnrichedBase.{w,v,i} V]
  {D J : Type i} [EnrichedCategory V D] [EnrichedCategory V J]
  {C : Type a} [EnrichedCategory V C]

open private comparisonFamilyIso Compatible Substitutes intoSection eComp_middle
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
open private postcomp_π naturality_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private mapFamily_isUniversal_of_reference from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

private theorem comparison_natural_output {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D Cᵒᵖ} {x : C} (c : SectionCone W H x) (y z : C) :
    eComp V x y z ≫ comparison c z =
      (comparison c y ⊗ₘ (sectionsFunctor H).map y z) ≫
        eComp V (StrictEnrichedFunctor.of W) ((sectionsFunctor H).obj y) ((sectionsFunctor H).obj z) := by
  have h := (naturality_iff (F := homFrom x) (G := representation W H)
    (comparison c)).1 (comparisonNat c).naturality y z
  change uncurry (curry (eComp V x y z)) ≫ comparison c z =
    comparison c y ▷ (y ⟶[V] z) ≫ uncurry ((sectionsFunctor H).map y z ≫ curry _) at h
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at h
  rw [tensorHom_def_assoc]
  exact h

private theorem comparison_natural_input {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D Cᵒᵖ} {x : C} (c : SectionCone W H x) (y : C)
    (P : EnrichedFunctorCategory V D V) :
    _ ◁ comparison c y ≫ eComp V P (StrictEnrichedFunctor.of W) ((sectionsFunctor H).obj y) =
      enrichedPostcomp P (NaturalHom.strictEquiv _ _ c) ▷ _ ≫
        _ ◁ (sectionsFunctor H).map x y ≫
        eComp V P ((sectionsFunctor H).obj x) ((sectionsFunctor H).obj y) := by
  let Q := StrictEnrichedFunctor.of W
  let S := sectionsFunctor H
  let f : 𝟙_ V ⟶ Q ⟶[V] S.obj x := NaturalHom.strictEquiv _ _ c
  change (P ⟶[V] Q) ◁ (S.map x y ≫ enrichedPrecomp f (S.obj y)) ≫
    eComp V P Q (S.obj y) = enrichedPostcomp P f ▷ (x ⟶[V] y) ≫
    (P ⟶[V] S.obj x) ◁ S.map x y ≫ eComp V P (S.obj x) (S.obj y)
  rw [whiskerLeft_comp_assoc, ← eComp_middle (a := P) f (S.obj y), whisker_exchange_assoc]

private theorem universal_of_substitution {T : EnrichedFunctor V J (EnrichedFunctorCategory V D V)ᵒᵖ}
    {H : EnrichedFunctor V D Cᵒᵖ} {G : EnrichedFunctor V J Cᵒᵖ}
    (c : ∀ j, SectionCone (T.obj j).unop.toEnrichedFunctor H (G.obj j).unop)
    (hG : Compatible T H G c) (hc : ∀ j, IsUniversal (c j))
    {U : EnrichedFunctor V J V} {Q : EnrichedFunctorCategory V D V}
    (q : SectionCone U T Q) (hq : IsUniversal q) {y : C}
    (r : SectionCone Q.toEnrichedFunctor H y) (hr : IsUniversal r)
    (p : SectionCone U G y) (hp : Substitutes T H G c q p r) :
    IsUniversal p := by
  apply (isUniversal_iff p).2
  intro z
  let S := sectionsFunctor H
  let I := (comparisonFamilyIso T H G c hG hc z).toIso
  let k := eHomWhiskerLeft V (StrictEnrichedFunctor.of U) I.hom
  have he : comparison r z ≫ comparison q (S.obj z) = comparison p z ≫ k := by
    apply NaturalHom.hom_ext
    intro j
    simp only [Category.assoc]
    change comparison r z ≫ comparison q (S.obj z) ≫
      EnrichedNaturalHomSpec.proj U (sections T (S.obj z)) j =
      comparison p z ≫ k ≫ EnrichedNaturalHomSpec.proj U (sections T (S.obj z)) j
    have hl := comparison_spec q (S.obj z) j
    have hh := comparison_spec p z j
    rw [hl]
    change _ = comparison p z ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of U) I.hom ≫
      NaturalHom.π _ _ j
    rw [postcomp_π]
    change _ = comparison p z ≫ EnrichedNaturalHomSpec.proj U (sections G z) j ≫ _
    rw [← Category.assoc (comparison p z), hh]
    apply MonoidalClosed.uncurry_injective
    unfold component
    rw [MonoidalClosed.uncurry_natural_left]
    have hI : MonoidalClosed.uncurry' (I.hom.app j) = comparison (c j) z :=
      MonoidalClosed.uncurry'_curry' _
    rw [hI, ← MonoidalClosed.curry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry]
    let f : (y ⟶[V] z) ⟶ Q ⟶[V] S.obj z := comparison r z
    change (U.obj j ◁ f) ≫ (leg q j ▷ (Q ⟶[V] S.obj z)) ≫
        eComp V (T.obj j).unop Q (S.obj z) =
      ((leg p j ▷ (y ⟶[V] z)) ≫ eComp V (G.obj j).unop y z) ≫ comparison (c j) z
    rw [← tensorHom_def'_assoc, tensorHom_def_assoc, Category.assoc,
      comparison_natural_output (c j) y z]
    let P := (T.obj j).unop
    let u : 𝟙_ V ⟶ Q ⟶[V] S.obj y := NaturalHom.strictEquiv _ _ r
    have hi : (P ⟶[V] Q) ◁ f ≫ eComp V P Q (S.obj z) =
        enrichedPostcomp P u ▷ (y ⟶[V] z) ≫
          (P ⟶[V] S.obj y) ◁ S.map y z ≫ eComp V P (S.obj y) (S.obj z) :=
      comparison_natural_input r z P
    change (leg q j ▷ (y ⟶[V] z)) ≫ (P ⟶[V] Q) ◁ f ≫ eComp V P Q (S.obj z) =
      (leg p j ▷ (y ⟶[V] z)) ≫ (comparison (c j) y ⊗ₘ S.map y z) ≫
        eComp V P (S.obj y) (S.obj z)
    rw [hi, ← comp_whiskerRight_assoc]
    have hs : leg q j ≫ enrichedPostcomp P u = leg p j ≫ comparison (c j) y := hp j
    rw [hs, comp_whiskerRight_assoc, tensorHom_def_assoc]
    rfl
  letI := (isUniversal_iff q).1 hq (S.obj z)
  letI := (isUniversal_iff r).1 hr z
  have hk : IsIso k := by
    change IsIso (eHomWhiskerLeft V (StrictEnrichedFunctor.of U) I.hom)
    refine ⟨⟨eHomWhiskerLeft V (StrictEnrichedFunctor.of U) I.inv, ?_, ?_⟩⟩
    · rw [← eHomWhiskerLeft_comp, I.hom_inv_id, eHomWhiskerLeft_id]
    · rw [← eHomWhiskerLeft_comp, I.inv_hom_id, eHomWhiskerLeft_id]
  have hi : IsIso (comparison p z ≫ k) := by rw [← he]; infer_instance
  exact IsIso.of_isIso_comp_right (comparison p z) k

variable {Φ : WeightClass.{w,v,i} V}
variable (X : Completion Φ D (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)))

local instance : EnrichedCategory V X.LimitCategory := X.limitEnrichment

local instance : EnrichedCategory V X.presentation.Carrier :=
  X.presentation.enrichment NaturalHom.pointwiseOperations

private theorem extendedCompatible {f : EnrichedFunctor V D C} (L : ExtensionLimits X f)
    (M : EnrichedFunctor V J X.LimitCategory) :
    Compatible (ambientDiagram X.presentation M) (doubleOpposite f)
      (doubleOpposite (M.comp V (extend X f L))) (fun j ↦ L.family (M.obj j)) := by
  intro j k
  let T := ambientDiagram X.presentation M
  let G := doubleOpposite (M.comp V (extend X f L))
  let c (j : J) : SectionCone (T.obj j).unop.toEnrichedFunctor (doubleOpposite f)
      (G.obj j).unop := L.family (M.obj j)
  have h := congrArg (fun g ↦ M.map j k ≫ g)
    (extend_map_comparison X f L (M.obj j) (M.obj k))
  change M.map j k ≫ (extend X f L).map (M.obj j) (M.obj k) ≫
      comparison (c k) (Opposite.op (L.vertex (M.obj j))) =
    M.map j k ≫ 𝟙 _ ≫ enrichedPostcomp (T.obj k).unop
      (NaturalHom.strictEquiv _ _ (c j)) at h
  change (M.map j k ≫ (extend X f L).map (M.obj j) (M.obj k)) ≫
      comparison (c k) (Opposite.op (L.vertex (M.obj j))) = _
  rw [Category.assoc]
  rw [Category.id_comp] at h
  exact h

private theorem extend_continuous {f : EnrichedFunctor V D C} (L : ExtensionLimits X f) :
    WeightClass.Continuous Φ (extend X f L) := by
  intro J _ U hU M
  apply (preservesLimit_iff (extend X f L) U M).2
  intro z d hd
  obtain ⟨p, q, hq⟩ := ambientRepresentative X.presentation U hU M
  let q' : SectionCone U M p := q
  have hq' : IsUniversal q' := fun y ↦ hq (X.presentation.rep y)
  obtain ⟨d₀, hd₀, hlegs⟩ := colimitToLimitWithLegs q' hq'
  let T := ambientDiagram X.presentation M
  let G := doubleOpposite (M.comp V (extend X f L))
  let c (j : J) : SectionCone (T.obj j).unop.toEnrichedFunctor (doubleOpposite f)
      (G.obj j).unop := L.family (M.obj j)
  have hG : Compatible T (doubleOpposite f) G c := extendedCompatible X L M
  have hs : Substitutes T (doubleOpposite f) G c q (mapCone (extend X f L) d₀)
      (L.family (Opposite.op p)) := by
    intro j
    rw [mapCone_leg, hlegs j]
    change leg q j ≫ enrichedPostcomp (T.obj j).unop
        (NaturalHom.strictEquiv _ _ (L.family (Opposite.op p))) =
      (leg q j ≫ (extend X f L).map (Opposite.op p) (M.obj j)) ≫
        comparison (L.family (M.obj j)) (Opposite.op (L.vertex (Opposite.op p)))
    rw [Category.assoc, extend_map_comparison X f L (Opposite.op p) (M.obj j)]
    change _ = leg q j ≫ 𝟙 _ ≫ _
    rw [Category.id_comp]
    rfl
  have hu := universal_of_substitution c hG (fun j ↦ L.universal (M.obj j))
    q hq (L.family (Opposite.op p)) (L.universal (Opposite.op p))
    (mapCone (extend X f L) d₀) hs
  exact mapFamily_isUniversal_of_reference d₀ (opposite (extend X f L)) hd₀ hu d hd

end Preservation

section NaturalFamilies

variable [EnrichedBase.{w,v,i} V]
  {D E : Type i} [EnrichedCategory V D] [EnrichedCategory V E]
  {C : Type a} [EnrichedCategory V C]

open EnrichedNaturalHomSpec (IsNatural)
open private naturality_uncurry swapLast from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend
open private naturality_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private theorem familyPostcompose {F G : EnrichedFunctor V D C}
    {Z : V} {b : ∀ d, Z ⟶ F.obj d ⟶[V] G.obj d}
    (hb : IsNatural F G b) {C' : Type*} [EnrichedCategory V C'] (H : EnrichedFunctor V C C') :
    IsNatural (F.comp V H) (G.comp V H) (fun d ↦ b d ≫ H.map (F.obj d) (G.obj d)) := by
  intro d e
  have h := congrArg (fun f ↦ f ≫ H.map (F.obj d) (G.obj e)) (hb d e)
  simpa only [EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj, Category.assoc,
    H.map_comp, tensorHom_comp_tensorHom_assoc] using! h

private theorem swapLast_whisker {P Q A Z : V} (f : P ⟶ Q) :
    (f ▷ A) ▷ Z ≫ (swapLast Q A Z).hom =
      (swapLast P A Z).hom ≫ (f ▷ Z) ▷ A := by
  simp only [swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

private theorem familyPrecomposeLeg {W P Q : EnrichedFunctor V D V} {Z : V}
    (c : StrictNatTrans W P) (b : ∀ d, Z ⟶ (ihom (P.obj d)).obj (Q.obj d))
    (hb : IsNatural P Q b) :
    IsNatural W Q (fun d ↦ curry (MonoidalClosed.uncurry' (c.app d) ▷ Z ≫ uncurry (b d))) := by
  intro d e
  rw [naturality_uncurry, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  let l (d : D) := MonoidalClosed.uncurry' (c.app d)
  have hl := (naturality_iff (F := W) (G := P) l).1 (by
    have h : (fun d ↦ MonoidalClosed.curry' (l d)) = c.app := by
      funext d
      exact MonoidalClosed.curry'_uncurry' (c.app d)
    exact h.symm ▸ c.naturality) d e
  have hh := (naturality_uncurry (P.map d e) (Q.map d e) (b d) (b e)).1 (hb d e)
  change uncurry (W.map d e) ▷ Z ≫ l e ▷ Z ≫ uncurry (b e) =
    (swapLast (W.obj d) (d ⟶[V] e) Z).hom ≫
      (l d ▷ Z ≫ uncurry (b d)) ▷ (d ⟶[V] e) ≫ uncurry (Q.map d e)
  rw [← comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, hh,
    reassoc_of% (swapLast_whisker (A := d ⟶[V] e) (Z := Z) (l d)),
    comp_whiskerRight_assoc]

private theorem sectionsFamily {F G : EnrichedFunctor V D C} {Z : V}
    {a : ∀ d, Z ⟶ F.obj d ⟶[V] G.obj d} (ha : IsNatural F G a) (p : C) :
    IsNatural (sections (doubleOpposite F) (Opposite.op p))
      (sections (doubleOpposite G) (Opposite.op p))
      (fun d ↦ a d ≫ curry (eComp V p (F.obj d) (G.obj d))) := by
  intro d e
  have h := familyPostcompose ha (homFrom p) d e
  let a' (x : D) := a x ≫ curry (eComp V p (F.obj x) (G.obj x))
  change (β_ _ (d ⟶[V] e)).hom ≫
      ((F.map d e ≫ curry (eComp V (Opposite.op (Opposite.op p) : Cᵒᵖᵒᵖ)
        (Opposite.op (Opposite.op (F.obj d))) (Opposite.op (Opposite.op (F.obj e))))) ⊗ₘ a' e) ≫
        eComp V (p ⟶[V] F.obj d) (p ⟶[V] F.obj e) (p ⟶[V] G.obj e) =
    (a' d ⊗ₘ (G.map d e ≫ curry (eComp V (Opposite.op (Opposite.op p) : Cᵒᵖᵒᵖ)
        (Opposite.op (Opposite.op (G.obj d))) (Opposite.op (Opposite.op (G.obj e)))))) ≫
      eComp V (p ⟶[V] F.obj d) (p ⟶[V] G.obj d) (p ⟶[V] G.obj e)
  rw [double_op_comp, double_op_comp]
  exact h

private theorem mappedIntrinsic_leg (k : EnrichedFunctor V D E) (G : EnrichedFunctor V E C)
    (p : E) (d : D) : leg (mapCone G (intrinsicCone k p)) d = G.map p (k.obj d) := by
  rw [mapCone_leg, intrinsicCone_leg, Category.id_comp]

private theorem mappedIntrinsic_comp {Z : V} (k : EnrichedFunctor V D E)
    (G : EnrichedFunctor V E C) (p : E) (z : C) (f : Z ⟶ z ⟶[V] G.obj p) (d : D) :
    uncurry (f ≫ comparison (mapCone G (intrinsicCone k p)) (Opposite.op z) ≫
        NaturalHom.π _ _ d) =
      (β_ (p ⟶[V] k.obj d) Z).hom ≫ (f ⊗ₘ G.map p (k.obj d)) ≫ eComp V z (G.obj p) (G.obj (k.obj d)) := by
  let c := mapCone G (intrinsicCone k p)
  have hc := comparison_spec c (Opposite.op z) d
  change comparison c (Opposite.op z) ≫ NaturalHom.π _ _ d = _ at hc
  rw [hc, component, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rw [show leg c d = G.map p (k.obj d) from mappedIntrinsic_leg k G p d]
  change _ ◁ f ≫ G.map p (k.obj d) ▷ (z ⟶[V] G.obj p) ≫
      eComp V (Opposite.op (G.obj (k.obj d))) (Opposite.op (G.obj p)) (Opposite.op z) = _
  rw [← tensorHom_def'_assoc, tensorHom_eComp_op_eq]

private theorem mappedIntrinsic_ext {Z : V} (k : EnrichedFunctor V D E)
    (G : EnrichedFunctor V E C) (p : E) (z : C)
    (hg : IsLimit (mapCone G (intrinsicCone k p))) {f g : Z ⟶ z ⟶[V] G.obj p}
    (h : ∀ d, (f ⊗ₘ G.map p (k.obj d)) ≫ eComp V _ _ _ =
      (g ⊗ₘ G.map p (k.obj d)) ≫ eComp V _ _ _) : f = g := by
  let c := mapCone G (intrinsicCone k p)
  letI := (isUniversal_iff c).1 hg (Opposite.op z)
  apply (cancel_mono (comparison c (Opposite.op z))).1
  apply NaturalHom.hom_ext
  intro d
  apply MonoidalClosed.uncurry_injective
  change uncurry ((f ≫ comparison (mapCone G (intrinsicCone k p)) (Opposite.op z)) ≫
      NaturalHom.π _ _ d) = uncurry ((g ≫ comparison (mapCone G (intrinsicCone k p))
        (Opposite.op z)) ≫ NaturalHom.π _ _ d)
  rw [Category.assoc, Category.assoc, mappedIntrinsic_comp k G p z f d,
    mappedIntrinsic_comp k G p z g d, h d]

private theorem liftToLimit {Z : V} (k : EnrichedFunctor V D E)
    (F G : EnrichedFunctor V E C)
    {b : ∀ d, Z ⟶ F.obj (k.obj d) ⟶[V] G.obj (k.obj d)}
    (hb : IsNatural (k.comp V F) (k.comp V G) b) (p : E)
    (hg : IsLimit (mapCone G (intrinsicCone k p))) :
    ∃ a : Z ⟶ F.obj p ⟶[V] G.obj p, ∀ d,
      (a ⊗ₘ G.map p (k.obj d)) ≫ eComp V (F.obj p) (G.obj p) (G.obj (k.obj d)) =
        (β_ Z (p ⟶[V] k.obj d)).hom ≫ (F.map p (k.obj d) ⊗ₘ b d) ≫
          eComp V (F.obj p) (F.obj (k.obj d)) (G.obj (k.obj d)) := by
  let c := mapCone F (intrinsicCone k p)
  let q := mapCone G (intrinsicCone k p)
  let x := Opposite.op (F.obj p)
  let T := doubleOpposite (k.comp V G)
  let u (d : D) := b d ≫ curry (eComp V (F.obj p) (F.obj (k.obj d)) (G.obj (k.obj d)))
  have hu := sectionsFamily hb (F.obj p)
  let w := intrinsicWeight k p
  let v (d : D) : Z ⟶ (ihom (w.obj d)).obj ((sections T x).obj d) :=
    curry ((leg c d ▷ Z) ≫ uncurry (u d))
  have hv : IsNatural w (sections T x) v :=
    familyPrecomposeLeg (P := sections (doubleOpposite (k.comp V F)) x)
      (Q := sections T x) c u hu
  let l := NaturalHom.lift (F := w) (G := sections T x) (Z := Z) v hv
  letI := (isUniversal_iff q).1 hg x
  let a := l ≫ inv (comparison q x)
  refine ⟨a, fun d ↦ ?_⟩
  have he : a ≫ comparison q x = l := by
    simp only [a, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h := congrArg (fun f ↦ uncurry (f ≫ NaturalHom.π w (sections T x) d)) he
  rw [Category.assoc, mappedIntrinsic_comp k G p (F.obj p) a d, NaturalHom.lift_π] at h
  change _ = uncurry (curry ((leg c d ▷ Z) ≫ uncurry (u d))) at h
  rw [MonoidalClosed.uncurry_curry, mappedIntrinsic_leg] at h
  change _ = (F.map p (k.obj d) ▷ Z) ≫ uncurry (b d ≫ curry _) at h
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    ← tensorHom_def_assoc] at h
  exact (cancel_epi (β_ _ Z).hom).1 (by simpa only [SymmetricCategory.symmetry_assoc] using h)

open private comp_three from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

private theorem naturality_on_weighted_vertices {Z : V} (k : EnrichedFunctor V D E)
    (F G : EnrichedFunctor V E C) (a : ∀ p, Z ⟶ F.obj p ⟶[V] G.obj p)
    (b : ∀ d, Z ⟶ F.obj (k.obj d) ⟶[V] G.obj (k.obj d))
    (ha : ∀ p d,
      (a p ⊗ₘ G.map p (k.obj d)) ≫ eComp V _ _ _ =
        (β_ Z (p ⟶[V] k.obj d)).hom ≫ (F.map p (k.obj d) ⊗ₘ b d) ≫ eComp V _ _ _)
    (hg : ∀ p, IsLimit (mapCone G (intrinsicCone k p))) : IsNatural F G a := by
  intro p q
  apply mappedIntrinsic_ext k G q (F.obj p) (hg q)
  intro d
  let t := k.obj d
  let P := p ⟶[V] q
  let Q := q ⟶[V] t
  let R := p ⟶[V] t
  let f := F.map p q
  let g := G.map p q
  let f' := F.map q t
  let g' := G.map q t
  let m := eComp V p q t
  have hex : (β_ Z P).hom ▷ Q ≫ (α_ P Z Q).hom ≫ P ◁ (β_ Z Q).hom =
      (α_ Z P Q).hom ≫ (β_ Z (P ⊗ Q)).hom ≫ (α_ P Q Z).hom := by
    rw [braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hp := ha p d
  have hq := ha q d
  change (((β_ Z P).hom ≫ (f ⊗ₘ a q) ≫ eComp V (F.obj p) (F.obj q) (G.obj q)) ⊗ₘ g') ≫
      eComp V (F.obj p) (G.obj q) (G.obj t) =
    (((a p ⊗ₘ g) ≫ eComp V (F.obj p) (G.obj p) (G.obj q)) ⊗ₘ g') ≫
      eComp V (F.obj p) (G.obj q) (G.obj t)
  calc
    _ = ((β_ Z P).hom ▷ Q) ≫ (α_ P Z Q).hom ≫
        (f ⊗ₘ ((a q ⊗ₘ g') ≫ eComp V (F.obj q) (G.obj q) (G.obj t))) ≫
          eComp V (F.obj p) (F.obj q) (G.obj t) := by
      rw [← whiskerRight_comp_tensorHom_assoc, ← comp_three f (a q) g']
    _ = (α_ Z P Q).hom ≫ (β_ Z (P ⊗ Q)).hom ≫
        (((f ⊗ₘ f') ≫ eComp V (F.obj p) (F.obj q) (F.obj t)) ⊗ₘ b d) ≫
          eComp V (F.obj p) (F.obj t) (G.obj t) := by
      change _ ≫ _ ≫ (f ⊗ₘ ((a q ⊗ₘ G.map q (k.obj d)) ≫ eComp V _ _ _)) ≫ _ = _
      rw [hq, ← whiskerLeft_comp_tensorHom_assoc, reassoc_of% hex, comp_three f f' (b d)]
    _ = (α_ Z P Q).hom ≫ Z ◁ m ≫
        ((a p ⊗ₘ G.map p t) ≫ eComp V (F.obj p) (G.obj p) (G.obj t)) := by
      change _ ≫ _ ≫ (((F.map p q ⊗ₘ F.map q t) ≫ _) ⊗ₘ b d) ≫ _ = _
      rw [← F.map_comp, ← whiskerRight_comp_tensorHom_assoc, ← braiding_naturality_right_assoc]
      change _ ≫ _ ≫ (β_ Z (p ⟶[V] k.obj d)).hom ≫
        (F.map p (k.obj d) ⊗ₘ b d) ≫ eComp V _ _ _ = _
      rw [← hp]
    _ = _ := by
      rw [whiskerLeft_comp_tensorHom_assoc]
      change _ ≫ (a p ⊗ₘ (eComp V p q t ≫ G.map p t)) ≫ _ = _
      rw [G.map_comp, comp_three (a p) g g']

private theorem liftOnRestriction {Z : V} (k : EnrichedFunctor V D E)
    (F G : EnrichedFunctor V E C) (a : ∀ p, Z ⟶ F.obj p ⟶[V] G.obj p)
    (b : ∀ d, Z ⟶ F.obj (k.obj d) ⟶[V] G.obj (k.obj d))
    (ha : ∀ p d,
      (a p ⊗ₘ G.map p (k.obj d)) ≫ eComp V _ _ _ =
        (β_ Z (p ⟶[V] k.obj d)).hom ≫ (F.map p (k.obj d) ⊗ₘ b d) ≫ eComp V _ _ _)
    (d : D) : a (k.obj d) = b d := by
  have h := congrArg (fun f ↦ (ρ_ Z).inv ≫ Z ◁ eId V (k.obj d) ≫ f) (ha (k.obj d) d)
  simp only [Category.assoc, braiding_naturality_right_assoc, braiding_tensorUnit_right,
    Iso.inv_hom_id_assoc, whiskerLeft_comp_tensorHom_assoc,
    whiskerRight_comp_tensorHom_assoc, F.map_id, G.map_id] at h
  rw [tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id] at h
  rw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id] at h
  exact h

private theorem restriction_isIso_of_presentations (k : EnrichedFunctor V D E)
    (F G : EnrichedFunctorCategory V E C)
    (hg : ∀ p, IsLimit (mapCone G.toEnrichedFunctor (intrinsicCone k p))) :
    IsIso ((EnrichedPointwise.restriction k).map F G) := by
  let R := EnrichedPointwise.restriction (K := C) k
  let F' := F.toEnrichedFunctor
  let G' := G.toEnrichedFunctor
  let Z := NaturalHom.obj (k.comp V F') (k.comp V G')
  let b := NaturalHom.π (k.comp V F') (k.comp V G')
  choose a ha using fun p ↦ liftToLimit k F' G'
    (NaturalHom.naturality (k.comp V F') (k.comp V G')) p (hg p)
  let l : Z ⟶ NaturalHom.obj F' G' := NaturalHom.lift a
    (naturality_on_weighted_vertices k F' G' a b ha hg)
  have ha' d : a (k.obj d) = b d := liftOnRestriction k F' G' a b ha d
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply NaturalHom.hom_ext
    intro p
    let s : NaturalHom.obj F' G' ⟶ Z := R.map F G
    have hl : s ≫ l ≫ NaturalHom.π F' G' p = s ≫ a p := by
      rw [NaturalHom.lift_π]
    change (s ≫ l) ≫ NaturalHom.π F' G' p = (𝟙 _) ≫ NaturalHom.π F' G' p
    rw [Category.assoc, hl, Category.id_comp]
    apply mappedIntrinsic_ext k G' p (F'.obj p) (hg p)
    intro d
    have h := congrArg (fun f ↦ (s ▷ (p ⟶[V] k.obj d)) ≫ f) (ha p d)
    have hs := EnrichedPointwise.restriction_map_π k F G d
    change s ≫ b d = _ at hs
    change (s ▷ (p ⟶[V] k.obj d)) ≫ (a p ⊗ₘ G'.map p (k.obj d)) ≫ eComp V _ _ _ =
      (s ▷ (p ⟶[V] k.obj d)) ≫ (β_ Z (p ⟶[V] k.obj d)).hom ≫
        (F'.map p (k.obj d) ⊗ₘ b d) ≫ eComp V _ _ _ at h
    rw [whiskerRight_comp_tensorHom_assoc, braiding_naturality_left_assoc,
      whiskerLeft_comp_tensorHom_assoc, hs] at h
    exact h.trans (NaturalHom.naturality F' G' p (k.obj d))
  · apply NaturalHom.hom_ext
    intro d
    change (l ≫ R.map F G) ≫ NaturalHom.π (k.comp V F') (k.comp V G') d =
      (𝟙 _) ≫ NaturalHom.π (k.comp V F') (k.comp V G') d
    rw [Category.assoc]
    have h : R.map F G ≫ NaturalHom.π (k.comp V F') (k.comp V G') d =
        NaturalHom.π F' G' (k.obj d) := EnrichedPointwise.restriction_map_π k F G d
    rw [h, NaturalHom.lift_π, ha', Category.id_comp]

end NaturalFamilies

section EvaluationAtRepresentables

variable [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D]
  {C : Type a} [EnrichedCategory V C]

open private Compatible intoSection contractIndex from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightClass
open private postcomp_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics

private abbrev representableWeights : EnrichedFunctor V D (EnrichedFunctorCategory V D V)ᵒᵖ :=
  contractIndex (opposite (covariantEmbedding (V := V) (D := D)))

private theorem representable_compatible (H : EnrichedFunctor V D Cᵒᵖ) :
    Compatible representableWeights H H (fun d ↦ WeightClass.representableFamily H d) := by
  intro d e
  let c (d : D) := WeightClass.representableFamily H d
  let A := StrictEnrichedFunctor.of (homFrom (V := V) d)
  let B := StrictEnrichedFunctor.of (homFrom (V := V) e)
  let S := sectionsFunctor H
  let x := (H.obj d).unop
  let y := (H.obj e).unop
  change H.map d e ≫ comparison (c e) x =
    (covariantEmbedding.map (Opposite.op e) (Opposite.op d)) ≫
      enrichedPostcomp B (NaturalHom.strictEquiv _ _ (c d))
  apply NaturalHom.hom_ext
  intro z
  have hc := comparison_spec (c e) x z
  change comparison (c e) x ≫ NaturalHom.π (homFrom e) (sections H x) z = _ at hc
  rw [Category.assoc, hc, Category.assoc]
  change _ = covariantEmbedding.map (Opposite.op e) (Opposite.op d) ≫
    eHomWhiskerLeft V B (show A ⟶ S.obj x from c d) ≫ NaturalHom.π _ _ z
  rw [postcomp_π]
  have hY := covariantYoneda_map_proj (V := V) (Opposite.op e) (Opposite.op d) z
  change covariantEmbedding.map (Opposite.op e) (Opposite.op d) ≫
      NaturalHom.π (homFrom e) (homFrom d) z = curry (eComp V (Opposite.op z) (Opposite.op e) (Opposite.op d)) at hY
  rw [← Category.assoc (covariantEmbedding.map (Opposite.op e) (Opposite.op d)), hY]
  apply MonoidalClosed.uncurry_injective
  unfold component
  change uncurry (H.map d e ≫ curry (leg (c e) z ▷ (y ⟶[V] x) ≫ eComp V (H.obj z).unop y x)) =
    uncurry (curry (eComp V (Opposite.op z) (Opposite.op e) (Opposite.op d)) ≫
      (ihom _).map (leg (c d) z))
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    WeightClass.representableFamily_leg, WeightClass.representableFamily_leg]
  change (e ⟶[V] z) ◁ H.map d e ≫ H.map e z ▷ (y ⟶[V] x) ≫ eComp V (H.obj z).unop y x =
    eComp V (Opposite.op z) (Opposite.op e) (Opposite.op d) ≫ H.map d z
  let f : (d ⟶[V] e) ⟶ (y ⟶[V] x) := H.map d e
  let g : (e ⟶[V] z) ⟶ ((H.obj z).unop ⟶[V] y) := H.map e z
  have h := H.map_comp d e z
  simp only [eComp_op_eq, Category.assoc] at h ⊢
  change (e ⟶[V] z) ◁ f ≫ g ▷ (y ⟶[V] x) ≫ eComp V (H.obj z).unop y x = _
  rw [← tensorHom_def'_assoc, h]
  change _ = (β_ (e ⟶[V] z) (d ⟶[V] e)).hom ≫ (f ⊗ₘ g) ≫
    (β_ (y ⟶[V] x) ((H.obj z).unop ⟶[V] y)).hom ≫ eComp V (H.obj z).unop y x
  rw [braiding_naturality_assoc, SymmetricCategory.symmetry_assoc]

private theorem precomp_changeWeight
    {W U : EnrichedFunctor V D V} {H : EnrichedFunctor V D Cᵒᵖ} {x : C}
    (c : SectionCone W H x) (a : StrictEnrichedFunctor.of U ⟶ StrictEnrichedFunctor.of W) (y : C) :
    comparison (changeWeight c a) y = comparison c y ≫
      eHomWhiskerRight V a ((sectionsFunctor H).obj y) := by
  let S := sectionsFunctor H
  let c' : StrictEnrichedFunctor.of W ⟶ S.obj x := c
  change S.map x y ≫ eHomWhiskerRight V (a ≫ c') (S.obj y) = _
  rw [eHomWhiskerRight_comp]
  change _ = (S.map x y ≫ eHomWhiskerRight V c' (S.obj y)) ≫ eHomWhiskerRight V a (S.obj y)
  rw [Category.assoc]

private def changeOfWeight
    {T T' : EnrichedFunctor V D (EnrichedFunctorCategory V D V)ᵒᵖ}
    (θ : StrictNatIso T T') (d : D) : (T.obj d).unop ≅ (T'.obj d).unop :=
  (ForgetEnrichment.equivFunctor V (EnrichedFunctorCategory V D V)).mapIso
    (((forgetEnrichmentOppositeEquivalence V (EnrichedFunctorCategory V D V)).functor.mapIso
      (isoApp θ d)).unop.symm)

private theorem compatible_changeWeight
    {T T' : EnrichedFunctor V D (EnrichedFunctorCategory V D V)ᵒᵖ}
    {H G : EnrichedFunctor V D Cᵒᵖ}
    (θ : StrictNatIso T T')
    (c : ∀ d, SectionCone (T'.obj d).unop.toEnrichedFunctor H (G.obj d).unop)
    (hc : Compatible T' H G c) :
    Compatible T H G (fun d ↦ changeWeight (c d) (changeOfWeight θ d).hom) := by
  intro d e
  let S := sectionsFunctor H
  let cd : (T'.obj d).unop ⟶ S.obj (G.obj d).unop := c d
  let ad := (changeOfWeight θ d).hom
  let ae := (changeOfWeight θ e).hom
  change G.map d e ≫ comparison (changeWeight (c e) ae) (G.obj d).unop =
    T.map d e ≫ eHomWhiskerLeft V (T.obj e).unop (ad ≫ cd)
  rw [precomp_changeWeight, ← Category.assoc, hc d e]
  change (T'.map d e ≫ eHomWhiskerLeft V (T'.obj e).unop cd) ≫
      eHomWhiskerRight V ae (S.obj (G.obj d).unop) = _
  rw [Category.assoc, eHom_whisker_exchange]
  have h := θ.inv.naturality_hom d e
  change T'.map d e ≫ enrichedPostcomp (D := (EnrichedFunctorCategory V D V)ᵒᵖ)
      (Opposite.op (T'.obj d).unop) (θ.inv.app e) =
    T.map d e ≫ enrichedPrecomp (D := (EnrichedFunctorCategory V D V)ᵒᵖ)
      (θ.inv.app d) (Opposite.op (T.obj e).unop) at h
  rw [opposite_postcomp (T.obj e).unop (T'.obj e).unop (T'.obj d).unop (θ.inv.app e),
    opposite_precomp (T.obj d).unop (T'.obj d).unop (T.obj e).unop (θ.inv.app d)] at h
  have hA (j : D) : eHomEquiv V (changeOfWeight θ j).hom = θ.inv.app j := by
    unfold changeOfWeight
    exact Equiv.apply_symm_apply _ _
  have he : eHomWhiskerRight V ae (T'.obj d).unop =
      enrichedPrecomp (X := (T.obj e).unop) (Y := (T'.obj e).unop) (θ.inv.app e) (T'.obj d).unop := by
    change _ = _
    unfold eHomWhiskerRight
    rw [hA]
    rfl
  have hd : eHomWhiskerLeft V (T.obj e).unop ad =
      enrichedPostcomp (T.obj e).unop (Y := (T.obj d).unop) (Z := (T'.obj d).unop) (θ.inv.app d) := by
    unfold eHomWhiskerLeft
    rw [hA]
    rfl
  rw [he, ← Category.assoc, h, ← hd, Category.assoc, ← eHomWhiskerLeft_comp]

private def sectionArrow (H : EnrichedFunctor V D Cᵒᵖ) {y y' : C}
    (e : ForgetEnrichment.of V y ⟶ ForgetEnrichment.of V y') :
    (sectionsFunctor H).obj y ⟶ (sectionsFunctor H).obj y' :=
  (eHomEquiv V).symm (ForgetEnrichment.homTo V e ≫ (sectionsFunctor H).map y y')

private theorem comparison_whiskerLeft {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D Cᵒᵖ} {x y y' : C}
    (c : SectionCone W H x) (e : ForgetEnrichment.of V y ⟶ ForgetEnrichment.of V y') :
    eHomWhiskerLeft V (ForgetEnrichment.of V x) e ≫ comparison c y' =
      comparison c y ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of W) (sectionArrow H e) := by
  let S := sectionsFunctor H
  let c' : StrictEnrichedFunctor.of W ⟶ S.obj x := c
  let e' := sectionArrow H e
  have he : eHomEquiv V e' = ForgetEnrichment.homTo V e ≫ S.map y y' :=
    (eHomEquiv V).apply_symm_apply _
  have hs : eHomWhiskerLeft V (ForgetEnrichment.of V x) e ≫ S.map x y' =
      S.map x y ≫ eHomWhiskerLeft V (S.obj x) e' := by
    have h := map_postcomp S x (ForgetEnrichment.homTo V e)
    change _ = S.map x y ≫
      (ρ_ (S.obj x ⟶[V] S.obj y)).inv ≫ _ ◁ (ForgetEnrichment.homTo V e ≫ S.map y y') ≫
        eComp V (S.obj x) (S.obj y) (S.obj y') at h
    rw [← he] at h
    exact h
  change eHomWhiskerLeft V (ForgetEnrichment.of V x) e ≫
      (S.map x y' ≫ eHomWhiskerRight V c' (S.obj y')) =
    (S.map x y ≫ eHomWhiskerRight V c' (S.obj y)) ≫ eHomWhiskerLeft V _ e'
  rw [← Category.assoc, hs, Category.assoc, Category.assoc, eHom_whisker_exchange]

private theorem compatible_changeVertex
    {T : EnrichedFunctor V D (EnrichedFunctorCategory V D V)ᵒᵖ}
    {H G G' : EnrichedFunctor V D Cᵒᵖ}
    (c : ∀ d, SectionCone (T.obj d).unop.toEnrichedFunctor H (G.obj d).unop)
    (c' : ∀ d, SectionCone (T.obj d).unop.toEnrichedFunctor H (G'.obj d).unop)
    (u : ∀ d, ForgetEnrichment.of V (G.obj d).unop ⟶ ForgetEnrichment.of V (G'.obj d).unop)
    (hu : ∀ d, changeVertex (c d) (u d) = c' d)
    (hc : Compatible T H G c) (hc' : Compatible T H G' c')
    (h : ∀ d, IsUniversal (c d)) (d e : D) :
    G'.map d e ≫ eHomWhiskerRight V (u e) (ForgetEnrichment.of V (G'.obj d).unop) =
      G.map d e ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (G.obj e).unop) (u d) := by
  let S := sectionsFunctor H
  letI := (isUniversal_iff _).1 (h e) (G'.obj d).unop
  apply (cancel_mono (comparison (c e) (G'.obj d).unop)).1
  have hl := comparison_changeVertex (c e) (u e) (G'.obj d).unop
  rw [hu e] at hl
  simp only [Category.assoc]
  rw [← hl, hc' d e, comparison_whiskerLeft, ← Category.assoc, hc d e]
  let a : (T.obj d).unop ⟶ S.obj (G.obj d).unop := c d
  let b : (T.obj d).unop ⟶ S.obj (G'.obj d).unop := c' d
  let u' := sectionArrow H (u d)
  have he : a ≫ u' = b := hu d
  change T.map d e ≫ eHomWhiskerLeft V (T.obj e).unop b =
    (T.map d e ≫ eHomWhiskerLeft V (T.obj e).unop a) ≫ eHomWhiskerLeft V (T.obj e).unop u'
  rw [Category.assoc, ← eHomWhiskerLeft_comp, he]

variable {Φ : WeightClass.{w,v,i} V}
variable (X : Completion Φ D (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)))

local instance : EnrichedCategory V X.presentation.Carrier :=
  X.presentation.enrichment NaturalHom.pointwiseOperations
local instance : EnrichedCategory V X.LimitCategory := X.limitEnrichment

private def weightComparison :
    StrictNatIso (ambientDiagram X.presentation X.k) representableWeights := by
  let Y := liftedYoneda X
  let e := contractIso (oppositeNatIso X.factorization)
  have hL : contractIndex (opposite Y) = ambientDiagram X.presentation X.k := by
    refine EnrichedFunctor.ext V (F := contractIndex (opposite Y))
      (G := ambientDiagram X.presentation X.k) (fun _ ↦ rfl) ?_
    intro x y
    change (X.k.map x y ≫ 𝟙 _) ≫ eqToHom _ = X.k.map x y
    simp only [eqToHom_refl, Category.comp_id]
  have hY : contractIndex (opposite X.yoneda) = representableWeights :=
    congrArg (fun f ↦ contractIndex (opposite f))
      (yoneda_unique (Y := X.yoneda) X.isYoneda)
  have e' : StrictNatIso representableWeights (ambientDiagram X.presentation X.k) := hY ▸ hL ▸ e
  exact ⟨e'.inv, e'.hom, e'.inv_hom_id, e'.hom_inv_id⟩

private theorem extensionRestrictionIso (f : EnrichedFunctor V D C) (L : ExtensionLimits X f) :
    Nonempty (StrictNatIso f (X.k.comp V (extend X f L))) := by
  let Z := X.k.comp V (extend X f L)
  let T := ambientDiagram X.presentation X.k
  let H := doubleOpposite f
  let G := doubleOpposite Z
  let c (d : D) : SectionCone (T.obj d).unop.toEnrichedFunctor H (G.obj d).unop :=
    L.family (X.k.obj d)
  let θ := weightComparison X
  let w (d : D) := WeightClass.representableFamily H d
  let c' (d : D) : SectionCone (T.obj d).unop.toEnrichedFunctor H (H.obj d).unop :=
    changeWeight (w d) (changeOfWeight θ d).hom
  have hc' := compatible_changeWeight θ w (representable_compatible H)
  have hu' (d : D) : IsUniversal (c' d) := isUniversal_changeWeight (w d) (changeOfWeight θ d)
    (WeightClass.isUniversal_representableFamily H d)
  have hc : Compatible T H G c := extendedCompatible X L X.k
  have hv d := EnrichedPointwise.universalVertexIso (c d) (L.universal (X.k.obj d)) (c' d) (hu' d)
  choose u hu using hv
  have hn := compatible_changeVertex c c' (fun d ↦ (u d).hom) hu hc hc'
    (fun d ↦ L.universal (X.k.obj d))
  let e (d : D) : ForgetEnrichment.of V (f.obj d) ≅ ForgetEnrichment.of V (Z.obj d) :=
    ((forgetEnrichmentOppositeEquivalence V C).functor.mapIso (u d)).unop
  let α : StrictNatTrans f Z := {
    app d := ForgetEnrichment.homTo V (e d).hom
    naturality := by
      intro d j
      have h := hn d j
      let a := ForgetEnrichment.homTo V (e d).hom
      let b := ForgetEnrichment.homTo V (e j).hom
      change f.map d j ≫ enrichedPrecomp (D := Cᵒᵖ) (X := Opposite.op (Z.obj j))
          (Y := Opposite.op (f.obj j)) b (Opposite.op (f.obj d)) =
        Z.map d j ≫ enrichedPostcomp (D := Cᵒᵖ) (Opposite.op (Z.obj j))
          (Y := Opposite.op (Z.obj d)) (Z := Opposite.op (f.obj d)) a at h
      rw [opposite_postcomp, opposite_precomp] at h
      exact h }
  exact ⟨strictIsoOfIsoComponents α e (fun _ ↦ rfl)⟩

end EvaluationAtRepresentables

section Equivalence

open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics

private def forgetFullyFaithful (F : EnrichedFunctor V A B) (hF : EnrichedFullyFaithful F) :
    F.forget.FullyFaithful where
  preimage {x y} f :=
    letI := hF (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
    ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫
      inv (F.map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)))
  map_preimage {x y} f := by
    letI := hF (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
    change ForgetEnrichment.homOf V ((ForgetEnrichment.homTo V f ≫
      inv (F.map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y))) ≫
        F.map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)) = f
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ForgetEnrichment.homOf_homTo]
  preimage_map {x y} f := by
    letI := hF (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)
    change ForgetEnrichment.homOf V ((ForgetEnrichment.homTo V f ≫
      F.map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y)) ≫
        inv (F.map (ForgetEnrichment.to V x) (ForgetEnrichment.to V y))) = f
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, ForgetEnrichment.homOf_homTo]

private def liftTransformation
    (F : EnrichedFunctor V A B) (hF : EnrichedFullyFaithful F)
    {D : Type*} [EnrichedCategory V D] {P Q : EnrichedFunctor V D A}
    (α : StrictNatTrans (P.comp V F) (Q.comp V F)) : StrictNatTrans P Q where
  app d :=
    letI := hF (P.obj d) (Q.obj d)
    α.app d ≫ inv (F.map (P.obj d) (Q.obj d))
  naturality d e := by
    letI := hF (P.obj d) (Q.obj e)
    letI := hF (P.obj d) (Q.obj d)
    letI := hF (P.obj e) (Q.obj e)
    change P.map d e ≫ enrichedPostcomp (P.obj d) (α.app e ≫ inv (F.map (P.obj e) (Q.obj e))) =
      Q.map d e ≫ enrichedPrecomp (α.app d ≫ inv (F.map (P.obj d) (Q.obj d))) (Q.obj e)
    apply (cancel_mono (F.map (P.obj d) (Q.obj e))).1
    rw [Category.assoc, Category.assoc, map_postcomp, map_precomp]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h := α.naturality_hom d e
    simpa only [EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj, Category.assoc] using! h

private def liftNaturalIso
    (F : EnrichedFunctor V A B) (hF : EnrichedFullyFaithful F)
    {D : Type*} [EnrichedCategory V D] {P Q : EnrichedFunctor V D A}
    (α : StrictNatIso (P.comp V F) (Q.comp V F)) : StrictNatIso P Q :=
  strictIsoOfIsoComponents (liftTransformation F hF α.hom)
    (fun d ↦ (forgetFullyFaithful F hF).preimageIso (isoApp α d)) (fun _ ↦ rfl)

private def equivalenceFromRepresentatives (F : EnrichedFunctor V A B)
    (hF : EnrichedFullyFaithful F) (s : B → A)
    (e : ∀ b, ForgetEnrichment.of V (F.obj (s b)) ≅ ForgetEnrichment.of V b) :
    EnrichedEquivalence V A B := by
  let F' := conjugate (EnrichedFunctor.id V B) (F.obj ∘ s) (fun b ↦ (e b).symm)
  letI (x y : B) := hF (s x) (s y)
  let G : EnrichedFunctor V B A := {
    obj := s
    map x y := F'.map x y ≫ inv (F.map (s x) (s y))
    map_id x := by
      apply (cancel_mono (F.map (s x) (s x))).1
      rw [F.map_id, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, F'.map_id]
      rfl
    map_comp x y z := by
      apply (cancel_mono (F.map (s x) (s z))).1
      rw [Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        F'.map_comp, F.map_comp]
      rw [tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rfl }
  have hG : G.comp V F = F' := by
    refine EnrichedFunctor.ext V (F := G.comp V F) (G := F') (fun _ ↦ rfl) ?_
    intro x y
    change ((F'.map x y ≫ inv (F.map (s x) (s y))) ≫ F.map (s x) (s y)) ≫ eqToHom _ = _
    simp only [Category.assoc, IsIso.inv_hom_id, eqToHom_refl, Category.comp_id]
  have hcou : StrictNatIso (EnrichedFunctor.id V B) (G.comp V F) :=
    hG.symm ▸ conjugateIso (EnrichedFunctor.id V B) (F.obj ∘ s) (fun b ↦ (e b).symm)
  let h : StrictNatIso ((EnrichedFunctor.id V A).comp V F) ((F.comp V G).comp V F) := by
    let P := (EnrichedFunctor.id V A).comp V F
    let Q := (F.comp V G).comp V F
    have heP : F.comp V (EnrichedFunctor.id V B) = P := by
      refine EnrichedFunctor.ext V (F := F.comp V (EnrichedFunctor.id V B)) (G := P)
        (fun _ ↦ rfl) ?_
      intro x y
      change (F.map x y ≫ 𝟙 _) ≫ eqToHom _ = (𝟙 _) ≫ F.map x y
      simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
    have heQ : F.comp V (G.comp V F) = Q := by
      refine EnrichedFunctor.ext V (F := F.comp V (G.comp V F)) (G := Q) (fun _ ↦ rfl) ?_
      intro x y
      change (F.map x y ≫ G.map (F.obj x) (F.obj y) ≫ F.map _ _) ≫ eqToHom _ =
        (F.map x y ≫ G.map (F.obj x) (F.obj y)) ≫ F.map _ _
      simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    have hcomp {U W M : EnrichedFunctor V B B} (b : StrictNatTrans U W) (c : StrictNatTrans W M) :
        EnrichedBasicsSpec.comp (EnrichedBasicsSpec.whiskerLeft F b) (EnrichedBasicsSpec.whiskerLeft F c) =
          EnrichedBasicsSpec.whiskerLeft F (EnrichedBasicsSpec.comp b c) := by
      ext x
      rfl
    have hi : StrictNatIso (F.comp V (EnrichedFunctor.id V B)) (F.comp V (G.comp V F)) :=
      ⟨EnrichedBasicsSpec.whiskerLeft F hcou.hom, EnrichedBasicsSpec.whiskerLeft F hcou.inv,
        by rw [hcomp, hcou.hom_inv_id]; rfl, by rw [hcomp, hcou.inv_hom_id]; rfl⟩
    change StrictNatIso P Q
    exact heP ▸ heQ ▸ hi
  exact ⟨F, G, liftNaturalIso F hF h, ⟨hcou.inv, hcou.hom, hcou.inv_hom_id, hcou.hom_inv_id⟩⟩

end Equivalence

section UniversalProperty

variable [EnrichedBase.{w,v,i} V]
  {D : Type i} [EnrichedCategory V D] {C : Type a} [EnrichedCategory V C]
  {Φ : WeightClass.{w,v,i} V}
variable (X : Completion Φ D (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)))

local instance : EnrichedCategory V X.LimitCategory := X.limitEnrichment

local notation "opsD" => (NaturalHom.pointwiseOperations (V := V) (D := D) (C := C))
local notation "opsX" => (NaturalHom.pointwiseOperations (V := V) (D := X.LimitCategory) (C := C))

private theorem restriction_fullyFaithful (hs : WeightClass.Saturated Φ) :
    letI := continuousEnrichment (Φ := Φ) opsX
    letI := functorEnrichment opsD
    EnrichedFullyFaithful (restrictContinuous (C := C) (Φ := Φ) X.k) := by
  intro F G
  change IsIso (𝟙 _ ≫ (EnrichedPointwise.restriction X.k).map F.obj G.obj)
  rw [Category.id_comp]
  apply restriction_isIso_of_presentations
  intro p
  obtain ⟨hm, hc⟩ := intrinsicPresentation X hs p
  exact (preservesLimit_iff _ _ _).1 (G.property _ hm X.k) p _ hc

/-- The enriched universal property of the free completion, with the inverse
given on objects by the corresponding weighted limits. -/
theorem restrictionEquivalence : RestrictionEquivalence.{w,v,i,a} := by
  intro V _ _ _ D _ Φ operations X hs C _ hC baseOps completionOps
  cases operations_unique operations
  cases operations_unique baseOps
  cases operations_unique completionOps
  letI := X.limitEnrichment
  letI := functorEnrichment (NaturalHom.pointwiseOperations (V := V) (D := D) (C := C))
  letI := continuousEnrichment (Φ := Φ)
    (NaturalHom.pointwiseOperations (V := V) (D := X.LimitCategory) (C := C))
  let R := restrictContinuous (C := C) (Φ := Φ) X.k
  let L (F : EnrichedFunctorCategory V D C) := chooseLimits X F.toEnrichedFunctor hs hC
  let s (F : EnrichedFunctorCategory V D C) : ContinuousFunctors Φ X.LimitCategory C :=
    ⟨StrictEnrichedFunctor.of (extend X F.toEnrichedFunctor (L F)), extend_continuous X (L F)⟩
  let η (F : EnrichedFunctorCategory V D C) :=
    Nonempty.some (extensionRestrictionIso X F.toEnrichedFunctor (L F))
  let e (F : EnrichedFunctorCategory V D C) :
      ForgetEnrichment.of V (R.obj (s F)) ≅ ForgetEnrichment.of V F :=
    (ForgetEnrichment.equivInverse V (EnrichedFunctorCategory V D C)).mapIso (η F).toIso.symm
  let equiv := equivalenceFromRepresentatives R (restriction_fullyFaithful X hs) s e
  refine ⟨equiv, fun _ ↦ rfl, fun F G d ↦ heq_of_eq (restrictContinuous_proj X.k F G d), ?_⟩
  intro F p
  exact ⟨(L F).family p, (L F).universal p⟩

end UniversalProperty

end TopicsUA.FreeWeightedCompletion

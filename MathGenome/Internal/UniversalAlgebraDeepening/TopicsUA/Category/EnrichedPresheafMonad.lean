import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedPresheafMonad
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedChangeOfIndex
/-! The comparison for the enriched presheaf monad. -/

noncomputable section

namespace TopicsUA.EnrichedPresheafMonad

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open MonoidalClosed (curry curry' uncurry uncurry')
open EnrichedNaturalHomSpec (Presheaf PointwiseOperations homObj proj)
open EnrichedChangeOfIndexSpec EnrichedPresheafMonadSpec
open WeightedLimitsSpec (uncurry_enriched_comp homTo)
open EnrichedMonadSpec (appHom AlgebraData AlgebraOperations)
open EnrichedTensorCoendSpec (ι coend)


attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

section Closed
universe w v

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V]

private theorem uncurry_transport {X X' Y Y' Z : V} (hx : X = X') (hy : Y = Y')
    {f : Z ⟶ (ihom X).obj Y} {g : Z ⟶ (ihom X').obj Y'} (h : HEq f g) :
    uncurry f ≫ eqToHom hy = eqToHom hx ▷ Z ≫ uncurry g := by
  subst X' Y'
  cases h
  simp

private theorem uncurry'_transport {X X' Y Y' : V} (hx : X = X') (hy : Y = Y')
    {f : 𝟙_ V ⟶ (ihom X).obj Y} {g : 𝟙_ V ⟶ (ihom X').obj Y'} (h : HEq f g) :
    uncurry' f ≫ eqToHom hy = eqToHom hx ≫ uncurry' g := by
  subst X' Y'
  cases h
  simp

private theorem uncurry_precomp {Z X Y T : V} (a : X ⟶ Y)
    (f : Z ⟶ (ihom Y).obj T) :
    uncurry (f ≫ enrichedPrecomp (curry' a) T) = a ▷ Z ≫ uncurry f := by
  change uncurry (f ≫ (λ_ _).inv ≫ curry' a ▷ (ihom Y).obj T ≫ eComp V X Y T) = _
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc,
    MonoidalClosed.uncurry_natural_left, uncurry_enriched_comp,
    MonoidalClosed.curry', MonoidalClosed.uncurry_curry, comp_whiskerRight]
  monoidal

private theorem uncurry_postcomp {Z X Y T : V} (a : Y ⟶ T)
    (f : Z ⟶ (ihom X).obj Y) :
    uncurry (f ≫ enrichedPostcomp X (curry' a)) = uncurry f ≫ a := by
  change uncurry (f ≫ (ρ_ _).inv ≫ (ihom X).obj Y ◁ curry' a ≫ eComp V X Y T) = _
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    MonoidalClosed.uncurry_natural_left, uncurry_enriched_comp,
    MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  monoidal

private theorem uncurry'_id (X : V) : uncurry' (eId V X) = 𝟙 X := by
  rw [MonoidalClosed.uncurry', MonoidalClosed.enrichedCategorySelf_id,
    MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry, Iso.inv_hom_id]

/-- Substitution of a parameter on the tensor factor of a transposed map. -/
private theorem unit_substitution {P Q Z : V} (f : Z ⟶ (ihom P).obj Q)
    (t : 𝟙_ V ⟶ Z) (X : V) (g : X ⟶ P) :
    (ρ_ X).inv ≫ X ◁ t ≫ g ▷ Z ≫ uncurry f = g ≫ uncurry' (t ≫ f) := by
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

private def swap (P H Z : V) : (P ⊗ H) ⊗ Z ⟶ (P ⊗ Z) ⊗ H :=
  (α_ P H Z).hom ≫ P ◁ (β_ H Z).hom ≫ (α_ P Z H).inv

@[reassoc]
private theorem swap_natural (P H : V) {Z Z' : V} (f : Z ⟶ Z') :
    (P ⊗ H) ◁ f ≫ swap P H Z' = swap P H Z ≫ (P ◁ f) ▷ H := by
  simp only [swap, Category.assoc, associator_naturality_right_assoc]
  rw [← whiskerLeft_comp_assoc, braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle]

private theorem swap_unit {P H Z Q : V} (t : 𝟙_ V ⟶ Z)
    (f : Z ⟶ (ihom P).obj Q) :
    (ρ_ (P ⊗ H)).inv ≫ (P ⊗ H) ◁ t ≫
      (α_ P H Z).hom ≫ P ◁ (β_ H Z).hom ≫ (α_ P Z H).inv ≫ uncurry f ▷ H =
    uncurry' (t ≫ f) ▷ H := by
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left]
  simp only [comp_whiskerRight]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    braiding_naturality_right, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]
  have h : (ρ_ (P ⊗ H)).inv ≫ (α_ P H (𝟙_ V)).hom ≫ P ◁ (β_ H (𝟙_ V)).hom ≫
      (α_ P (𝟙_ V) H).inv = (ρ_ P).inv ▷ H := by
    rw [braiding_tensorUnit_right]
    monoidal
  rw [reassoc_of% h]

end Closed

section Presheaves
universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B}

local notation "eP" => EnrichedPointwiseSpec.enrichment

private theorem component_id {D : Type i} [EnrichedCategory V D]
    (ops : PointwiseOperations (V := V) (D := Dᵒᵖ) (C := V)) (W : Presheaf V D) (a : D) :
    letI := eP ops
    component ops (𝟙 (ForgetEnrichment.of V W)) a = 𝟙 _ := by
  letI := eP ops
  unfold component
  rw [ForgetEnrichment.homTo_id]
  change uncurry' (eId V W ≫ proj W.toEnrichedFunctor W.toEnrichedFunctor (Opposite.op a)) = _
  change uncurry' (ops.identity W ≫ proj W.toEnrichedFunctor W.toEnrichedFunctor (Opposite.op a)) = _
  rw [ops.identity_proj, uncurry'_id]

private theorem restriction_uncurry (R : RestrictionData opsA opsB j) {M N : Presheaf V B}
    {Z : V} :
    letI := eP opsA
    letI := eP opsB
    ∀ (f : Z ⟶ M ⟶[V] N) (a : A),
      uncurry ((f ≫ R.functor.map M N) ≫ proj (R.functor.obj M).toEnrichedFunctor
        (R.functor.obj N).toEnrichedFunctor (Opposite.op a)) ≫
        eqToHom (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq N)) =
      eqToHom (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq M)) ▷ Z ≫
        uncurry (f ≫ proj M.toEnrichedFunctor N.toEnrichedFunctor (Opposite.op (j.obj a))) := by
  letI := eP opsA
  letI := eP opsB
  intro f a
  apply uncurry_transport
  rw [Category.assoc]
  refine heq_comp rfl rfl ?_ HEq.rfl (R.map_proj M N a)
  exact congrArg₂ (fun X Y : V ↦ (ihom X).obj Y)
    (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq M))
    (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq N))

private theorem restriction_component (R : RestrictionData opsA opsB j) {M N : Presheaf V B} :
    letI := eP opsA
    letI := eP opsB
    ∀ (f : ForgetEnrichment.of V M ⟶ ForgetEnrichment.of V N) (a : A),
      component opsA (R.functor.forget.map f) a ≫
        eqToHom (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq N)) =
      eqToHom (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq M)) ≫
        component opsB f (j.obj a) := by
  letI := eP opsA
  letI := eP opsB
  intro f a
  unfold component
  simp only [EnrichedFunctor.forget_map, ForgetEnrichment.homTo_homOf]
  apply uncurry'_transport
  rw [Category.assoc]
  refine heq_comp rfl rfl ?_ HEq.rfl (R.map_proj M N a)
  exact congrArg₂ (fun X Y : V ↦ (ihom X).obj Y)
    (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq M))
    (congrArg (fun F ↦ F.obj (Opposite.op a)) (R.obj_eq N))

private theorem component_cast {F G G' : EnrichedFunctor V Aᵒᵖ V}
    (h : G = G') (f : 𝟙_ V ⟶ homObj F G) (a : A) :
    uncurry' (f ≫ proj F G (Opposite.op a)) ≫
      eqToHom (congrArg (fun H ↦ H.obj (Opposite.op a)) h) =
    uncurry' (f ≫ eqToHom (congrArg (homObj F) h) ≫ proj F G' (Opposite.op a)) := by
  subst G'
  simp

end Presheaves

set_option maxHeartbeats 1200000 in
theorem construction_conditional.{w, v, i}
    (_ : CovariantKanExtension.{w, v, i, i})
    (presheafAdjunction : PresheafAdjunction.{w, v, i})
    (_ : PresheafExtension.{w, v, i, i})
    (_ : WeightedYoneda.{w, v, i}) : Construction.{w, v, i} := by
  intro V _ _ _ A B _ _ opsA opsB j
  letI := EnrichedPointwiseSpec.enrichment opsA
  letI := EnrichedPointwiseSpec.enrichment opsB
  obtain ⟨L, R, p, hR, adj, hRmap, hLmap, hForward, hBackward⟩ :=
    presheafAdjunction opsA opsB j
  let uc := EnrichedAdjunction.toUnitCounit adj
  let S := uc.toEnrichedMonad
  let R' : RestrictionData opsA opsB j := ⟨R, hR, hRmap⟩
  let P : Presentation opsA opsB j := {
    left := L
    right := R'
    formula := p
    left_map := hLmap
    adjunction := adj
    unitCounit := uc
    adj_unit _ := rfl
    adj_counit _ := rfl
    monad := S
    functor_eq := rfl
    unit_eq := HEq.rfl
    mul_eq _ := HEq.rfl }
  let r (M : Presheaf V B) (a : A) :
      (R.obj M).toEnrichedFunctor.obj (Opposite.op a) = M.toEnrichedFunctor.obj (Opposite.op (j.obj a)) :=
    congrArg (fun F ↦ F.obj (Opposite.op a)) (hR M)
  have hι (W : Presheaf V A) (a b : A) :
      P.inclusion W a b ≫ eqToHom (r (L.obj W) a) = (p W).inclusion (j.obj a) b := by
    unfold Presentation.inclusion PointwiseFormula.inclusion
    rw [Category.assoc, eqToHom_trans]
  have hc (M : Presheaf V B) (b : B) (a : A) :
      (p (R.obj M)).inclusion b a ≫ component opsB (appHom uc.counit M) b =
        eqToHom (r M a) ▷ (b ⟶[V] j.obj a) ≫
          uncurry (M.toEnrichedFunctor.map (Opposite.op (j.obj a)) (Opposite.op b)) := by
    let W := R.obj M
    let e := congrArg (homObj W.toEnrichedFunctor) (hR M)
    let t : 𝟙_ V ⟶ homObj W.toEnrichedFunctor (restrict j M.toEnrichedFunctor) :=
      eId V W ≫ eqToHom e
    have ht : uncurry' (t ≫ proj W.toEnrichedFunctor (restrict j M.toEnrichedFunctor)
        (Opposite.op a)) = eqToHom (r M a) := by
      simp only [t, Category.assoc]
      rw [← component_cast (hR M)]
      change uncurry' (opsA.identity W ≫ proj _ _ _) ≫ _ = _
      rw [opsA.identity_proj, uncurry'_id, Category.id_comp]
    let f := eqToHom e.symm ≫ (adj.homIso W M).inv ≫
      proj (L.obj W).toEnrichedFunctor M.toEnrichedFunctor (Opposite.op b)
    have htf : t ≫ f = uc.counit.app M ≫
        proj (L.obj W).toEnrichedFunctor M.toEnrichedFunctor (Opposite.op b) := by
      change t ≫ f = (eId V W ≫ (adj.homIso W M).inv) ≫ _
      simp only [t, f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    calc
      _ = (ρ_ _).inv ≫ _ ◁ t ≫ (p W).inclusion b a ▷ _ ≫ uncurry f := by
        rw [unit_substitution, htf]
        rfl
      _ = _ := by
        have h := hBackward W M b a
        change (p W).inclusion b a ▷ _ ≫ uncurry f = _ at h
        rw [h, extendSummand, reassoc_of% swap_unit, ht]
  refine ⟨P, ⟨?_, ?_⟩⟩
  · intro W a
    apply (cancel_mono (eqToHom (r (L.obj W) a))).1
    change component opsA (appHom uc.unit W) a ≫ _ = _
    simp only [Category.assoc, hι]
    let M := L.obj W
    let e := congrArg (homObj W.toEnrichedFunctor) (hR M)
    let q := (adj.homIso W M).hom ≫ eqToHom e ≫
      proj W.toEnrichedFunctor (restrict j M.toEnrichedFunctor) (Opposite.op a)
    change uncurry' ((eId V M ≫ (adj.homIso W M).hom) ≫ proj _ _ _) ≫
      eqToHom (r M a) = insertUnit (p W) a
    rw [component_cast (hR M), Category.assoc (eId V M)]
    change uncurry' (eId V M ≫ q) = _
    have h := hForward W M a
    change uncurry q = insertUnit (p W) a ▷ _ ≫
      uncurry (proj M.toEnrichedFunctor M.toEnrichedFunctor (Opposite.op (j.obj a))) at h
    rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left, h]
    refine (unit_substitution (proj M.toEnrichedFunctor M.toEnrichedFunctor (Opposite.op (j.obj a)))
      (opsB.identity M) _ (insertUnit (p W) a)).trans ?_
    change insertUnit (p W) a ≫ uncurry' (opsB.identity M ≫ proj _ _ _) = _
    rw [opsB.identity_proj, uncurry'_id, Category.comp_id]
  · intro W a b c
    apply (cancel_mono (eqToHom (r (L.obj W) a))).1
    simp only [Category.assoc]
    change P.inclusion W b c ▷ (j.obj a ⟶[V] j.obj b) ≫ P.inclusion (S.functor.obj W) a b ≫
      component opsA (R.forget.map (appHom uc.counit (L.obj W))) a ≫ _ = _
    rw [restriction_component R' (appHom uc.counit (L.obj W)) a, ← Category.assoc
      (P.inclusion (S.functor.obj W) a b), hι, hc, ← comp_whiskerRight_assoc, hι]
    simp only [hι]
    simpa only [PointwiseFormula.inclusion, homTo, WeightedLimitsSpec.homFrom,
      MonoidalClosed.uncurry_curry, eComp_op_eq, Category.assoc] using!
        (p W).action (j.obj b) (j.obj a) c

section Summands

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j)

local notation "eP" => EnrichedPointwiseSpec.enrichment

private theorem left_map_param (W U : Presheaf V A) {Z : V} (f : Z ⟶ homObj W.toEnrichedFunctor U.toEnrichedFunctor) (b : B) (a : A) :
    letI := eP opsA
    letI := eP opsB
    (P.formula W).inclusion b a ▷ Z ≫
      uncurry ((f ≫ P.left.map W U) ≫ proj (P.left.obj W).toEnrichedFunctor (P.left.obj U).toEnrichedFunctor (Opposite.op b)) =
      swap (W.toEnrichedFunctor.obj (Opposite.op a)) (b ⟶[V] j.obj a) Z ≫
        uncurry (f ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ▷ (b ⟶[V] j.obj a) ≫ (P.formula U).inclusion b a := by
  letI := eP opsA
  letI := eP opsB
  have h : (P.formula W).inclusion b a ▷ homObj W.toEnrichedFunctor U.toEnrichedFunctor ≫
        uncurry (P.left.map W U ≫ proj (P.left.obj W).toEnrichedFunctor (P.left.obj U).toEnrichedFunctor (Opposite.op b)) =
      swap (W.toEnrichedFunctor.obj (Opposite.op a)) (b ⟶[V] j.obj a) (homObj W.toEnrichedFunctor U.toEnrichedFunctor) ≫
        uncurry (proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ▷ (b ⟶[V] j.obj a) ≫ (P.formula U).inclusion b a :=
    by simpa only [swap, Category.assoc] using! P.left_map W U b a
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, ← whisker_exchange_assoc, h,
    swap_natural_assoc, MonoidalClosed.uncurry_natural_left, comp_whiskerRight_assoc]

private theorem functor_map_transport {Z : V}
    (F G : letI := eP opsA; EnrichedFunctor V (Presheaf V A) (Presheaf V A))
    (h : F = G) (W U : Presheaf V A) (f : Z ⟶ homObj W.toEnrichedFunctor U.toEnrichedFunctor) (a : A) :
    letI := eP opsA
    uncurry ((f ≫ F.map W U) ≫ proj (F.obj W).toEnrichedFunctor (F.obj U).toEnrichedFunctor (Opposite.op a)) ≫
      eqToHom (congrArg (fun K ↦ (K.obj U).toEnrichedFunctor.obj (Opposite.op a)) h) =
    eqToHom (congrArg (fun K ↦ (K.obj W).toEnrichedFunctor.obj (Opposite.op a)) h) ▷ Z ≫
      uncurry ((f ≫ G.map W U) ≫ proj (G.obj W).toEnrichedFunctor (G.obj U).toEnrichedFunctor (Opposite.op a)) := by
  subst G
  simp

private theorem atImage (W : Presheaf V A) (a : A) :
    letI := eP opsA
    letI := eP opsB
    (P.monad.functor.obj W).toEnrichedFunctor.obj (Opposite.op a) =
      (P.left.obj W).toEnrichedFunctor.obj (Opposite.op (j.obj a)) := by
  letI := eP opsA
  letI := eP opsB
  exact (congrArg (fun K ↦ (K.obj W).toEnrichedFunctor.obj (Opposite.op a)) P.functor_eq).trans
    (congrArg (fun F ↦ F.obj (Opposite.op a)) (P.right.obj_eq (P.left.obj W)))

private theorem inclusion_atImage (W : Presheaf V A) (a b : A) :
    P.inclusion W a b ≫ eqToHom (atImage P W a) = (P.formula W).inclusion (j.obj a) b := by
  unfold Presentation.inclusion PointwiseFormula.inclusion
  rw [Category.assoc, eqToHom_trans]

/-- The endofunctor acts on arbitrary parameters by applying the parameterized
component on the weight factor of each summand. -/
private theorem monad_map_summand (W U : Presheaf V A) {Z : V} (f : Z ⟶ homObj W.toEnrichedFunctor U.toEnrichedFunctor) (a b : A) :
    letI := eP opsA
    P.inclusion W a b ▷ Z ≫ uncurry ((f ≫ P.monad.functor.map W U) ≫
      proj (P.monad.functor.obj W).toEnrichedFunctor (P.monad.functor.obj U).toEnrichedFunctor (Opposite.op a)) =
    swap (W.toEnrichedFunctor.obj (Opposite.op b)) (j.obj a ⟶[V] j.obj b) Z ≫
      uncurry (f ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op b)) ▷ (j.obj a ⟶[V] j.obj b) ≫ P.inclusion U a b := by
  letI := eP opsA
  letI := eP opsB
  let L := P.left
  let R := P.right.functor
  let G := L.comp V R
  have h (X : Presheaf V A) :
      eqToHom (atImage P X a) =
      eqToHom (congrArg (fun K ↦ (K.obj X).toEnrichedFunctor.obj (Opposite.op a)) P.functor_eq) ≫
        eqToHom (congrArg (fun F ↦ F.obj (Opposite.op a)) (P.right.obj_eq (L.obj X))) := by
    rw [eqToHom_trans]
  have hm : uncurry ((f ≫ P.monad.functor.map W U) ≫
      proj (P.monad.functor.obj W).toEnrichedFunctor (P.monad.functor.obj U).toEnrichedFunctor (Opposite.op a)) ≫
      eqToHom (atImage P U a) =
      eqToHom (atImage P W a) ▷ Z ≫
        uncurry (((f ≫ L.map W U)) ≫ proj (L.obj W).toEnrichedFunctor (L.obj U).toEnrichedFunctor (Opposite.op (j.obj a))) := by
    rw [h U, ← Category.assoc, functor_map_transport P.monad.functor G P.functor_eq,
      Category.assoc]
    have hr := restriction_uncurry P.right (f ≫ L.map W U) a
    let e := congrArg (fun K ↦ (K.obj W).toEnrichedFunctor.obj (Opposite.op a)) P.functor_eq
    calc
      _ = eqToHom e ▷ Z ≫ eqToHom (congrArg (fun F ↦ F.obj (Opposite.op a))
            (P.right.obj_eq (L.obj W))) ▷ Z ≫
          uncurry ((f ≫ L.map W U) ≫ proj (L.obj W).toEnrichedFunctor
            (L.obj U).toEnrichedFunctor (Opposite.op (j.obj a))) := by
        simpa only [Category.assoc, e, G, EnrichedFunctor.comp_obj, EnrichedFunctor.comp_map] using!
          congrArg (fun t ↦ eqToHom e ▷ Z ≫ t) hr
      _ = _ := by rw [h W, comp_whiskerRight]; simp only [Category.assoc]
  apply (cancel_mono (eqToHom (atImage P U a))).1
  simp only [Category.assoc] at hm ⊢
  rw [hm, ← comp_whiskerRight_assoc, inclusion_atImage, inclusion_atImage]
  simpa only [Category.assoc] using! left_map_param P W U f (j.obj a) b


private theorem monad_component_summand (W U : Presheaf V A) (a b : A) :
    letI := eP opsA
    ∀ (f : ForgetEnrichment.of V W ⟶ ForgetEnrichment.of V U),
      P.inclusion W a b ≫ component opsA (P.monad.functor.forget.map f) a =
      component opsA f b ▷ (j.obj a ⟶[V] j.obj b) ≫ P.inclusion U a b := by
  letI := eP opsA
  intro f
  let t := ForgetEnrichment.homTo V f
  let g := proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op b)
  let h := proj (P.monad.functor.obj W).toEnrichedFunctor
    (P.monad.functor.obj U).toEnrichedFunctor (Opposite.op a)
  change P.inclusion W a b ≫ (ρ_ _).inv ≫ uncurry ((t ≫ P.monad.functor.map W U) ≫ h) =
    uncurry' (t ≫ g) ▷ (j.obj a ⟶[V] j.obj b) ≫ P.inclusion U a b
  rw [rightUnitor_inv_naturality_assoc, monad_map_summand P W U t a b]
  have hu := swap_unit (𝟙 (𝟙_ V)) (t ≫ g) (H := j.obj a ⟶[V] j.obj b)
  simp only [whiskerLeft_id, Category.id_comp] at hu
  simp only [← Category.assoc] at hu
  simpa only [swap, Category.assoc] using!
    congrArg (fun k ↦ k ≫ P.inclusion U a b) hu

end Summands

section ComponentComposition

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {D : Type i} [EnrichedCategory V D]
  (ops : PointwiseOperations (V := V) (D := Dᵒᵖ) (C := V))

local notation "eP" => EnrichedPointwiseSpec.enrichment

open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
open private point_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad

@[reassoc]
private theorem component_precomp {W U T : Presheaf V D} {Z : V}
    (f : Z ⟶ homObj U.toEnrichedFunctor T.toEnrichedFunctor) (a : D) :
    letI := eP ops
    ∀ (k : ForgetEnrichment.of V W ⟶ ForgetEnrichment.of V U),
      uncurry (f ≫ enrichedPrecomp (ForgetEnrichment.homTo V k) T ≫
        proj W.toEnrichedFunctor T.toEnrichedFunctor (Opposite.op a)) =
      component ops k a ▷ Z ≫ uncurry (f ≫ proj U.toEnrichedFunctor T.toEnrichedFunctor (Opposite.op a)) := by
  letI := eP ops
  intro k
  let E := EnrichedPointwiseSpec.evaluation ops (Opposite.op a)
  change uncurry (f ≫ enrichedPrecomp (ForgetEnrichment.homTo V k) T ≫ E.map W T) = _
  have h := map_precomp E (X := W) (Y := U) (ForgetEnrichment.homTo V k) T
  refine (congrArg (fun u ↦ uncurry (f ≫ u)) h).trans ?_
  change uncurry (f ≫ proj U.toEnrichedFunctor T.toEnrichedFunctor (Opposite.op a) ≫
    enrichedPrecomp (ForgetEnrichment.homTo V k ≫
      proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a))
      (T.toEnrichedFunctor.obj (Opposite.op a))) = _
  rw [← Category.assoc, ← MonoidalClosed.curry'_uncurry'
    (ForgetEnrichment.homTo V k ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a))]
  exact uncurry_precomp (component ops k a) _

@[reassoc]
private theorem component_postcomp {W U T : Presheaf V D} {Z : V}
    (f : Z ⟶ homObj W.toEnrichedFunctor U.toEnrichedFunctor) (a : D) :
    letI := eP ops
    ∀ (k : ForgetEnrichment.of V U ⟶ ForgetEnrichment.of V T),
      uncurry (f ≫ enrichedPostcomp W (ForgetEnrichment.homTo V k) ≫
        proj W.toEnrichedFunctor T.toEnrichedFunctor (Opposite.op a)) =
      uncurry (f ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a)) ≫ component ops k a := by
  letI := eP ops
  intro k
  let E := EnrichedPointwiseSpec.evaluation ops (Opposite.op a)
  change uncurry (f ≫ enrichedPostcomp W (ForgetEnrichment.homTo V k) ≫ E.map W T) = _
  have h := map_postcomp E W (Y := U) (Z := T) (ForgetEnrichment.homTo V k)
  refine (congrArg (fun u ↦ uncurry (f ≫ u)) h).trans ?_
  change uncurry (f ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor (Opposite.op a) ≫
    enrichedPostcomp (W.toEnrichedFunctor.obj (Opposite.op a))
      (ForgetEnrichment.homTo V k ≫ proj U.toEnrichedFunctor T.toEnrichedFunctor (Opposite.op a))) = _
  rw [← Category.assoc, ← MonoidalClosed.curry'_uncurry'
    (ForgetEnrichment.homTo V k ≫ proj U.toEnrichedFunctor T.toEnrichedFunctor (Opposite.op a))]
  exact uncurry_postcomp (component ops k a) _

private theorem component_comp {W U T : Presheaf V D} (a : D) :
    letI := eP ops
    ∀ (f : ForgetEnrichment.of V W ⟶ ForgetEnrichment.of V U)
      (g : ForgetEnrichment.of V U ⟶ ForgetEnrichment.of V T),
      component ops (f ≫ g) a = component ops f a ≫ component ops g a := by
  letI := eP ops
  intro f g
  have h := component_postcomp ops (W := W) (U := U) (T := T) (ForgetEnrichment.homTo V f) a g
  rw [component, ← point_postcomp f g, Category.assoc, h, ← Category.assoc]
  rfl

end ComponentComposition


section AlgebraActions

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j)

local notation "eP" => EnrichedPointwiseSpec.enrichment

private def actionOnSummand
    (X : letI := eP opsA; AlgebraData P.monad) (a b : A) :
    letI := eP opsA
    X.carrier.toEnrichedFunctor.obj (Opposite.op b) ⊗ (j.obj a ⟶[V] j.obj b) ⟶
      X.carrier.toEnrichedFunctor.obj (Opposite.op a) :=
  letI := eP opsA
  P.inclusion X.carrier a b ≫ component opsA X.action a

private theorem action_unit (p : P.MonadFormulas)
    (X : letI := eP opsA; AlgebraData P.monad) (a : A) :
    letI := eP opsA
    X.carrier.toEnrichedFunctor.obj (Opposite.op a) ◁ eId V (j.obj a) ≫
      actionOnSummand P X a a = (ρ_ _).hom := by
  letI := eP opsA
  have h := congrArg (fun f ↦ component opsA f a) X.unit
  change component opsA (_ ≫ _) a = component opsA
    (𝟙 (ForgetEnrichment.of V X.carrier)) a at h
  rw [component_comp, component_id opsA X.carrier a, p.unit X.carrier a] at h
  apply (cancel_epi (ρ_ (X.carrier.toEnrichedFunctor.obj (Opposite.op a))).inv).mp
  simpa only [actionOnSummand, Category.assoc, Iso.inv_hom_id] using! h

private theorem action_assoc (p : P.MonadFormulas)
    (X : letI := eP opsA; AlgebraData P.monad) (a b c : A) :
    letI := eP opsA
    actionOnSummand P X b c ▷ (j.obj a ⟶[V] j.obj b) ≫ actionOnSummand P X a b =
      (α_ _ _ _).hom ≫ X.carrier.toEnrichedFunctor.obj (Opposite.op c) ◁
        ((β_ _ _).hom ≫ eComp V (j.obj a) (j.obj b) (j.obj c)) ≫ actionOnSummand P X a c := by
  letI := eP opsA
  let D := P.inclusion X.carrier b c ▷ (j.obj a ⟶[V] j.obj b) ≫
    P.inclusion (P.monad.functor.obj X.carrier) a b
  have h := congrArg (fun f ↦ D ≫ component opsA f a) X.assoc
  simp only [component_comp, D] at h
  simp only [actionOnSummand, comp_whiskerRight, Category.assoc]
  calc
    _ = D ≫ component opsA (P.monad.functor.forget.map X.action) a ≫ component opsA X.action a := by
      have hs := monad_component_summand P (P.monad.functor.obj X.carrier) X.carrier a b X.action
      simpa only [D, Category.assoc] using! congrArg
        (fun k ↦ P.inclusion X.carrier b c ▷ (j.obj a ⟶[V] j.obj b) ≫
          k ≫ component opsA X.action a) hs.symm
    _ = D ≫ component opsA (appHom P.monad.μ X.carrier) a ≫ component opsA X.action a := h.symm
    _ = _ := by
      simpa only [D, Category.assoc] using! congrArg
        (fun k ↦ k ≫ component opsA X.action a) (p.mul X.carrier a b c)

/-- Testing the algebra hom equation on the coend summands gives the
componentwise action equation for every base parameter. -/
private theorem algebra_compatibility
    (X Y : letI := eP opsA; AlgebraData P.monad) {Z : V} :
    letI := eP opsA
    ∀ (f : Z ⟶ X.carrier ⟶[V] Y.carrier),
      f ≫ EnrichedMonadSpec.precomposeAction X Y = f ≫ EnrichedMonadSpec.postcomposeAction X Y ↔
        ∀ a b : A,
          actionOnSummand P X a b ▷ Z ≫ uncurry (f ≫
              proj X.carrier.toEnrichedFunctor Y.carrier.toEnrichedFunctor (Opposite.op a)) =
            swap (X.carrier.toEnrichedFunctor.obj (Opposite.op b)) (j.obj a ⟶[V] j.obj b) Z ≫
              uncurry (f ≫ proj X.carrier.toEnrichedFunctor Y.carrier.toEnrichedFunctor
                (Opposite.op b)) ▷ (j.obj a ⟶[V] j.obj b) ≫ actionOnSummand P Y a b := by
  letI := eP opsA
  intro f
  let W := P.monad.functor.obj X.carrier
  let T := P.monad.functor.obj Y.carrier
  let pre := f ≫ EnrichedMonadSpec.precomposeAction X Y
  let post := f ≫ EnrichedMonadSpec.postcomposeAction X Y
  have hg : ∀ a b : A,
      (P.inclusion X.carrier a b ▷ Z ≫
          uncurry (pre ≫ proj W.toEnrichedFunctor Y.carrier.toEnrichedFunctor (Opposite.op a)) =
        P.inclusion X.carrier a b ▷ Z ≫
          uncurry (post ≫ proj W.toEnrichedFunctor Y.carrier.toEnrichedFunctor (Opposite.op a))) ↔
      (actionOnSummand P X a b ▷ Z ≫ uncurry (f ≫
          proj X.carrier.toEnrichedFunctor Y.carrier.toEnrichedFunctor (Opposite.op a)) =
        swap (X.carrier.toEnrichedFunctor.obj (Opposite.op b)) (j.obj a ⟶[V] j.obj b) Z ≫
          uncurry (f ≫ proj X.carrier.toEnrichedFunctor Y.carrier.toEnrichedFunctor
            (Opposite.op b)) ▷ (j.obj a ⟶[V] j.obj b) ≫ actionOnSummand P Y a b) := by
    intro a b
    have hpre := component_precomp opsA (W := W) (U := X.carrier) (T := Y.carrier) f a X.action
    have hpost := component_postcomp opsA (W := W) (U := T) (T := Y.carrier)
      (f ≫ P.monad.functor.map X.carrier Y.carrier) a Y.action
    have hm := monad_map_summand P X.carrier Y.carrier f a b
    simp only [pre, post, EnrichedMonadSpec.postcomposeAction, Category.assoc] at hpost ⊢
    rw [EnrichedMonadSpec.precomposeAction, hpre, hpost]
    simp only [actionOnSummand, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% hm]
  change pre = post ↔ _
  constructor
  · intro h a b
    exact (hg a b).mp (by rw [h])
  · intro h
    apply NaturalHom.hom_ext
    rintro ⟨a⟩
    apply MonoidalClosed.uncurry_injective
    have hcomp (b : A) := (hg a b).mpr (h a b)
    let q := P.obj_eq X.carrier a
    have he : eqToHom q.symm ▷ Z ≫ uncurry (pre ≫ proj W.toEnrichedFunctor
        Y.carrier.toEnrichedFunctor (Opposite.op a)) =
      eqToHom q.symm ▷ Z ≫ uncurry (post ≫ proj W.toEnrichedFunctor
        Y.carrier.toEnrichedFunctor (Opposite.op a)) := by
      apply EnrichedTensorCoend.tensor_hom_ext
      intro b
      simpa only [Presentation.inclusion, comp_whiskerRight, Category.assoc] using! hcomp b
    exact (cancel_epi (eqToHom q.symm ▷ Z)).mp he


/-- The balanced relation evaluated at the identity of (ja). -/
private theorem balance_unit (W : Presheaf V A) (a b : A) :
    letI := eP opsA
    W.toEnrichedFunctor.obj (Opposite.op b) ◁ j.map a b ≫ P.inclusion W a b =
      uncurry (W.toEnrichedFunctor.map (Opposite.op b) (Opposite.op a)) ≫
        (ρ_ _).inv ≫ W.toEnrichedFunctor.obj (Opposite.op a) ◁ eId V (j.obj a) ≫
          P.inclusion W a a := by
  letI := eP opsA
  let F := W.toEnrichedFunctor
  let K := kernel j (j.obj a)
  let Q := F.obj (Opposite.op b)
  let H := a ⟶[V] b
  let J := j.obj a ⟶[V] j.obj a
  let t := eId V (j.obj a)
  let f : Q ⊗ H ⟶ F.obj (Opposite.op a) := uncurry (F.map (Opposite.op b) (Opposite.op a))
  have h := EnrichedTensorCoend.condition F K (a, b)
  simp only [EnrichedTensorCoendSpec.presentation, Category.assoc] at h
  change f ▷ J ≫ ι F K a = (α_ Q H J).hom ≫ Q ◁
    ((β_ H J).hom ≫ uncurry (K.map a b)) ≫ ι F K b at h
  have hk : uncurry (K.map a b) = J ◁ j.map a b ≫ eComp V (j.obj a) (j.obj a) (j.obj b) := by
    change uncurry (j.map a b ≫ curry (eComp V (j.obj a) (j.obj a) (j.obj b))) = _
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hunit : H ◁ t ≫ (β_ H J).hom ≫
      J ◁ j.map a b ≫ eComp V (j.obj a) (j.obj a) (j.obj b) = (ρ_ H).hom ≫ j.map a b := by
    rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc,
      ← whisker_exchange_assoc t (j.map a b), ← leftUnitor_inv_naturality_assoc,
      e_id_comp, Category.comp_id]
  have h' := congrArg (fun m ↦ (ρ_ (Q ⊗ H)).inv ≫ (Q ⊗ H) ◁ t ≫ m ≫
    eqToHom (P.obj_eq W a).symm) h
  simp only [Category.assoc, hk] at h'
  rw [associator_naturality_right_assoc Q H t, ← whiskerLeft_comp_assoc Q, hunit,
    whiskerLeft_comp_assoc] at h'
  have hcancel : (ρ_ (Q ⊗ H)).inv ≫ (α_ Q H (𝟙_ V)).hom ≫ Q ◁ (ρ_ H).hom =
      𝟙 (Q ⊗ H) := by monoidal
  rw [reassoc_of% hcancel, whisker_exchange_assoc f t,
    ← rightUnitor_inv_naturality_assoc] at h'
  exact h'.symm

private theorem action_restriction (p : P.MonadFormulas)
    (X : letI := eP opsA; AlgebraData P.monad) (a b : A) :
    letI := eP opsA
    X.carrier.toEnrichedFunctor.obj (Opposite.op b) ◁ j.map a b ≫ actionOnSummand P X a b =
      uncurry (X.carrier.toEnrichedFunctor.map (Opposite.op b) (Opposite.op a)) := by
  letI := eP opsA
  unfold actionOnSummand
  have hu := action_unit P p X a
  simp only [actionOnSummand] at hu
  rw [reassoc_of% (balance_unit P X.carrier a b), hu, Iso.inv_hom_id, Category.comp_id]

end AlgebraActions


section Relabel

universe w v u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {I : Type u} {D : Type u'} [EnrichedCategory V D]

private def relabelMap (e : I ≃ D) {obj : I → V}
    (m : ∀ x y : I, (e x ⟶[V] e y) ⟶ (ihom (obj x)).obj (obj y))
    {a b : I} {x y : D} (ha : e a = x) (hb : e b = y) :
    (x ⟶[V] y) ⟶ (ihom (obj a)).obj (obj b) :=
  eqToHom (congrArg₂ (fun d d' : D ↦ d ⟶[V] d') ha.symm hb.symm) ≫ m a b

/-- A functor given by its values and maps at an equivalent set of labels. -/
private def relabel (e : I ≃ D) (obj : I → V)
    (m : ∀ x y : I, (e x ⟶[V] e y) ⟶ (ihom (obj x)).obj (obj y))
    (hid : ∀ i, eId V (e i) ≫ m i i = eId V (obj i))
    (hcomp : ∀ i j k, eComp V (e i) (e j) (e k) ≫ m i k =
      (m i j ⊗ₘ m j k) ≫ eComp V (obj i) (obj j) (obj k)) :
    EnrichedFunctor V D V where
  obj x := obj (e.symm x)
  map x y := relabelMap e m (e.apply_symm_apply x) (e.apply_symm_apply y)
  map_id x := by
    have H (i : I) (x : D) (h : e i = x) :
        eId V x ≫ relabelMap e m h h = eId V (obj i) := by
      subst x
      simpa only [relabelMap, eqToHom_refl, Category.id_comp] using! hid i
    exact H (e.symm x) x (e.apply_symm_apply x)
  map_comp x y z := by
    have H (i j k : I) (x y z : D) (hx : e i = x) (hy : e j = y) (hz : e k = z) :
        eComp V x y z ≫ relabelMap e m hx hz =
          (relabelMap e m hx hy ⊗ₘ relabelMap e m hy hz) ≫
            eComp V (obj i) (obj j) (obj k) := by
      subst x y z
      simpa only [relabelMap, eqToHom_refl, Category.id_comp] using! hcomp i j k
    exact H _ _ _ x y z (e.apply_symm_apply x) (e.apply_symm_apply y) (e.apply_symm_apply z)

private theorem relabel_map (e : I ≃ D) (obj : I → V)
    (m : ∀ x y : I, (e x ⟶[V] e y) ⟶ (ihom (obj x)).obj (obj y)) (hid hcomp) (x y : I) :
    HEq ((relabel e obj m hid hcomp).map (e x) (e y)) (m x y) := by
  have H (i j : I) (hi : i = x) (hj : j = y) (hx : e i = e x) (hy : e j = e y) :
      HEq (relabelMap e m hx hy) (m x y) := by
    subst i j
    simp only [relabelMap, eqToHom_refl, Category.id_comp, heq_eq_eq]
  exact H _ _ (e.symm_apply_apply x) (e.symm_apply_apply y)
    (e.apply_symm_apply (e x)) (e.apply_symm_apply (e y))

end Relabel

section Reconstruct

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j) (p : P.MonadFormulas)
  (hj : Function.Bijective j.obj)

local notation "eP" => EnrichedPointwiseSpec.enrichment

private def oppositeLabels : A ≃ Bᵒᵖ :=
  (Equiv.ofBijective j.obj hj).trans (⟨Opposite.op, Opposite.unop, fun _ ↦ rfl, fun _ ↦ rfl⟩ : B ≃ Bᵒᵖ)

private def recover (X : letI := eP opsA; AlgebraData P.monad) : EnrichedFunctor V Bᵒᵖ V := by
  letI := eP opsA
  let e := oppositeLabels hj
  let W := X.carrier.toEnrichedFunctor
  let m (a b : A) : (e a ⟶[V] e b) ⟶
      (ihom (W.obj (Opposite.op a))).obj (W.obj (Opposite.op b)) :=
    curry (actionOnSummand P X b a)
  refine relabel e (fun a ↦ W.obj (Opposite.op a)) m ?_ ?_
  · intro a
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_id,
      MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry]
    simpa only [MonoidalClosed.uncurry_curry] using! action_unit P p X a
  · intro a b c
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, uncurry_enriched_comp]
    simp only [m, MonoidalClosed.uncurry_curry]
    apply (cancel_epi (α_ (W.obj (Opposite.op a)) (j.obj b ⟶[V] j.obj a)
      (j.obj c ⟶[V] j.obj b)).hom).mp
    change (α_ _ _ _).hom ≫ W.obj (Opposite.op a) ◁
      ((β_ _ _).hom ≫ eComp V (j.obj c) (j.obj b) (j.obj a)) ≫ actionOnSummand P X c a =
      (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
        actionOnSummand P X b a ▷ (j.obj c ⟶[V] j.obj b) ≫ actionOnSummand P X c b
    simpa only [Iso.hom_inv_id_assoc] using! (action_assoc P p X c b a).symm

private theorem recover_obj_eq (X : letI := eP opsA; AlgebraData P.monad) (a : A) :
    letI := eP opsA
    (recover P p hj X).obj (Opposite.op (j.obj a)) = X.carrier.toEnrichedFunctor.obj (Opposite.op a) := by
  letI := eP opsA
  exact congrArg (fun x ↦ X.carrier.toEnrichedFunctor.obj (Opposite.op x)) ((oppositeLabels hj).symm_apply_apply a)

private theorem recover_map (X : letI := eP opsA; AlgebraData P.monad) (a b : A) :
    letI := eP opsA
    HEq ((recover P p hj X).map (Opposite.op (j.obj b)) (Opposite.op (j.obj a)))
      (curry (actionOnSummand P X a b)) := by
  letI := eP opsA
  unfold recover
  exact relabel_map (oppositeLabels hj) _ _ _ _ b a

end Reconstruct


section AdjunctionAlgebras

universe w v u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]

private theorem monad_ext {S T : EnrichedMonad V C}
    (hf : S.functor = T.functor) (hη : HEq S.η T.η)
    (hμ : ∀ X : C, HEq (S.μ.app X) (T.μ.app X)) : S = T := by
  cases S with
  | mk F η μ l r a =>
    cases T with
    | mk G η' μ' l' r' a' =>
      dsimp at hf hη hμ
      subst G
      have : η = η' := eq_of_heq hη
      subst η'
      have : μ = μ' := StrictNatTrans.ext (funext fun X ↦ eq_of_heq (hμ X))
      subst μ'
      rfl

private abbrev transportAlgebra {S T : EnrichedMonad V C} (h : S = T)
    (X : AlgebraData T) : AlgebraData S where
  carrier := X.carrier
  action := eqToHom (congrArg (fun M : EnrichedMonad V C ↦
    ForgetEnrichment.of V (M.functor.obj X.carrier)) h) ≫ X.action
  unit := by cases h; simpa only [eqToHom_refl, Category.id_comp] using X.unit
  assoc := by cases h; simpa only [eqToHom_refl, Category.id_comp] using X.assoc

open private forget_comp_map from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad

private abbrev comparisonAlgebra {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C}
    (uc : EnrichedAdjunctionUnitCounit L R) (M : D) : AlgebraData uc.toEnrichedMonad := by
  let X := (Monad.comparison uc.forgetAdjunction).obj (ForgetEnrichment.of V M)
  refine ⟨R.obj M, R.forget.map (appHom uc.counit M), X.unit, ?_⟩
  change _ = (L.comp V R).forget.map (R.forget.map (appHom uc.counit M)) ≫ _
  rw [forget_comp_map (F := L) (G := R)]
  exact X.assoc

end AdjunctionAlgebras

section Counit

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j)

local notation "eP" => EnrichedPointwiseSpec.enrichment

private theorem component_natural {D : Type i} [EnrichedCategory V D]
    (ops : PointwiseOperations (V := V) (D := Dᵒᵖ) (C := V))
    {W U : Presheaf V D} (a b : D) :
    letI := eP ops
    ∀ f : ForgetEnrichment.of V W ⟶ ForgetEnrichment.of V U,
    uncurry (W.toEnrichedFunctor.map (Opposite.op b) (Opposite.op a)) ≫ component ops f a =
      component ops f b ▷ (a ⟶[V] b) ≫ uncurry (U.toEnrichedFunctor.map (Opposite.op b) (Opposite.op a)) := by
  letI := eP ops
  intro f
  let t := ForgetEnrichment.homTo V f
  let F := W.toEnrichedFunctor
  let G := U.toEnrichedFunctor
  let g := (NaturalHom.strictEquiv F G).symm t
  have he (x : Dᵒᵖ) : g.app x = t ≫ proj F G x :=
    (NaturalHom.strictEquiv_π g x).symm.trans (by rw [Equiv.apply_symm_apply]; rfl)
  have h := g.naturality_hom (Opposite.op b) (Opposite.op a)
  rw [he, he] at h
  have h' := congrArg uncurry h
  rw [← MonoidalClosed.curry'_uncurry' (t ≫ proj F G (Opposite.op a)),
      ← MonoidalClosed.curry'_uncurry' (t ≫ proj F G (Opposite.op b)),
      uncurry_precomp, uncurry_postcomp] at h'
  exact h'

private theorem component_eqToHom {W U : Presheaf V A} (h : W = U) (a : A) :
    letI := eP opsA
    component opsA (eqToHom (congrArg (ForgetEnrichment.of V) h)) a =
      eqToHom (congrArg (fun F : Presheaf V A ↦ F.toEnrichedFunctor.obj (Opposite.op a)) h) := by
  subst U
  simp only [eqToHom_refl, component_id]

private theorem monad_eq :
    letI := eP opsA; letI := eP opsB; P.monad = EnrichedAdjunctionUnitCounit.toEnrichedMonad P.unitCounit := by
  letI := eP opsA
  letI := eP opsB
  exact monad_ext P.functor_eq P.unit_eq P.mul_eq

private abbrev compareObj (M : Presheaf V B) :
    letI := eP opsA; AlgebraData P.monad := by
  letI := eP opsA
  letI := eP opsB
  exact transportAlgebra (monad_eq P) (comparisonAlgebra P.unitCounit M)

private theorem include_via_unit (W : Presheaf V A) (b : B) (a : A) :
    letI := eP opsA
    letI := eP opsB
    insertUnit (P.formula W) a ▷ (b ⟶[V] j.obj a) ≫
      uncurry ((P.left.obj W).toEnrichedFunctor.map (Opposite.op (j.obj a)) (Opposite.op b)) =
        (P.formula W).inclusion b a := by
  letI := eP opsA
  letI := eP opsB
  let H := b ⟶[V] j.obj a
  let t := eId V (j.obj a)
  let Q := W.toEnrichedFunctor.obj (Opposite.op a)
  let J := j.obj a ⟶[V] j.obj a
  have h : (P.formula W).inclusion (j.obj a) a ▷ H ≫
      uncurry ((P.left.obj W).toEnrichedFunctor.map (Opposite.op (j.obj a)) (Opposite.op b)) =
      (α_ Q J H).hom ≫ Q ◁ ((β_ J H).hom ≫ eComp V b (j.obj a) (j.obj a)) ≫
        (P.formula W).inclusion b a := by
    simpa only [PointwiseFormula.inclusion, homTo, WeightedLimitsSpec.homFrom,
      MonoidalClosed.uncurry_curry, eComp_op_eq, Category.assoc] using!
        (P.formula W).action (j.obj a) b a
  have hi : (t ▷ H) ≫ (β_ J H).hom ≫ eComp V b (j.obj a) (j.obj a) = (λ_ H).hom := by
    rw [braiding_naturality_left_assoc, braiding_tensorUnit_left, Category.assoc,
      e_comp_id, Category.comp_id]
  unfold insertUnit
  simp only [comp_whiskerRight, Category.assoc]
  rw [h, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hi]
  have hcancel : (ρ_ Q).inv ▷ H ≫ (α_ Q (𝟙_ V) H).hom ≫ Q ◁ (λ_ H).hom = 𝟙 (Q ⊗ H) := by monoidal
  rw [reassoc_of% hcancel]


private theorem restrictObjEq (M : Presheaf V B) (a : A) :
    letI := eP opsA; letI := eP opsB
    (P.right.functor.obj M).toEnrichedFunctor.obj (Opposite.op a) =
      M.toEnrichedFunctor.obj (Opposite.op (j.obj a)) :=
  congrArg (fun F ↦ F.obj (Opposite.op a)) (P.right.obj_eq M)

private theorem compare_action (p : P.MonadFormulas) (M : Presheaf V B) (a b : A) :
    letI := eP opsA
    actionOnSummand P (compareObj P M) a b ≫ eqToHom (restrictObjEq P M a) =
      eqToHom (restrictObjEq P M b) ▷ (j.obj a ⟶[V] j.obj b) ≫
        uncurry (M.toEnrichedFunctor.map (Opposite.op (j.obj b)) (Opposite.op (j.obj a))) := by
  letI := eP opsA
  letI := eP opsB
  let W := P.right.functor.obj M
  let ε : ForgetEnrichment.of V (P.left.obj W) ⟶ ForgetEnrichment.of V M :=
    appHom P.unitCounit.counit M
  let X := compareObj P M
  have h0 (a b : A) :
      P.inclusion W a b ≫ component opsA X.action a ≫ eqToHom (restrictObjEq P M a) =
      (P.formula W).inclusion (j.obj a) b ≫ component opsB ε (j.obj a) := by
    let e : P.monad.functor.obj W = P.right.functor.obj (P.left.obj W) :=
      congrArg (fun S : EnrichedMonad V (Presheaf V A) ↦ S.functor.obj W) (monad_eq P)
    change P.inclusion W a b ≫ component opsA
      (eqToHom (congrArg (ForgetEnrichment.of V) e) ≫ P.right.functor.forget.map ε) a ≫
      eqToHom (restrictObjEq P M a) = _
    have hr := restriction_component P.right ε a
    rw [component_comp, component_eqToHom (opsA := opsA) e a]
    simp only [Category.assoc]
    refine (congrArg (fun k ↦ P.inclusion W a b ≫
      eqToHom (congrArg (fun F : Presheaf V A ↦ F.toEnrichedFunctor.obj (Opposite.op a)) e) ≫ k) hr).trans ?_
    rw [eqToHom_trans_assoc]
    simpa only [Category.assoc] using!
      congrArg (fun k ↦ k ≫ component opsB ε (j.obj a)) (inclusion_atImage P W a b)
  have hunit (b : A) : insertUnit (P.formula W) b ≫ component opsB ε (j.obj b) =
      eqToHom (restrictObjEq P M b) := by
    have h := congrArg (fun f ↦ component opsA f b ≫ eqToHom (restrictObjEq P M b)) X.unit
    change component opsA (_ ≫ _) b ≫ _ = component opsA
      (𝟙 (ForgetEnrichment.of V W)) b ≫ _ at h
    rw [component_comp, component_id opsA W b, Category.id_comp, p.unit W b] at h
    simp only [Category.assoc, h0] at h
    simpa only [insertUnit, Category.assoc] using! h
  change (P.inclusion W a b ≫ component opsA X.action a) ≫ _ = _
  rw [Category.assoc, h0, ← include_via_unit P W (j.obj a) b, Category.assoc,
    component_natural opsB (j.obj a) (j.obj b) ε, ← comp_whiskerRight_assoc, hunit]

end Counit


section NaturalFamilies

universe w v u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V]
  {I : Type u} {D : Type u'} [EnrichedCategory V D] {Z : V}

/-- At a labelled object the family is the initially given component. -/
private def unlabelFamily (e : I ≃ D) (H : D → V) (g : ∀ a, Z ⟶ H (e a)) (x : D) :
    Z ⟶ H x :=
  g (e.symm x) ≫ eqToHom (congrArg H (e.apply_symm_apply x))

private theorem unlabelFamily_at (e : I ≃ D) (H : D → V) (g : ∀ a, Z ⟶ H (e a)) (a : I) :
    unlabelFamily e H g (e a) = g a := by
  have aux (b : I) (h : b = a) (k : e b = e a) :
      g b ≫ eqToHom (congrArg H k) = g a := by
    subst b
    simp
  exact aux _ (e.symm_apply_apply a) (e.apply_symm_apply (e a))

private theorem natural_equation_transport
    {P Q R T P' Q' R' T' H : V} (ep : P = P') (eq : Q = Q') (er : R = R') (et : T = T')
    {l : P ⊗ H ⟶ Q} {r : R ⊗ H ⟶ T} {a : P ⊗ Z ⟶ R} {b : Q ⊗ Z ⟶ T}
    {l' : P' ⊗ H ⟶ Q'} {r' : R' ⊗ H ⟶ T'} {a' : P' ⊗ Z ⟶ R'} {b' : Q' ⊗ Z ⟶ T'}
    (hl : l ≫ eqToHom eq = eqToHom ep ▷ H ≫ l')
    (hr : r ≫ eqToHom et = eqToHom er ▷ H ≫ r')
    (ha : a ≫ eqToHom er = eqToHom ep ▷ Z ≫ a')
    (hb : b ≫ eqToHom et = eqToHom eq ▷ Z ≫ b') :
    l ▷ Z ≫ b = swap P H Z ≫ a ▷ H ≫ r ↔
      l' ▷ Z ≫ b' = swap P' H Z ≫ a' ▷ H ≫ r' := by
  subst P' Q' R' T'
  simp only [eqToHom_refl, id_whiskerRight, Category.comp_id, Category.id_comp] at hl hr ha hb
  subst l' r' a' b'
  rfl

private theorem map_eq_of_cast {P P' Q Q' Z : V} (ep : P = P') (eq : Q = Q')
    {f : Z ⟶ (ihom P).obj Q} {g : Z ⟶ (ihom P').obj Q'}
    (h : uncurry f ≫ eqToHom eq = eqToHom ep ▷ Z ≫ uncurry g) : HEq f g := by
  subst P' Q'
  simp only [eqToHom_refl, id_whiskerRight, Category.comp_id, Category.id_comp] at h
  exact heq_of_eq (MonoidalClosed.uncurry_injective h)

private def familyCast {P P' Q Q' : V} (ep : P = P') (eq : Q = Q')
    (f : Z ⟶ (ihom P).obj Q) : Z ⟶ (ihom P').obj Q' :=
  curry (eqToHom ep.symm ▷ Z ≫ uncurry f ≫ eqToHom eq)

private theorem familyCast_condition {P P' Q Q' : V} (ep : P = P') (eq : Q = Q')
    (f : Z ⟶ (ihom P).obj Q) :
    uncurry f ≫ eqToHom eq = eqToHom ep ▷ Z ≫ uncurry (familyCast ep eq f) := by
  subst P' Q'
  simp [familyCast]

end NaturalFamilies


section ComparisonMap

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j) (p : P.MonadFormulas)

local notation "eP" => EnrichedPointwiseSpec.enrichment

open EnrichedNaturalHomSpec (IsNatural)
open EnrichedMonadSpec (precomposeAction postcomposeAction)
open private naturality_uncurry swapLast from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend

include p

private theorem compatibility_iff (hj : Function.Bijective j.obj)
    (M N : Presheaf V B) {Z : V} :
    letI := eP opsA
    letI := eP opsB
    ∀ (f : Z ⟶ (P.right.functor.obj M ⟶[V] P.right.functor.obj N))
      (g : ∀ b : Bᵒᵖ, Z ⟶ (ihom (M.toEnrichedFunctor.obj b)).obj (N.toEnrichedFunctor.obj b)),
      (∀ a : A, uncurry (f ≫ proj (P.right.functor.obj M).toEnrichedFunctor
        (P.right.functor.obj N).toEnrichedFunctor (Opposite.op a)) ≫ eqToHom (restrictObjEq P N a) =
        eqToHom (restrictObjEq P M a) ▷ Z ≫ uncurry (g (Opposite.op (j.obj a)))) →
      (f ≫ precomposeAction (compareObj P M) (compareObj P N) =
        f ≫ postcomposeAction (compareObj P M) (compareObj P N) ↔
        IsNatural M.toEnrichedFunctor N.toEnrichedFunctor g) := by
  letI := eP opsA
  letI := eP opsB
  intro f g hg
  have hl (a b : A) := natural_equation_transport
    (restrictObjEq P M b) (restrictObjEq P M a) (restrictObjEq P N b) (restrictObjEq P N a)
    (compare_action P p M a b) (compare_action P p N a b) (hg b) (hg a)
  have ht (a b : A) := naturality_uncurry
    (M.toEnrichedFunctor.map (Opposite.op (j.obj b)) (Opposite.op (j.obj a)))
    (N.toEnrichedFunctor.map (Opposite.op (j.obj b)) (Opposite.op (j.obj a)))
    (g (Opposite.op (j.obj b))) (g (Opposite.op (j.obj a)))
  rw [algebra_compatibility P (compareObj P M) (compareObj P N) f]
  constructor
  · intro h x y
    obtain ⟨b, rfl⟩ := (oppositeLabels hj).surjective x
    obtain ⟨a, rfl⟩ := (oppositeLabels hj).surjective y
    exact (ht a b).mpr (by
      simpa only [swap, swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
        Category.assoc] using! (hl a b).mp (h a b))
  · intro h a b
    apply (hl a b).mpr
    simpa only [swap, swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc] using! (ht a b).mp (h (Opposite.op (j.obj b)) (Opposite.op (j.obj a)))

private theorem comparison_condition (hj : Function.Bijective j.obj) (M N : Presheaf V B) :
    letI := eP opsA
    letI := eP opsB
    P.right.functor.map M N ≫ precomposeAction (compareObj P M) (compareObj P N) =
      P.right.functor.map M N ≫ postcomposeAction (compareObj P M) (compareObj P N) := by
  letI := eP opsA
  letI := eP opsB
  refine (compatibility_iff P p hj M N _ (proj M.toEnrichedFunctor N.toEnrichedFunctor) ?_).mpr ?_
  · intro a
    simpa only [Category.id_comp] using! restriction_uncurry P.right
      (𝟙 (M ⟶[V] N)) a
  · exact NaturalHom.naturality M.toEnrichedFunctor N.toEnrichedFunctor

/-- The comparison map into the algebra equalizer on the specified carrier map. -/
private def compareMap (hj : Function.Bijective j.obj) (M N : Presheaf V B) :
    homObj M.toEnrichedFunctor N.toEnrichedFunctor ⟶
      (letI := eP opsA; EnrichedMonadSpec.homObj (compareObj P M) (compareObj P N)) := by
  letI := eP opsA
  letI := eP opsB
  exact EnrichedAlgebra.lift (P.right.functor.map M N) (comparison_condition P p hj M N)

@[reassoc]
private theorem presheafCompareMap_proj (hj : Function.Bijective j.obj) (M N : Presheaf V B) :
    letI := eP opsA
    letI := eP opsB
    compareMap P p hj M N ≫ EnrichedMonadSpec.proj (compareObj P M) (compareObj P N) =
      P.right.functor.map M N := by
  letI := eP opsA
  letI := eP opsB
  exact EnrichedAlgebra.lift_π _ _


omit p in
private theorem restriction_mono (hj : Function.Bijective j.obj) (M N : Presheaf V B) :
    letI := eP opsA; letI := eP opsB
    Mono (P.right.functor.map M N) := by
  letI := eP opsA
  letI := eP opsB
  constructor
  intro Z f g h
  apply NaturalHom.hom_ext
  intro x
  obtain ⟨a, rfl⟩ := (oppositeLabels hj).surjective x
  apply MonoidalClosed.uncurry_injective
  have hf := restriction_uncurry P.right (M := M) (N := N) f a
  have hg := restriction_uncurry P.right (M := M) (N := N) g a
  rw [h] at hf
  exact (cancel_epi (eqToHom (restrictObjEq P M a) ▷ Z)).mp (hf.symm.trans hg)

private theorem lift_restriction (hj : Function.Bijective j.obj) (M N : Presheaf V B) {Z : V} :
    letI := eP opsA
    letI := eP opsB
    ∀ (f : Z ⟶ (P.right.functor.obj M ⟶[V] P.right.functor.obj N)),
      f ≫ precomposeAction (compareObj P M) (compareObj P N) =
        f ≫ postcomposeAction (compareObj P M) (compareObj P N) →
      ∃ g : Z ⟶ (M ⟶[V] N), g ≫ P.right.functor.map M N = f := by
  letI := eP opsA
  letI := eP opsB
  intro f hf
  let e := oppositeLabels hj
  let F := M.toEnrichedFunctor
  let G := N.toEnrichedFunctor
  let F' := (P.right.functor.obj M).toEnrichedFunctor
  let G' := (P.right.functor.obj N).toEnrichedFunctor
  let q (a : A) : Z ⟶ (ihom (F.obj (e a))).obj (G.obj (e a)) :=
    familyCast (restrictObjEq P M a) (restrictObjEq P N a)
      (f ≫ proj F' G' (Opposite.op a))
  let H (b : Bᵒᵖ) := (ihom (F.obj b)).obj (G.obj b)
  let r := unlabelFamily e H q
  have hr (a : A) :
      uncurry (f ≫ proj F' G' (Opposite.op a)) ≫ eqToHom (restrictObjEq P N a) =
      eqToHom (restrictObjEq P M a) ▷ Z ≫ uncurry (r (e a)) := by
    refine (familyCast_condition (restrictObjEq P M a) (restrictObjEq P N a)
      (f ≫ proj F' G' (Opposite.op a))).trans ?_
    exact congrArg (fun t : Z ⟶ H (e a) ↦ eqToHom (restrictObjEq P M a) ▷ Z ≫ uncurry t)
      (unlabelFamily_at e H q a).symm
  have hn := (compatibility_iff P p hj M N f r hr).mp hf
  refine ⟨NaturalHom.lift r hn, ?_⟩
  apply NaturalHom.hom_ext
  rintro ⟨a⟩
  apply MonoidalClosed.uncurry_injective
  have h := restriction_uncurry P.right (M := M) (N := N) (NaturalHom.lift r hn) a
  change uncurry ((NaturalHom.lift r hn ≫ P.right.functor.map M N) ≫ proj F' G' (Opposite.op a)) ≫
    eqToHom (restrictObjEq P N a) =
    eqToHom (restrictObjEq P M a) ▷ Z ≫ uncurry (NaturalHom.lift r hn ≫ NaturalHom.π F G (e a)) at h
  rw [NaturalHom.lift_π] at h
  exact (cancel_mono (eqToHom (restrictObjEq P N a))).mp (h.trans (hr a).symm)

private theorem compareMap_isIso (hj : Function.Bijective j.obj) (M N : Presheaf V B) :
    IsIso (compareMap P p hj M N) := by
  letI := eP opsA
  letI := eP opsB
  let X := compareObj P M
  let Y := compareObj P N
  letI := restriction_mono P hj M N
  obtain ⟨g, hg⟩ := lift_restriction P p hj M N (EnrichedAlgebra.π X Y)
    (EnrichedAlgebra.condition X Y)
  let iso : homObj M.toEnrichedFunctor N.toEnrichedFunctor ≅ EnrichedAlgebra.homObj X Y := {
    hom := compareMap P p hj M N
    inv := g
    hom_inv_id := by
      apply (cancel_mono (P.right.functor.map M N)).mp
      rw [Category.assoc, hg, presheafCompareMap_proj P p hj, Category.id_comp]
    inv_hom_id := by
      apply EnrichedAlgebra.hom_ext
      rw [Category.assoc, presheafCompareMap_proj P p hj, hg, Category.id_comp] }
  exact iso.isIso_hom

private def comparisonFunctor (hj : Function.Bijective j.obj)
    (ops : letI := eP opsA; AlgebraOperations P.monad) :
    letI := eP opsA
    letI := eP opsB
    letI := ops.enrichment
    EnrichedFunctor V (Presheaf V B) (AlgebraData P.monad) := by
  letI := eP opsA
  letI := eP opsB
  letI := ops.enrichment
  refine { obj := compareObj P, map := compareMap P p hj, map_id := ?_, map_comp := ?_ }
  · intro M
    apply EnrichedAlgebra.hom_ext
    rw [Category.assoc, presheafCompareMap_proj P p hj]
    change _ = ops.identity (compareObj P M) ≫ EnrichedMonadSpec.proj (compareObj P M) (compareObj P M)
    rw [ops.identity_proj]
    exact P.right.functor.map_id M
  · intro M N K
    apply EnrichedAlgebra.hom_ext
    rw [Category.assoc, presheafCompareMap_proj P p hj, Category.assoc]
    change _ = (compareMap P p hj M N ⊗ₘ compareMap P p hj N K) ≫
      ops.compose (compareObj P M) (compareObj P N) (compareObj P K) ≫
        EnrichedMonadSpec.proj (compareObj P M) (compareObj P K)
    rw [ops.compose_proj, tensorHom_comp_tensorHom_assoc, presheafCompareMap_proj P p hj, presheafCompareMap_proj P p hj]
    exact P.right.functor.map_comp M N K

end ComparisonMap


section RecoverAlgebra

universe w v i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j)
  (p : P.MonadFormulas) (hj : Function.Bijective j.obj)

local notation "eP" => EnrichedPointwiseSpec.enrichment

private theorem recover_restrict (X : letI := eP opsA; AlgebraData P.monad) :
    letI := eP opsA
    restrict j (recover P p hj X) = X.carrier.toEnrichedFunctor := by
  letI := eP opsA
  let M := recover P p hj X
  apply EnrichedFunctor.ext V (fun x ↦ recover_obj_eq P p hj X x.unop)
  rintro ⟨b⟩ ⟨a⟩
  let hx := recover_obj_eq P p hj X b
  let hy := recover_obj_eq P p hj X a
  have hr := uncurry_transport hx hy (recover_map P p hj X a b)
  rw [MonoidalClosed.uncurry_curry] at hr
  have h : uncurry ((restrict j M).map (Opposite.op b) (Opposite.op a)) ≫ eqToHom hy =
      eqToHom hx ▷ (a ⟶[V] b) ≫ uncurry (X.carrier.toEnrichedFunctor.map
        (Opposite.op b) (Opposite.op a)) := by
    change uncurry (j.map a b ≫ M.map (Opposite.op (j.obj b)) (Opposite.op (j.obj a))) ≫
      eqToHom hy = _
    rw [MonoidalClosed.uncurry_natural_left, Category.assoc, hr]
    have he := whisker_exchange_assoc (eqToHom hx) (j.map a b) (actionOnSummand P X a b)
    exact he.trans (congrArg ((eqToHom hx ▷ (a ⟶[V] b)) ≫ ·) (action_restriction P p X a b))
  have he := map_eq_of_cast hx hy h
  apply eq_of_heq
  exact (comp_eqToHom_heq _ _).trans he

private theorem tensor_action_heq {K X Y X' Y' : V} (hx : X = X') (hy : Y = Y')
    {f : X ⊗ K ⟶ Y} {g : X' ⊗ K ⟶ Y'}
    (h : f ≫ eqToHom hy = eqToHom hx ▷ K ≫ g) : HEq f g := by
  subst X' Y'
  simpa only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, heq_eq_eq] using h

private theorem uncurry_heq {K X Y X' Y' : V} (hx : X = X') (hy : Y = Y')
    {f : K ⟶ (ihom X).obj Y} {g : K ⟶ (ihom X').obj Y'} (h : HEq f g) :
    HEq (uncurry f) (uncurry g) :=
  tensor_action_heq hx hy (uncurry_transport hx hy h)

include p in
private theorem compare_action_heq (M : Presheaf V B) (a b : A) :
    letI := eP opsA
    HEq (actionOnSummand P (compareObj P M) a b)
      (uncurry (M.toEnrichedFunctor.map (Opposite.op (j.obj b)) (Opposite.op (j.obj a)))) :=
  tensor_action_heq (restrictObjEq P M b) (restrictObjEq P M a) (compare_action P p M a b)

private theorem algebra_ext_of_summands
    (X Y : letI := eP opsA; AlgebraData P.monad)
    (hc : letI := eP opsA; X.carrier = Y.carrier)
    (h : ∀ a b : A, HEq (actionOnSummand P X a b) (actionOnSummand P Y a b)) :
    X = Y := by
  letI := eP opsA
  obtain ⟨W, f, uf, mf⟩ := X
  obtain ⟨U, g, ug, mg⟩ := Y
  change W = U at hc
  subst U
  suffices hf : f = g by cases hf; rfl
  change ForgetEnrichment.homTo V f = ForgetEnrichment.homTo V g
  apply NaturalHom.hom_ext
  rintro ⟨a⟩
  apply MonoidalClosed.uncurry'_injective
  change component opsA f a = component opsA g a
  apply (cancel_epi (eqToHom (P.obj_eq W a).symm)).mp
  apply EnrichedTensorCoend.hom_ext
  intro b
  simpa only [actionOnSummand, Presentation.inclusion, Category.assoc] using! eq_of_heq (h a b)

private theorem compare_recover (X : letI := eP opsA; AlgebraData P.monad) :
    compareObj P (StrictEnrichedFunctor.of (recover P p hj X)) = X := by
  letI := eP opsA
  letI := eP opsB
  let M := StrictEnrichedFunctor.of (recover P p hj X)
  have hc : (compareObj P M).carrier = X.carrier :=
    (P.right.obj_eq M).trans (recover_restrict P p hj X)
  apply algebra_ext_of_summands P (compareObj P M) X hc
  intro a b
  refine (compare_action_heq P p M a b).trans ?_
  have h := uncurry_heq (recover_obj_eq P p hj X b) (recover_obj_eq P p hj X a)
    (recover_map P p hj X a b)
  simpa only [MonoidalClosed.uncurry_curry] using! h

open private equivalenceOfFullyFaithful from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

private theorem identifyAlgebras : AlgebraIdentification.{w, v, i} := by
  intro V _ _ _ A B _ _ opsA opsB j hj P p
  letI := EnrichedPointwiseSpec.enrichment opsA
  letI := EnrichedPointwiseSpec.enrichment opsB
  let ops := EnrichedAlgebra.operations P.monad
  letI := ops.enrichment
  let F := comparisonFunctor P p hj ops
  have hF : EnrichedFullyFaithful F := fun M N ↦ compareMap_isIso P p hj M N
  let e := equivalenceOfFullyFaithful F hF
    (fun X ↦ StrictEnrichedFunctor.of (recover P p hj X))
    (fun X ↦ eqToIso (congrArg (ForgetEnrichment.of V) (compare_recover P p hj X)))
  refine ⟨ops, ⟨e, fun _ ↦ rfl, ?_, ?_⟩⟩
  · exact compare_action_heq P p
  · intro M N
    change compareMap P p hj M N ≫ EnrichedMonadSpec.proj (compareObj P M) (compareObj P N) ≫
      𝟙 _ = P.right.functor.map M N
    rw [Category.comp_id, presheafCompareMap_proj P p hj]

end RecoverAlgebra

theorem algebraIdentification_conditional.{w, v, i}
    (_ : CovariantKanExtension.{w, v, i, i})
    (_ : PresheafAdjunction.{w, v, i})
    (_ : PresheafExtension.{w, v, i, i})
    (_ : WeightedYoneda.{w, v, i}) : AlgebraIdentification.{w, v, i} :=
  identifyAlgebras


section FullSubcategory

universe w v u u' u''

open EnrichedMonadRestrictionSpec (fullSubtypeEnrichment)
open private liftFunctor homIso homIso_hom preimage map_preimage map_injective
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
  {E : Type u''} [EnrichedCategory V E]

private def restrictFull (F : EnrichedFunctor V C D) (p : C → Prop) (q : D → Prop)
    (h : ∀ X, p X → q (F.obj X)) :
    letI := fullSubtypeEnrichment (V := V) p
    letI := fullSubtypeEnrichment (V := V) q
    EnrichedFunctor V (Subtype p) (Subtype q) := by
  letI := fullSubtypeEnrichment (V := V) p
  letI := fullSubtypeEnrichment (V := V) q
  exact {
    obj X := ⟨F.obj X.val, h X.val X.property⟩
    map X Y := F.map X.val Y.val
    map_id X := F.map_id X.val
    map_comp X Y Z := F.map_comp X.val Y.val Z.val }

private def underlyingFullyFaithful {K : EnrichedFunctor V C D}
    (hK : EnrichedFullyFaithful K) : K.forget.FullyFaithful where
  preimage {X Y} := preimage hK (X := ForgetEnrichment.to V X) (Y := ForgetEnrichment.to V Y)
  map_preimage f := map_preimage hK f
  preimage_map f := map_injective hK (map_preimage hK (K.forget.map f))

private theorem eHomCongr_eqToIso {X X' Y Y' : D} (hx : X = X') (hy : Y = Y') :
    Iso.eHomCongr V (eqToIso (congrArg (ForgetEnrichment.of V) hx))
      (eqToIso (congrArg (ForgetEnrichment.of V) hy)) =
      eqToIso (congrArg₂ (fun d d' : D ↦ d ⟶[V] d') hx hy) := by
  subst X' Y'
  exact Iso.eHomCongr_refl V (ForgetEnrichment.of V X) (ForgetEnrichment.of V Y)

private def liftAlongEquality {K : EnrichedFunctor V C D} (hK : EnrichedFullyFaithful K)
    (F : EnrichedFunctor V E D) (k : E → C) (h : ∀ X, K.obj (k X) = F.obj X) :
    EnrichedFunctor V E C :=
  liftFunctor hK F k (fun X ↦ eqToIso (congrArg (ForgetEnrichment.of V) (h X)))

private theorem liftAlongEquality_map {K : EnrichedFunctor V C D} (hK : EnrichedFullyFaithful K)
    (F : EnrichedFunctor V E D) (k : E → C) (h : ∀ X, K.obj (k X) = F.obj X) (X Y : E) :
    (liftAlongEquality hK F k h).map X Y ≫ K.map (k X) (k Y) ≫
      eqToHom (congrArg₂ (fun d d' : D ↦ d ⟶[V] d') (h X) (h Y)) = F.map X Y := by
  unfold liftAlongEquality
  change (F.map X Y ≫ (Iso.eHomCongr V (eqToIso (congrArg (ForgetEnrichment.of V) (h X)))
      (eqToIso (congrArg (ForgetEnrichment.of V) (h Y)))).inv ≫ (homIso hK (k X) (k Y)).inv) ≫
    K.map (k X) (k Y) ≫ _ = _
  simp only [Category.assoc, ← homIso_hom hK, Iso.inv_hom_id_assoc]
  rw [eHomCongr_eqToIso (V := V) (h X) (h Y)]
  simp only [eqToIso.inv, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem liftAlongEquality_fullyFaithful {K : EnrichedFunctor V C D} (hK : EnrichedFullyFaithful K)
    (F : EnrichedFunctor V E D) (k : E → C) (h : ∀ X, K.obj (k X) = F.obj X)
    (hF : EnrichedFullyFaithful F) : EnrichedFullyFaithful (liftAlongEquality hK F k h) := by
  intro X Y
  haveI := hF X Y
  change IsIso (F.map X Y ≫ (Iso.eHomCongr V (eqToIso (congrArg (ForgetEnrichment.of V) (h X)))
      (eqToIso (congrArg (ForgetEnrichment.of V) (h Y)))).inv ≫ (homIso hK (k X) (k Y)).inv)
  infer_instance

end FullSubcategory


section RestrictAlgebras

universe w v i

open EnrichedMonadRestrictionSpec (Lift InImage Stable AlgebraImage fullSubtypeEnrichment)
open private imageEnrichment compareMap_proj equivalenceOfFullyFaithful
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : PointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)}
  {opsB : PointwiseOperations (V := V) (D := Bᵒᵖ) (C := V)}
  {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j)

local notation "eP" => EnrichedPointwiseSpec.enrichment
local notation "⟪" X "⟫" => ForgetEnrichment.of V X

private theorem algebra_ext {C : Type*} [EnrichedCategory V C] {S : EnrichedMonad V C}
    {X Y : AlgebraData S} (hc : X.carrier = Y.carrier) (ha : HEq X.action Y.action) : X = Y := by
  cases X
  cases Y
  cases hc
  cases ha
  rfl

private theorem proj_congr {C : Type*} [EnrichedCategory V C] {S : EnrichedMonad V C}
    {X Y X' Y' : AlgebraData S} (hx : X = X') (hy : Y = Y') :
    HEq (EnrichedAlgebra.π X Y) (EnrichedAlgebra.π X' Y') := by
  subst X' Y'
  rfl

private theorem summand_congr {X Y : letI := eP opsA; AlgebraData P.monad} (h : X = Y) (a b : A) :
    HEq (actionOnSummand P X a b) (actionOnSummand P Y a b) := by
  subst Y
  rfl

private theorem compare_carrier_proj {C : Type*} {D : Type*}
    [EnrichedCategory V C] [EnrichedCategory V D]
    {N : EnrichedFunctor V C D} {S : EnrichedMonad V D} (L : Lift N S)
    (hN : EnrichedFullyFaithful N) (ops : AlgebraOperations L.monad) (opsS : AlgebraOperations S)
    (X Y : AlgebraData L.monad) :
    letI := ops.enrichment
    letI := imageEnrichment opsS (N := N)
    (EnrichedMonadRestriction.compare L hN ops opsS).map X Y ≫
      EnrichedAlgebra.π (EnrichedMonadRestriction.compareObj L X) (EnrichedMonadRestriction.compareObj L Y) =
      EnrichedAlgebra.π X Y ≫ N.map X.carrier Y.carrier :=
  compareMap_proj L hN X Y

private theorem identifyRestrictedAlgebras : RestrictedIdentification.{w, v, i} := by
  intro V _ _ _ A B _ _ opsA opsB j hj P p q hq hp
  letI := EnrichedPointwiseSpec.enrichment opsA
  letI := EnrichedPointwiseSpec.enrichment opsB
  letI := fullSubtypeEnrichment (V := V) q
  let qB := fun M : Presheaf V B ↦ q (P.right.functor.obj M)
  letI := fullSubtypeEnrichment (V := V) qB
  let N := includeFull (V := V) q
  have hN : EnrichedFullyFaithful N := fun X Y ↦ by
    change IsIso (𝟙 (X.val ⟶[V] Y.val))
    infer_instance
  have hstable : Stable N P.monad := by
    intro W hW
    obtain ⟨X, hX⟩ := hW
    have hw : q W := hq X.property hX
    exact ⟨⟨P.monad.functor.obj W, hp W hw⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨L⟩ := EnrichedMonadRestriction.restriction N P.monad hN hstable
  let ops := EnrichedAlgebra.operations L.monad
  let opsS := EnrichedAlgebra.operations P.monad
  letI := ops.enrichment
  letI := opsS.enrichment
  let qAlg := fun X : AlgebraData P.monad ↦ InImage N X.carrier
  letI : EnrichedCategory V (AlgebraImage N P.monad) := imageEnrichment opsS (N := N)
  let K := EnrichedMonadRestriction.compare L hN ops opsS
  have hK : EnrichedFullyFaithful K := EnrichedMonadRestriction.compare_fullyFaithful L hN ops opsS
  let Fbase := comparisonFunctor P p hj opsS
  have hbase (M : Presheaf V B) (hM : qB M) : qAlg (Fbase.obj M) :=
    ⟨⟨P.right.functor.obj M, hM⟩, ⟨Iso.refl _⟩⟩
  let Fimg : EnrichedFunctor V (Models opsA opsB j P.right q) (AlgebraImage N P.monad) :=
    restrictFull Fbase qB qAlg hbase
  have hFimg : EnrichedFullyFaithful Fimg := fun M M' ↦ compareMap_isIso P p hj M.val M'.val
  let W (M : Models opsA opsB j P.right q) : Subtype q := (restrictModels P.right q).obj M
  let k (M : Models opsA opsB j P.right q) : AlgebraData L.monad :=
    EnrichedMonadRestriction.liftAlgebra L hN (X := W M)
      (compareObj P M.val).action (compareObj P M.val).unit (compareObj P M.val).assoc
  have hObj (M : Models opsA opsB j P.right q) : K.obj (k M) = Fimg.obj M := by
    apply Subtype.ext
    change EnrichedMonadRestriction.compareObj L (k M) = compareObj P M.val
    refine algebra_ext (X := EnrichedMonadRestriction.compareObj L (k M))
      (Y := compareObj P M.val) rfl ?_
    exact heq_of_eq (EnrichedMonadRestriction.compareObj_liftAlgebra_action L hN
      (X := W M) (compareObj P M.val).action (compareObj P M.val).unit (compareObj P M.val).assoc)
  let F := liftAlongEquality hK Fimg k hObj
  have hF : EnrichedFullyFaithful F := liftAlongEquality_fullyFaithful hK Fimg k hObj hFimg
  let recM (Y : AlgebraData L.monad) : Presheaf V B :=
    StrictEnrichedFunctor.of (recover P p hj (K.obj Y).val)
  have hRec (Y : AlgebraData L.monad) : compareObj P (recM Y) = (K.obj Y).val :=
    compare_recover P p hj (K.obj Y).val
  let repr (Y : AlgebraData L.monad) : Models opsA opsB j P.right q :=
    ⟨recM Y, by
      have hh : P.right.functor.obj (recM Y) = Y.carrier.val := congrArg AlgebraData.carrier (hRec Y)
      rw [hh]
      exact Y.carrier.property⟩
  have hRepr (Y : AlgebraData L.monad) : Fimg.obj (repr Y) = K.obj Y := Subtype.ext (hRec Y)
  let e := equivalenceOfFullyFaithful F hF repr (fun Y ↦
    (underlyingFullyFaithful hK).preimageIso (eqToIso (congrArg (ForgetEnrichment.of V)
      ((hObj (repr Y)).trans (hRepr Y)))))
  refine ⟨L, ops, e, fun _ ↦ rfl, ?_, ?_⟩
  · intro M a b
    have hh : EnrichedMonadRestriction.compareObj L (k M) = compareObj P M.val :=
      congrArg Subtype.val (hObj M)
    exact (summand_congr P hh a b).trans (compare_action_heq P p M.val a b)
  · intro M M'
    change F.map M M' ≫ EnrichedAlgebra.π (k M) (k M') ≫ 𝟙 _ =
      P.right.functor.map M.val M'.val
    rw [Category.comp_id]
    have hc := congrArg₂ (fun X Y : AlgebraImage N P.monad ↦ X ⟶[V] Y) (hObj M) (hObj M')
    have he : (F.map M M' ≫ K.map (k M) (k M')) ≫ eqToHom hc = Fimg.map M M' := by
      simpa only [Category.assoc] using! liftAlongEquality_map hK Fimg k hObj M M'
    have hf : HEq (F.map M M' ≫ K.map (k M) (k M')) (Fimg.map M M') :=
      (comp_eqToHom_heq _ hc).symm.trans (heq_of_eq he)
    have ha : (K.obj (k M)).val = (Fimg.obj M).val := congrArg Subtype.val (hObj M)
    have hb : (K.obj (k M')).val = (Fimg.obj M').val := congrArg Subtype.val (hObj M')
    have hh := heq_comp (C := V) rfl hc rfl hf (proj_congr ha hb)
    have hproj := eq_of_heq hh
    change (F.map M M' ≫ K.map (k M) (k M')) ≫
      EnrichedAlgebra.π (EnrichedMonadRestriction.compareObj L (k M))
        (EnrichedMonadRestriction.compareObj L (k M')) =
      compareMap P p hj M.val M'.val ≫ EnrichedAlgebra.π
        (compareObj P M.val) (compareObj P M'.val) at hproj
    rw [Category.assoc, compare_carrier_proj L hN ops opsS, presheafCompareMap_proj P p hj,
      ← Category.assoc] at hproj
    simpa only [N, includeFull, Category.comp_id] using! hproj

end RestrictAlgebras

theorem restrictedIdentification_conditional.{w, v, i}
    (_ : CovariantKanExtension.{w, v, i, i})
    (_ : PresheafAdjunction.{w, v, i})
    (_ : PresheafExtension.{w, v, i, i})
    (_ : WeightedYoneda.{w, v, i}) : RestrictedIdentification.{w, v, i} :=
  identifyRestrictedAlgebras

end TopicsUA.EnrichedPresheafMonad

universe v8_closure_0a25849d11ed7eba_u0 v8_closure_0a25849d11ed7eba_u1 v8_closure_0a25849d11ed7eba_u2
theorem _root_.«TopicsUA».«EnrichedPresheafMonad».«algebraIdentification» : _root_.«TopicsUA».«EnrichedPresheafMonadSpec».«AlgebraIdentification».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2} :=
  @_root_.«TopicsUA».«EnrichedPresheafMonad».«algebraIdentification_conditional».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2} (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«covariantKanExtension».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«presheafAdjunction».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«presheafExtension».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«weightedYoneda».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2})
theorem _root_.«TopicsUA».«EnrichedPresheafMonad».«construction» : _root_.«TopicsUA».«EnrichedPresheafMonadSpec».«Construction».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2} :=
  @_root_.«TopicsUA».«EnrichedPresheafMonad».«construction_conditional».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2} (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«covariantKanExtension».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«presheafAdjunction».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«presheafExtension».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«weightedYoneda».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2})
theorem _root_.«TopicsUA».«EnrichedPresheafMonad».«restrictedIdentification» : _root_.«TopicsUA».«EnrichedPresheafMonadSpec».«RestrictedIdentification».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2} :=
  @_root_.«TopicsUA».«EnrichedPresheafMonad».«restrictedIdentification_conditional».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2} (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«covariantKanExtension».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«presheafAdjunction».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«presheafExtension».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2, v8_closure_0a25849d11ed7eba_u2}) (@_root_.«TopicsUA».«EnrichedChangeOfIndex».«weightedYoneda».{v8_closure_0a25849d11ed7eba_u0, v8_closure_0a25849d11ed7eba_u1, v8_closure_0a25849d11ed7eba_u2})

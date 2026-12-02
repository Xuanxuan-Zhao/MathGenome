import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedPointwise
import Batteries.Tactic.OpenPrivate

/-! Pointwise weighted constructions and change of indexing category. -/

noncomputable section

namespace TopicsUA.EnrichedPointwise

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightedLimits

set_option backward.isDefEq.respectTransparency false

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w, v, i} V]
  {D E J : Type i} [EnrichedCategory V D] [EnrichedCategory V E] [EnrichedCategory V J]
  {K : Type u} [EnrichedCategory V K]

/-- The canonical equalizer enrichment agrees with the independent Specs' enrichment. -/
private theorem ops_unique (ops : PointwiseOperations (V := V) (D := D) (C := V)) :
    ops = NaturalHom.pointwiseOperations := by
  cases ops with
  | mk ident compose hid hcomp =>
    have hi : ident = (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)).identity := by
      funext F
      exact NaturalHom.hom_ext fun d ↦ (hid F d).trans (NaturalHom.identity_π F d).symm
    have hc : compose = (NaturalHom.pointwiseOperations (V := V) (D := D) (C := V)).compose := by
      funext F G H
      exact NaturalHom.hom_ext fun d ↦ (hcomp F G H d).trans (NaturalHom.compose_π F G H d).symm
    cases hi
    cases hc
    rfl

@[reassoc (attr := simp)]
theorem eId_π (F : EnrichedFunctorCategory V D K) (d : D) :
    eId V F ≫ NaturalHom.π F.toEnrichedFunctor F.toEnrichedFunctor d =
      eId V (F.toEnrichedFunctor.obj d) :=
  NaturalHom.identity_π F d

@[reassoc (attr := simp)]
theorem eComp_π (F G H : EnrichedFunctorCategory V D K) (d : D) :
    eComp V F G H ≫ NaturalHom.π F.toEnrichedFunctor H.toEnrichedFunctor d =
      (NaturalHom.π F.toEnrichedFunctor G.toEnrichedFunctor d ⊗ₘ
        NaturalHom.π G.toEnrichedFunctor H.toEnrichedFunctor d) ≫ eComp V _ _ _ :=
  NaturalHom.compose_π F G H d

section Restriction

variable (S : EnrichedFunctor V E D)

/-- Restrict a parameterized natural family on its indexing category. -/
theorem naturality_restrict {F G : EnrichedFunctor V D K} {Z : V}
    {a : ∀ d, Z ⟶ F.obj d ⟶[V] G.obj d} (h : IsNatural F G a) :
    IsNatural (S.comp V F) (S.comp V G) (fun e ↦ a (S.obj e)) := by
  intro e e'
  have hh := congrArg (fun k ↦ (Z ◁ S.map e e') ≫ k) (h (S.obj e) (S.obj e'))
  simpa only [Category.assoc, braiding_naturality_right_assoc,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
    EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj] using! hh

/-- Enriched restriction acts by precomposition, and by selecting the corresponding
components on each natural hom-object. -/
def restriction : EnrichedFunctor V (EnrichedFunctorCategory V D K)
    (EnrichedFunctorCategory V E K) where
  obj F := StrictEnrichedFunctor.of (S.comp V F.toEnrichedFunctor)
  map F G := NaturalHom.lift
    (fun e ↦ NaturalHom.π F.toEnrichedFunctor G.toEnrichedFunctor (S.obj e))
    (naturality_restrict S (NaturalHom.naturality F.toEnrichedFunctor G.toEnrichedFunctor))
  map_id F := by
    apply NaturalHom.hom_ext
    intro e
    simp only [Category.assoc, NaturalHom.lift_π, eId_π]
    rfl
  map_comp F G H := by
    apply NaturalHom.hom_ext
    intro e
    simp only [Category.assoc, NaturalHom.lift_π, eComp_π, tensorHom_comp_tensorHom_assoc]
    rfl

@[reassoc (attr := simp)]
theorem restriction_map_π (F G : EnrichedFunctorCategory V D K) (e : E) :
    (restriction (K := K) S).map F G ≫
      NaturalHom.π (((restriction S).obj F).toEnrichedFunctor)
        (((restriction S).obj G).toEnrichedFunctor) e =
      NaturalHom.π F.toEnrichedFunctor G.toEnrichedFunctor (S.obj e) :=
  NaturalHom.lift_π _ (naturality_restrict S (NaturalHom.naturality _ _)) e

end Restriction

section Transpose

variable (H : EnrichedFunctor V J (EnrichedFunctorCategory V D K))

/-- The diagram in the weight variable at one object of the functor variable. -/
abbrev column (d : D) : EnrichedFunctor V J K :=
  H.comp V (NaturalHom.evaluation d)

/-- The action in the functor variable is natural in the diagram variable with the full
enriched hom-object as parameter. -/
theorem naturality_column (d e : D) :
    IsNatural (column H d) (column H e)
      (fun j ↦ (H.obj j).toEnrichedFunctor.map d e) := by
  intro j k
  have h := NaturalHom.naturality_of_hom (H.map j k) d e
  have hh := congrArg (fun f ↦ (β_ (d ⟶[V] e) (j ⟶[V] k)).hom ≫ f) h
  simpa only [Category.assoc, SymmetricCategory.symmetry_assoc,
    EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj, NaturalHom.evaluation] using! hh.symm

/-- Exchange the enriched diagram variable and the functor variable. -/
def transpose : EnrichedFunctor V D (EnrichedFunctorCategory V J K) where
  obj d := StrictEnrichedFunctor.of (column H d)
  map d e := NaturalHom.lift (fun j ↦ (H.obj j).toEnrichedFunctor.map d e) (naturality_column H d e)
  map_id d := by
    apply NaturalHom.hom_ext
    intro j
    simp only [Category.assoc, NaturalHom.lift_π, eId_π, EnrichedFunctor.map_id]
    rfl
  map_comp d e f := by
    apply NaturalHom.hom_ext
    intro j
    simp only [Category.assoc, NaturalHom.lift_π, eComp_π,
      tensorHom_comp_tensorHom_assoc, EnrichedFunctor.map_comp]
    rfl

@[reassoc (attr := simp)]
theorem transpose_map_π (d e : D) (j : J) :
    (transpose H).map d e ≫ NaturalHom.π (column H d) (column H e) j =
      (H.obj j).toEnrichedFunctor.map d e :=
  NaturalHom.lift_π _ (naturality_column H d e) j

end Transpose

section CompositionTests

open private comp_three from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

variable {C : Type*} [EnrichedCategory V C]
  {F G H : EnrichedFunctor V D C} {Z P : V}

/-- Naturality of a composite with a natural second factor tests the naturality
equation for the first factor, followed by that second factor. -/
private theorem postcompose_naturality_at (a : ∀ d, Z ⟶ F.obj d ⟶[V] G.obj d)
    (b : ∀ d, P ⟶ G.obj d ⟶[V] H.obj d) (hb : IsNatural G H b) (d e : D)
    (hab : (β_ (Z ⊗ P) (d ⟶[V] e)).hom ≫
      (F.map d e ⊗ₘ ((a e ⊗ₘ b e) ≫ eComp V _ _ _)) ≫ eComp V _ _ _ =
      (((a d ⊗ₘ b d) ≫ eComp V _ _ _) ⊗ₘ H.map d e) ≫ eComp V _ _ _) :
    (((β_ Z (d ⟶[V] e)).hom ≫ (F.map d e ⊗ₘ a e) ≫ eComp V _ _ _) ⊗ₘ b e) ≫
      eComp V _ _ _ = (((a d ⊗ₘ G.map d e) ≫ eComp V _ _ _) ⊗ₘ b e) ≫ eComp V _ _ _ := by
  let A := d ⟶[V] e
  let σ := α_ Z P A ≪≫ whiskerLeftIso Z (β_ P A) ≪≫ (α_ Z A P).symm
  apply (cancel_epi σ.hom).mp
  have h₁ : (β_ (Z ⊗ P) A).hom ≫
      (F.map d e ⊗ₘ ((a e ⊗ₘ b e) ≫ eComp V _ _ _)) ≫ eComp V _ _ _ =
      σ.hom ≫ ((((β_ Z A).hom ≫ (F.map d e ⊗ₘ a e) ≫ eComp V _ _ _) ⊗ₘ b e) ≫ eComp V _ _ _) := by
    simp only [σ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [braiding_tensor_left_hom, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, comp_three, whiskerRight_comp_tensorHom_assoc]
    simp only [Category.assoc]
  have h₂ : σ.hom ≫ ((((a d ⊗ₘ G.map d e) ≫ eComp V _ _ _) ⊗ₘ b e) ≫ eComp V _ _ _) =
      (((a d ⊗ₘ b d) ≫ eComp V _ _ _) ⊗ₘ H.map d e) ≫ eComp V _ _ _ := by
    simp only [σ, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    rw [← comp_three, Iso.inv_hom_id_assoc, whiskerLeft_comp_tensorHom_assoc, hb d e, comp_three]
  exact h₁.symm.trans (hab.trans h₂.symm)

/-- Naturality of a composite with a natural first factor tests the naturality
equation for the second factor, preceded by the first factor. -/
private theorem precompose_naturality_at (b : ∀ d, P ⟶ F.obj d ⟶[V] G.obj d)
    (a : ∀ d, Z ⟶ G.obj d ⟶[V] H.obj d) (hb : IsNatural F G b) (d e : D)
    (hab : (β_ (P ⊗ Z) (d ⟶[V] e)).hom ≫
      (F.map d e ⊗ₘ ((b e ⊗ₘ a e) ≫ eComp V _ _ _)) ≫ eComp V _ _ _ =
      (((b d ⊗ₘ a d) ≫ eComp V _ _ _) ⊗ₘ H.map d e) ≫ eComp V _ _ _) :
    (b d ⊗ₘ ((β_ Z (d ⟶[V] e)).hom ≫ (G.map d e ⊗ₘ a e) ≫ eComp V _ _ _)) ≫
      eComp V _ _ _ = (b d ⊗ₘ ((a d ⊗ₘ H.map d e) ≫ eComp V _ _ _)) ≫ eComp V _ _ _ := by
  let A := d ⟶[V] e
  apply (cancel_epi (α_ P Z A).hom).mp
  have h₁ : (β_ (P ⊗ Z) A).hom ≫
      (F.map d e ⊗ₘ ((b e ⊗ₘ a e) ≫ eComp V _ _ _)) ≫ eComp V _ _ _ =
      (α_ P Z A).hom ≫ (b d ⊗ₘ ((β_ Z A).hom ≫ (G.map d e ⊗ₘ a e) ≫
        eComp V _ _ _)) ≫ eComp V _ _ _ := by
    rw [braiding_tensor_left_hom, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, comp_three, whiskerRight_comp_tensorHom_assoc]
    rw [hb d e, ← comp_three, Iso.inv_hom_id_assoc, whiskerLeft_comp_tensorHom_assoc]
  exact h₁.symm.trans (hab.trans (comp_three _ _ _).symm)

end CompositionTests

section PointwiseUniversalLimit

open MonoidalClosed (curry uncurry)

open private mapSections postcomp_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

variable {U : EnrichedFunctor V J V}
  {H : EnrichedFunctor V J (EnrichedFunctorCategory V D K)}
  {L : EnrichedFunctorCategory V D K} (c : Cone U H L)
  (Y : EnrichedFunctorCategory V D K) {Z : V}

private abbrev evaluatedCone (d : D) :=
  mapCone (NaturalHom.evaluation d) c

private abbrev limitSections (d : D) :=
  sections (doubleOpposite (column H d)) (Opposite.op (Y.toEnrichedFunctor.obj d))

private def evaluateLimitFamily (d : D) :
    NaturalHom.obj U (sections (doubleOpposite H) (Opposite.op Y)) ⟶
      NaturalHom.obj U (limitSections Y d (H := H)) :=
  eHomWhiskerLeft V (StrictEnrichedFunctor.of U)
    (show StrictEnrichedFunctor.of (sections (doubleOpposite H) (Opposite.op Y)) ⟶
        StrictEnrichedFunctor.of (limitSections Y d (H := H)) from
      mapSections (opposite (NaturalHom.evaluation d)) (doubleOpposite H) (Opposite.op Y))

@[reassoc]
private theorem evaluateLimitFamily_π (d : D) (j : J) :
    evaluateLimitFamily (U := U) (H := H) Y d ≫ NaturalHom.π U (limitSections Y d (H := H)) j =
      NaturalHom.π U (sections (doubleOpposite H) (Opposite.op Y)) j ≫
        (ihom (U.obj j)).map (NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d) := by
  unfold evaluateLimitFamily
  rw [postcomp_π]
  simp only [mapSections, MonoidalClosed.uncurry'_curry']
  rfl

private def limitFamily (q : Z ⟶ NaturalHom.obj U (sections (doubleOpposite H) (Opposite.op Y)))
    (j : J) : U.obj j ⊗ Z ⟶ Y ⟶[V] H.obj j :=
  uncurry (q ≫ NaturalHom.π U (sections (doubleOpposite H) (Opposite.op Y)) j)

private theorem limitFamily_natural
    (q : Z ⟶ NaturalHom.obj U (sections (doubleOpposite H) (Opposite.op Y))) (j : J) :
    IsNatural Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor
      (fun d ↦ (β_ Z (U.obj j)).hom ≫ limitFamily Y q j ≫
        NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d) :=
  by simpa only [Category.assoc] using
    NaturalHom.naturality_of_hom ((β_ Z (U.obj j)).hom ≫ limitFamily Y q j)

private abbrev evaluatedLimitLeg (d : D) (j : J) :
    U.obj j ⟶ L.toEnrichedFunctor.obj d ⟶[V] (H.obj j).toEnrichedFunctor.obj d :=
  leg c j ≫ NaturalHom.π L.toEnrichedFunctor (H.obj j).toEnrichedFunctor d

private theorem limitComparison_family {A : V} (d : D) (x : K)
    (a : A ⟶ x ⟶[V] L.toEnrichedFunctor.obj d) (j : J) :
    uncurry (a ≫ limitComparison (evaluatedCone c d) x ≫
        NaturalHom.π U (sections (doubleOpposite (column H d)) (Opposite.op x)) j) =
      (β_ (U.obj j) A).hom ≫ (a ⊗ₘ evaluatedLimitLeg c d j) ≫ eComp V _ _ _ := by
  rw [limitComparison_π, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let b := evaluatedLimitLeg c d j
  have h : leg (evaluatedCone c d) j = b := mapCone_leg _ c j
  rw [h]
  change U.obj j ◁ a ≫ b ▷ (x ⟶[V] L.toEnrichedFunctor.obj d) ≫
      (β_ _ _).hom ≫ eComp V x (L.toEnrichedFunctor.obj d) ((H.obj j).toEnrichedFunctor.obj d) = _
  rw [← tensorHom_def'_assoc, braiding_naturality_assoc]

private theorem limitLocal_eq_iff (d : D)
    (a : Z ⟶ Y.toEnrichedFunctor.obj d ⟶[V] L.toEnrichedFunctor.obj d)
    (q : Z ⟶ NaturalHom.obj U (sections (doubleOpposite H) (Opposite.op Y))) :
    a ≫ limitComparison (evaluatedCone c d) (Y.toEnrichedFunctor.obj d) =
        q ≫ evaluateLimitFamily Y d ↔
      ∀ j, (a ⊗ₘ evaluatedLimitLeg c d j) ≫ eComp V _ _ _ =
        (β_ Z (U.obj j)).hom ≫ limitFamily Y q j ≫
          NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d := by
  have hEq (j : J) :
      uncurry (q ≫ evaluateLimitFamily Y d ≫ NaturalHom.π U (limitSections Y d (H := H)) j) =
        limitFamily Y q j ≫ NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d := by
    rw [evaluateLimitFamily_π, ← Category.assoc q, MonoidalClosed.uncurry_natural_right]
    rfl
  constructor
  · intro h j
    have hh := congrArg
      (fun f ↦ uncurry (f ≫ NaturalHom.π U (limitSections Y d (H := H)) j)) h
    simp only [Category.assoc, limitComparison_family, hEq] at hh
    simpa only [Category.assoc, SymmetricCategory.symmetry_assoc] using
      congrArg (fun f ↦ (β_ Z (U.obj j)).hom ≫ f) hh
  · intro h
    apply NaturalHom.hom_ext
    intro j
    apply MonoidalClosed.uncurry_injective
    simp only [Category.assoc, limitComparison_family, hEq, h,
      SymmetricCategory.symmetry_assoc]

private theorem global_limitFamily (f : Z ⟶ Y ⟶[V] L) (j : J) (d : D) :
    limitFamily Y (f ≫ limitComparison c Y) j ≫
        NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d =
      (β_ (U.obj j) Z).hom ≫
        ((f ≫ NaturalHom.π Y.toEnrichedFunctor L.toEnrichedFunctor d) ⊗ₘ evaluatedLimitLeg c d j) ≫
          eComp V _ _ _ := by
  unfold limitFamily
  simp only [Category.assoc, limitComparison_π, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  rw [eComp_π, ← tensorHom_def'_assoc]
  let b : U.obj j ⟶ L ⟶[V] H.obj j := leg c j
  change (b ⊗ₘ f) ≫ (β_ _ _).hom ≫ _ = _
  rw [braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]

private theorem limit_test (h : ∀ d, IsLimit (evaluatedCone c d)) (d : D) (x : K)
    {a b : Z ⟶ x ⟶[V] L.toEnrichedFunctor.obj d}
    (e : ∀ j : J, (a ⊗ₘ evaluatedLimitLeg c d j) ≫ eComp V _ _ _ =
      (b ⊗ₘ evaluatedLimitLeg c d j) ≫ eComp V _ _ _) : a = b := by
  have := (isWeightedLimit_iff _).mp (h d) x
  apply (cancel_mono (limitComparison (evaluatedCone c d) x)).mp
  apply NaturalHom.hom_ext
  intro j
  apply MonoidalClosed.uncurry_injective
  have ha := limitComparison_family c d x a j
  have hb := limitComparison_family c d x b j
  simp only [Category.assoc]
  exact ha.trans ((congrArg ((β_ (U.obj j) Z).hom ≫ ·) (e j)).trans hb.symm)

/-- A cone in a functor category is universal if each evaluated cone is universal. -/
theorem isLimit_of_evaluation (h : ∀ d, IsLimit (evaluatedCone c d)) : IsLimit c := by
  apply (isWeightedLimit_iff c).mpr
  intro Y
  apply isIso_of_yoneda_map_bijective
  intro Z
  constructor
  · intro f g e
    apply NaturalHom.hom_ext
    intro d
    apply limit_test c h d (Y.toEnrichedFunctor.obj d)
    intro j
    have hh := congrArg
      (fun q ↦ limitFamily Y q j ≫ NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d) e
    simp only [global_limitFamily] at hh
    exact (cancel_epi (β_ (U.obj j) Z).hom).mp hh
  · intro q
    let k (d : D) := limitComparison (evaluatedCone c d) (Y.toEnrichedFunctor.obj d)
    have (d : D) : IsIso (k d) := (isWeightedLimit_iff _).mp (h d) _
    let a (d : D) : Z ⟶ Y.toEnrichedFunctor.obj d ⟶[V] L.toEnrichedFunctor.obj d :=
      (q ≫ evaluateLimitFamily Y d) ≫ inv (k d)
    have ha (d : D) : a d ≫ k d = q ≫ evaluateLimitFamily Y d := by
      dsimp only [a]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hm (d : D) (j : J) : (a d ⊗ₘ evaluatedLimitLeg c d j) ≫ eComp V _ _ _ =
        (β_ Z (U.obj j)).hom ≫ limitFamily Y q j ≫
          NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d :=
      (limitLocal_eq_iff c Y d (a d) q).mp (ha d) j
    have hn : IsNatural Y.toEnrichedFunctor L.toEnrichedFunctor a := by
      intro d e
      apply limit_test c h e (Y.toEnrichedFunctor.obj d)
      intro j
      apply postcompose_naturality_at a (fun d ↦ evaluatedLimitLeg c d j)
        (NaturalHom.naturality_of_hom (leg c j)) d e
      simp only [hm]
      exact limitFamily_natural Y q j d e
    refine ⟨NaturalHom.lift a hn, ?_⟩
    apply NaturalHom.hom_ext
    intro j
    apply MonoidalClosed.uncurry_injective
    apply NaturalHom.hom_ext
    intro d
    change limitFamily Y (NaturalHom.lift a hn ≫ limitComparison c Y) j ≫
      NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d =
      limitFamily Y q j ≫ NaturalHom.π Y.toEnrichedFunctor (H.obj j).toEnrichedFunctor d
    rw [global_limitFamily, NaturalHom.lift_π, hm, SymmetricCategory.symmetry_assoc]

end PointwiseUniversalLimit

section PointwiseLimit

open MonoidalClosed (curry uncurry)

open private naturality_uncurry swapLast from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend

private theorem eComp_op_op {X : Type*} [EnrichedCategory V X] (a b c : X) :
    eComp V (Opposite.op (Opposite.op a)) (Opposite.op (Opposite.op b))
      (Opposite.op (Opposite.op c)) = eComp V a b c := by
  simp only [eComp_op_eq]
  exact SymmetricCategory.symmetry_assoc _ _ _

variable (U : EnrichedFunctor V J V)
  (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))

/-- The pointwise weighted limit uses the natural hom-object out of the weight. -/
def limitFunctor : EnrichedFunctor V D V :=
  (transpose H).comp V (homFrom (StrictEnrichedFunctor.of U))

@[reassoc]
theorem limitFunctor_action_π (d e : D) (j : J) :
    uncurry ((limitFunctor U H).map d e) ≫ NaturalHom.π U (column H e) j =
      (NaturalHom.π U (column H d) j ⊗ₘ (H.obj j).toEnrichedFunctor.map d e) ≫ eComp V _ _ _ := by
  change uncurry ((transpose H).map d e ≫ curry (eComp V _ _ _)) ≫ _ = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc]
  have h := eComp_π (StrictEnrichedFunctor.of U) ((transpose H).obj d) ((transpose H).obj e) j
  change eComp V (StrictEnrichedFunctor.of U) ((transpose H).obj d) ((transpose H).obj e) ≫
    NaturalHom.π U (column H e) j = _ at h
  rw [h, whiskerLeft_comp_tensorHom_assoc]
  change (NaturalHom.π U (column H d) j ⊗ₘ
      ((transpose H).map d e ≫ NaturalHom.π (column H d) (column H e) j)) ≫ eComp V _ _ _ = _
  rw [transpose_map_π]
  rfl

private abbrev limitVertex : EnrichedFunctorCategory V D V :=
  StrictEnrichedFunctor.of (limitFunctor U H)

private def localLimitLeg (j : J) (d : D) :
    U.obj j ⟶ (ihom ((limitFunctor U H).obj d)).obj ((H.obj j).toEnrichedFunctor.obj d) :=
  curry ((β_ ((limitFunctor U H).obj d) (U.obj j)).hom ≫ uncurry (NaturalHom.π U (column H d) j))

private theorem localLimitLeg_natural (j : J) :
    IsNatural (limitFunctor U H) (H.obj j).toEnrichedFunctor (localLimitLeg U H j) := by
  intro d e
  apply (naturality_uncurry _ _ _ _).mpr
  simp only [localLimitLeg, MonoidalClosed.uncurry_curry, comp_whiskerRight_assoc]
  let A := d ⟶[V] e
  let L := (limitFunctor U H).obj d
  let L' := (limitFunctor U H).obj e
  let W := U.obj j
  let f := uncurry ((limitFunctor U H).map d e)
  let g := uncurry ((H.obj j).toEnrichedFunctor.map d e)
  let p := NaturalHom.π U (column H d) j
  let p' := NaturalHom.π U (column H e) j
  change f ▷ W ≫ (β_ L' W).hom ≫ uncurry p' =
    (swapLast L A W).hom ≫ (β_ L W).hom ▷ A ≫ uncurry p ▷ A ≫ g
  have h : W ◁ f ≫ uncurry p' = (α_ W L A).inv ≫ uncurry p ▷ A ≫ g := by
    have hh := congrArg uncurry (limitFunctor_action_π U H d e j)
    rw [MonoidalClosed.uncurry_natural_left] at hh
    exact hh.trans (uncurry_enriched_comp p ((H.obj j).toEnrichedFunctor.map d e))
  rw [braiding_naturality_left_assoc, h]
  change (β_ (L ⊗ A) W).hom ≫ _ = _
  simp only [swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    braiding_tensor_left_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- The weight leg at a diagram object assembles its evaluations into a natural family. -/
def limitLeg (j : J) : U.obj j ⟶ limitVertex U H ⟶[V] H.obj j :=
  NaturalHom.lift (localLimitLeg U H j) (localLimitLeg_natural U H j)

@[reassoc (attr := simp)]
theorem limitLeg_π (j : J) (d : D) :
    limitLeg U H j ≫ NaturalHom.π (limitFunctor U H) (H.obj j).toEnrichedFunctor d =
      localLimitLeg U H j d :=
  NaturalHom.lift_π _ (localLimitLeg_natural U H j) d

private theorem limitLeg_natural :
    IsLegFamily U (doubleOpposite H) (Opposite.op (limitVertex U H)) (limitLeg U H) := by
  intro j k
  apply NaturalHom.hom_ext
  intro d
  let L := limitVertex U H
  let Ld := (limitFunctor U H).obj d
  let Q := column H d
  let A := j ⟶[V] k
  have h := leg_natural (EnrichedTensorCoend.cone U Q) j k
  change uncurry (U.map j k) ≫ leg (EnrichedTensorCoend.cone U Q) k =
    leg (EnrichedTensorCoend.cone U Q) j ▷ A ≫
      uncurry (Q.map j k ≫ curry (eComp V (Opposite.op (Opposite.op Ld))
        (Opposite.op (Opposite.op (Q.obj j))) (Opposite.op (Opposite.op (Q.obj k))))) at h
  change (uncurry (U.map j k) ≫ limitLeg U H k) ≫ NaturalHom.π (limitFunctor U H)
        (H.obj k).toEnrichedFunctor d =
    (limitLeg U H j ▷ A ≫ uncurry (H.map j k ≫ curry (eComp V (Opposite.op (Opposite.op L))
      (Opposite.op (Opposite.op (H.obj j))) (Opposite.op (Opposite.op (H.obj k)))))) ≫
      NaturalHom.π (limitFunctor U H) (H.obj k).toEnrichedFunctor d
  simp only [eComp_op_op, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    Category.assoc, limitLeg_π]
  have hc := eComp_π L (H.obj j) (H.obj k) d
  change eComp V L (H.obj j) (H.obj k) ≫ NaturalHom.π (limitFunctor U H)
    (H.obj k).toEnrichedFunctor d = _ at hc
  rw [hc, whiskerLeft_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc, limitLeg_π]
  rw [tensorHom_def]
  simp only [Category.assoc]
  simpa only [EnrichedTensorCoend.cone_leg, localLimitLeg, Q, Ld, EnrichedFunctor.comp_map,
    NaturalHom.evaluation, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    eComp_op_op, Category.assoc, ← whiskerLeft_comp_assoc] using! h

/-- The limit cone has the prescribed canonical evaluations. -/
def pointwiseCone : Cone U H (limitVertex U H) :=
  ofLegs (limitLeg_natural U H)

@[simp]
theorem pointwiseCone_leg (j : J) : leg (pointwiseCone U H) j = limitLeg U H j :=
  ofLegs_leg _ j

open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

theorem mapPointwiseCone (d : D) :
    mapCone (NaturalHom.evaluation d) (pointwiseCone U H) =
      EnrichedTensorCoend.cone U (column H d) := by
  apply family_ext
  intro j
  change leg (mapCone (NaturalHom.evaluation d) (pointwiseCone U H)) j =
    leg (EnrichedTensorCoend.cone U (column H d)) j
  rw [mapCone_leg, pointwiseCone_leg, EnrichedTensorCoend.cone_leg]
  change limitLeg U H j ≫ NaturalHom.π (limitFunctor U H) (H.obj j).toEnrichedFunctor d = _
  rw [limitLeg_π]
  rfl

theorem isLimit_pointwiseCone : IsLimit (pointwiseCone U H) := by
  apply isLimit_of_evaluation
  intro d
  change IsLimit (mapCone (NaturalHom.evaluation d) (pointwiseCone U H))
  rw [mapPointwiseCone]
  exact EnrichedTensorCoend.isLimit_cone U (column H d)

end PointwiseLimit

open MonoidalClosed (uncurry) in
/-- Small weighted limits in enriched functor categories have the expected pointwise formula. -/
theorem pointwiseLimit : EnrichedPointwiseSpec.PointwiseLimit.{w, v, i} := by
  intro V _ _ _ J D _ _ ops
  have hops := ops_unique ops
  subst ops
  intro U H
  refine ⟨limitVertex U H, pointwiseCone U H, fun _ ↦ rfl, isLimit_pointwiseCone U H, ?_⟩
  intro d j
  change uncurry (leg (pointwiseCone U H) j ≫
    NaturalHom.π (limitFunctor U H) (H.obj j).toEnrichedFunctor d) = _
  rw [pointwiseCone_leg, limitLeg_π]
  simp only [localLimitLeg, MonoidalClosed.uncurry_curry, eqToHom_refl, id_whiskerRight, Category.id_comp]
  rfl


section TensorCoend

open MonoidalClosed (curry uncurry)
open EnrichedTensorCoend (coend ι)
open EnrichedTensorCoendSpec (presentation Balanced)

open private naturality_uncurry swapLast from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend

variable (W : EnrichedFunctor V Jᵒᵖ V) {F G : EnrichedFunctor V J V} {Z : V}

private def coendSummandMap (a : ∀ j, Z ⟶ (ihom (F.obj j)).obj (G.obj j)) (j : J) :
    (presentation W F).right j ⊗ Z ⟶ coend W G :=
  (α_ _ _ _).hom ≫ W.obj (Opposite.op j) ◁ uncurry (a j) ≫ ι W G j

private theorem coendSummandMap_balanced (a : ∀ j, Z ⟶ (ihom (F.obj j)).obj (G.obj j))
    (ha : IsNatural F G a) : Balanced W F (coendSummandMap W a) := by
  intro j k
  let P := W.obj (Opposite.op k)
  let Q := W.obj (Opposite.op j)
  let A := j ⟶[V] k
  let X := F.obj j
  let X' := F.obj k
  let Y := G.obj j
  let s : P ⊗ A ⟶ Q := uncurry (W.map (Opposite.op k) (Opposite.op j))
  let f := uncurry (F.map j k)
  let g := uncurry (G.map j k)
  let a₀ := uncurry (a j)
  let a₁ := uncurry (a k)
  have hn : f ▷ Z ≫ a₁ = (swapLast X A Z).hom ≫ a₀ ▷ A ≫ g :=
    (naturality_uncurry _ _ _ _).mp (ha j k)
  let ιj : Q ⊗ Y ⟶ coend W G := ι W G j
  let ιk : P ⊗ G.obj k ⟶ coend W G := ι W G k
  have hb : s ▷ Y ≫ ιj = (α_ P A Y).hom ≫ P ◁ ((β_ A Y).hom ≫ g) ≫ ιk := by
    simpa only [presentation, P, Q, A, Y, s, g, ιj, ιk, Category.assoc] using!
      EnrichedTensorCoend.condition W G (j, k)
  have hs : (β_ A (X ⊗ Z)).hom ≫ (swapLast X A Z).inv =
      (α_ A X Z).inv ≫ (β_ A X).hom ▷ Z := by
    simp only [swapLast, braiding_tensor_right_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_inv, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
  change ((s ▷ X) ▷ Z) ≫ (α_ Q X Z).hom ≫ Q ◁ a₀ ≫ ιj =
    ((α_ P A X).hom ≫ P ◁ ((β_ A X).hom ≫ f)) ▷ Z ≫
      (α_ P X' Z).hom ≫ P ◁ a₁ ≫ ιk
  calc
    _ = (α_ (P ⊗ A) X Z).hom ≫ (P ⊗ A) ◁ a₀ ≫ (s ▷ Y) ≫ ιj := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    _ = (α_ (P ⊗ A) X Z).hom ≫ (α_ P A (X ⊗ Z)).hom ≫
        P ◁ ((β_ A (X ⊗ Z)).hom ≫ a₀ ▷ A ≫ g) ≫ ιk := by
      rw [hb, associator_naturality_right_assoc]
      rw [← whiskerLeft_comp_assoc, braiding_naturality_right_assoc]
    _ = (α_ (P ⊗ A) X Z).hom ≫ (α_ P A (X ⊗ Z)).hom ≫
        P ◁ ((α_ A X Z).inv ≫ (β_ A X).hom ▷ Z ≫ f ▷ Z ≫ a₁) ≫ ιk := by
      have hh : a₀ ▷ A ≫ g = (swapLast X A Z).inv ≫ f ▷ Z ≫ a₁ := by
        rw [hn, Iso.inv_hom_id_assoc]
      rw [hh, ← Category.assoc (β_ A (X ⊗ Z)).hom, hs]
      simp only [Category.assoc]
    _ = _ := by monoidal

/-- A parametrized natural family acts on the coend, preserving its weight. -/
def coendTensorMap (a : ∀ j, Z ⟶ (ihom (F.obj j)).obj (G.obj j)) (ha : IsNatural F G a) :
    coend W F ⊗ Z ⟶ coend W G :=
  EnrichedTensorCoend.tensorDesc (coendSummandMap W a) (coendSummandMap_balanced W a ha)

@[reassoc (attr := simp)]
theorem ι_coendTensorMap (a : ∀ j, Z ⟶ (ihom (F.obj j)).obj (G.obj j))
    (ha : IsNatural F G a) (j : J) :
    ι W F j ▷ Z ≫ coendTensorMap W a ha =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op j) ◁ uncurry (a j) ≫ ι W G j :=
  EnrichedTensorCoend.ι_tensorDesc _ (coendSummandMap_balanced W a ha) j

end TensorCoend

section PointwiseUniversalColimit

open MonoidalClosed (curry uncurry)

open private mapSections postcomp_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

variable {W : EnrichedFunctor V Jᵒᵖ V}
  {H : EnrichedFunctor V J (EnrichedFunctorCategory V D K)}
  {L : EnrichedFunctorCategory V D K} (c : Cocone W H L)
  (Y : EnrichedFunctorCategory V D K) {Z : V}

private abbrev evaluatedCocone (d : D) :=
  mapCocone (NaturalHom.evaluation d) c

private abbrev colimitSections (d : D) :=
  sections (opposite (column H d)) (Y.toEnrichedFunctor.obj d)

private def evaluateColimitFamily (d : D) :
    NaturalHom.obj W (sections (opposite H) Y) ⟶
      NaturalHom.obj W (colimitSections Y d (H := H)) :=
  eHomWhiskerLeft V (StrictEnrichedFunctor.of W)
    (show StrictEnrichedFunctor.of (sections (opposite H) Y) ⟶
        StrictEnrichedFunctor.of (colimitSections Y d (H := H)) from
      mapSections (NaturalHom.evaluation d) (opposite H) Y)

@[reassoc]
private theorem evaluateColimitFamily_π (d : D) (j : Jᵒᵖ) :
    evaluateColimitFamily (W := W) (H := H) Y d ≫ NaturalHom.π W (colimitSections Y d (H := H)) j =
      NaturalHom.π W (sections (opposite H) Y) j ≫
        (ihom (W.obj j)).map (NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d) := by
  unfold evaluateColimitFamily
  rw [postcomp_π]
  simp only [mapSections, MonoidalClosed.uncurry'_curry']
  rfl

private def colimitFamily (q : Z ⟶ NaturalHom.obj W (sections (opposite H) Y))
    (j : Jᵒᵖ) : W.obj j ⊗ Z ⟶ H.obj j.unop ⟶[V] Y :=
  uncurry (q ≫ NaturalHom.π W (sections (opposite H) Y) j)

private abbrev evaluatedColimitLeg (d : D) (j : Jᵒᵖ) :
    W.obj j ⟶ (H.obj j.unop).toEnrichedFunctor.obj d ⟶[V] L.toEnrichedFunctor.obj d :=
  leg c j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor L.toEnrichedFunctor d

private theorem colimitComparison_family {A : V} (d : D) (x : K)
    (a : A ⟶ L.toEnrichedFunctor.obj d ⟶[V] x) (j : Jᵒᵖ) :
    uncurry (a ≫ colimitComparison (evaluatedCocone c d) x ≫
        NaturalHom.π W (sections (opposite (column H d)) x) j) =
      (evaluatedColimitLeg c d j ⊗ₘ a) ≫ eComp V _ _ _ := by
  rw [colimitComparison_π, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let b := evaluatedColimitLeg c d j
  have h : leg (evaluatedCocone c d) j = b := mapCocone_leg _ c j
  rw [h]
  change W.obj j ◁ a ≫ b ▷ (L.toEnrichedFunctor.obj d ⟶[V] x) ≫
    eComp V ((H.obj j.unop).toEnrichedFunctor.obj d) (L.toEnrichedFunctor.obj d) x = _
  rw [← tensorHom_def'_assoc]

private theorem colimitLocal_eq_iff (d : D)
    (a : Z ⟶ L.toEnrichedFunctor.obj d ⟶[V] Y.toEnrichedFunctor.obj d)
    (q : Z ⟶ NaturalHom.obj W (sections (opposite H) Y)) :
    a ≫ colimitComparison (evaluatedCocone c d) (Y.toEnrichedFunctor.obj d) =
        q ≫ evaluateColimitFamily Y d ↔
      ∀ j, (evaluatedColimitLeg c d j ⊗ₘ a) ≫ eComp V _ _ _ =
        colimitFamily Y q j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d := by
  have hEq (j : Jᵒᵖ) :
      uncurry (q ≫ evaluateColimitFamily Y d ≫ NaturalHom.π W (colimitSections Y d (H := H)) j) =
        colimitFamily Y q j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d := by
    rw [evaluateColimitFamily_π, ← Category.assoc q, MonoidalClosed.uncurry_natural_right]
    rfl
  constructor
  · intro h j
    have hh := congrArg
      (fun f ↦ uncurry (f ≫ NaturalHom.π W (colimitSections Y d (H := H)) j)) h
    simpa only [Category.assoc, colimitComparison_family, hEq] using hh
  · intro h
    apply NaturalHom.hom_ext
    intro j
    apply MonoidalClosed.uncurry_injective
    simp only [Category.assoc, colimitComparison_family, hEq, h]

private theorem global_colimitFamily (f : Z ⟶ L ⟶[V] Y) (j : Jᵒᵖ) (d : D) :
    colimitFamily Y (f ≫ colimitComparison c Y) j ≫
        NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d =
      (evaluatedColimitLeg c d j ⊗ₘ (f ≫ NaturalHom.π L.toEnrichedFunctor Y.toEnrichedFunctor d)) ≫
          eComp V _ _ _ := by
  unfold colimitFamily
  simp only [Category.assoc, colimitComparison_π, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  rw [eComp_π, ← tensorHom_def'_assoc]
  let b : W.obj j ⟶ H.obj j.unop ⟶[V] L := leg c j
  change (b ⊗ₘ f) ≫ _ = _
  rw [tensorHom_comp_tensorHom_assoc]

private theorem colimit_test (h : ∀ d, IsColimit (evaluatedCocone c d)) (d : D) (x : K)
    {a b : Z ⟶ L.toEnrichedFunctor.obj d ⟶[V] x}
    (e : ∀ j : Jᵒᵖ, (evaluatedColimitLeg c d j ⊗ₘ a) ≫ eComp V _ _ _ =
      (evaluatedColimitLeg c d j ⊗ₘ b) ≫ eComp V _ _ _) : a = b := by
  have := (isWeightedColimit_iff _).mp (h d) x
  apply (cancel_mono (colimitComparison (evaluatedCocone c d) x)).mp
  apply NaturalHom.hom_ext
  intro j
  apply MonoidalClosed.uncurry_injective
  simp only [Category.assoc]
  exact (colimitComparison_family c d x a j).trans ((e j).trans (colimitComparison_family c d x b j).symm)

/-- A cocone in a functor category is universal if each evaluated cocone is universal. -/
theorem isColimit_of_evaluation (h : ∀ d, IsColimit (evaluatedCocone c d)) : IsColimit c := by
  apply (isWeightedColimit_iff c).mpr
  intro Y
  apply isIso_of_yoneda_map_bijective
  intro Z
  constructor
  · intro f g e
    apply NaturalHom.hom_ext
    intro d
    apply colimit_test c h d (Y.toEnrichedFunctor.obj d)
    intro j
    have hh := congrArg
      (fun q ↦ colimitFamily Y q j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d) e
    simpa only [global_colimitFamily] using hh
  · intro q
    let k (d : D) := colimitComparison (evaluatedCocone c d) (Y.toEnrichedFunctor.obj d)
    have (d : D) : IsIso (k d) := (isWeightedColimit_iff _).mp (h d) _
    let a (d : D) : Z ⟶ L.toEnrichedFunctor.obj d ⟶[V] Y.toEnrichedFunctor.obj d :=
      (q ≫ evaluateColimitFamily Y d) ≫ inv (k d)
    have ha (d : D) : a d ≫ k d = q ≫ evaluateColimitFamily Y d := by
      dsimp only [a]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hm (d : D) (j : Jᵒᵖ) : (evaluatedColimitLeg c d j ⊗ₘ a d) ≫ eComp V _ _ _ =
        colimitFamily Y q j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d :=
      (colimitLocal_eq_iff c Y d (a d) q).mp (ha d) j
    have hn : IsNatural L.toEnrichedFunctor Y.toEnrichedFunctor a := by
      intro d e
      apply colimit_test c h d (Y.toEnrichedFunctor.obj e)
      intro j
      apply precompose_naturality_at (fun d ↦ evaluatedColimitLeg c d j) a
        (NaturalHom.naturality_of_hom (leg c j)) d e
      simp only [hm]
      exact NaturalHom.naturality_of_hom (colimitFamily Y q j) d e
    refine ⟨NaturalHom.lift a hn, ?_⟩
    apply NaturalHom.hom_ext
    intro j
    apply MonoidalClosed.uncurry_injective
    apply NaturalHom.hom_ext
    intro d
    change colimitFamily Y (NaturalHom.lift a hn ≫ colimitComparison c Y) j ≫
      NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d =
      colimitFamily Y q j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor Y.toEnrichedFunctor d
    rw [global_colimitFamily, NaturalHom.lift_π, hm]

end PointwiseUniversalColimit

section PointwiseColimit

open MonoidalClosed (curry uncurry)
open EnrichedTensorCoend (coend ι)

variable (W : EnrichedFunctor V Jᵒᵖ V) (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))

private abbrev colimitObj (d : D) := coend W (column H d)

private def colimitAction (d e : D) : colimitObj W H d ⊗ (d ⟶[V] e) ⟶ colimitObj W H e :=
  coendTensorMap W (fun j ↦ (H.obj j).toEnrichedFunctor.map d e) (naturality_column H d e)

@[reassoc (attr := simp)]
private theorem ι_colimitAction (d e : D) (j : J) :
    ι W (column H d) j ▷ (d ⟶[V] e) ≫ colimitAction W H d e =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op j) ◁ uncurry ((H.obj j).toEnrichedFunctor.map d e) ≫
        ι W (column H e) j :=
  ι_coendTensorMap W _ (naturality_column H d e) j

private theorem colimitAction_id (d : D) :
    colimitObj W H d ◁ eId V d ≫ colimitAction W H d d = (ρ_ _).hom := by
  let a : coend W (column H d) ⊗ 𝟙_ V ⟶ coend W (column H d) :=
    colimitObj W H d ◁ eId V d ≫ colimitAction W H d d
  let b : coend W (column H d) ⊗ 𝟙_ V ⟶ coend W (column H d) := (ρ_ (colimitObj W H d)).hom
  change a = b
  refine EnrichedTensorCoend.tensor_hom_ext (W := W) (H := column H d) (f := a) (g := b) ?_
  intro j
  let P := W.obj (Opposite.op j)
  let X := (column H d).obj j
  let q : P ⊗ X ⟶ colimitObj W H d := ι W (column H d) j
  change q ▷ (𝟙_ V) ≫ colimitObj W H d ◁ eId V d ≫ _ = q ▷ (𝟙_ V) ≫ (ρ_ _).hom
  rw [← whisker_exchange_assoc]
  change (P ⊗ X) ◁ eId V d ≫ (ι W (column H d) j ▷ (d ⟶[V] d)) ≫ _ = _
  rw [ι_colimitAction]
  change (P ⊗ X) ◁ eId V d ≫ (α_ P X (d ⟶[V] d)).hom ≫
    P ◁ uncurry ((H.obj j).toEnrichedFunctor.map d d) ≫ q = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  have h : X ◁ eId V d ≫ uncurry ((H.obj j).toEnrichedFunctor.map d d) = (ρ_ X).hom := by
    have h := congrArg uncurry ((H.obj j).toEnrichedFunctor.map_id d)
    rw [MonoidalClosed.uncurry_natural_left] at h
    exact h.trans (MonoidalClosed.uncurry_curry _)
  rw [h, rightUnitor_naturality]
  monoidal

private theorem colimitAction_comp (d e f : D) :
    colimitObj W H d ◁ eComp V d e f ≫ colimitAction W H d f =
      (α_ _ _ _).inv ≫ colimitAction W H d e ▷ (e ⟶[V] f) ≫ colimitAction W H e f := by
  apply EnrichedTensorCoend.tensor_hom_ext
  intro j
  let A := d ⟶[V] e
  let B := e ⟶[V] f
  let P := W.obj (Opposite.op j)
  let X := (column H d).obj j
  let Y := (column H e).obj j
  let q : P ⊗ X ⟶ colimitObj W H d := ι W (column H d) j
  change (q ▷ (A ⊗ B)) ≫ _ = (q ▷ (A ⊗ B)) ≫ _
  rw [← whisker_exchange_assoc]
  change (P ⊗ X) ◁ eComp V d e f ≫ (ι W (column H d) j ▷ (d ⟶[V] f)) ≫ _ = _
  rw [ι_colimitAction]
  let qf : P ⊗ (column H f).obj j ⟶ colimitObj W H f := ι W (column H f) j
  change (P ⊗ X) ◁ eComp V d e f ≫ (α_ P X (d ⟶[V] f)).hom ≫
    P ◁ uncurry ((H.obj j).toEnrichedFunctor.map d f) ≫ qf = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  have h : X ◁ eComp V d e f ≫ uncurry ((H.obj j).toEnrichedFunctor.map d f) =
      (α_ X A B).inv ≫ uncurry ((H.obj j).toEnrichedFunctor.map d e) ▷ B ≫
        uncurry ((H.obj j).toEnrichedFunctor.map e f) := by
    have hh := congrArg uncurry ((H.obj j).toEnrichedFunctor.map_comp d e f)
    rw [MonoidalClosed.uncurry_natural_left] at hh
    exact hh.trans (uncurry_enriched_comp _ _)
  rw [h, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
  change _ = (α_ (P ⊗ X) A B).inv ≫
    (ι W (column H d) j ▷ A ≫ colimitAction W H d e) ▷ B ≫ colimitAction W H e f
  rw [ι_colimitAction, comp_whiskerRight_assoc, comp_whiskerRight_assoc, ι_colimitAction]
  monoidal

/-- The functor of pointwise tensor coends with the actions induced on the summands. -/
def colimitFunctor : EnrichedFunctor V D V where
  obj := colimitObj W H
  map d e := curry (colimitAction W H d e)
  map_id d := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact (colimitAction_id W H d).trans (MonoidalClosed.uncurry_curry _).symm
  map_comp d e f := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_enriched_comp, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    exact colimitAction_comp W H d e f

open private naturality_uncurry swapLast from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTensorCoend
open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private abbrev colimitVertex : EnrichedFunctorCategory V D V :=
  StrictEnrichedFunctor.of (colimitFunctor W H)

private def localColimitLeg (j : Jᵒᵖ) (d : D) :
    W.obj j ⟶ (ihom ((H.obj j.unop).toEnrichedFunctor.obj d)).obj (colimitObj W H d) :=
  curry ((β_ ((H.obj j.unop).toEnrichedFunctor.obj d) (W.obj j)).hom ≫ ι W (column H d) j.unop)

private theorem localColimitLeg_natural (j : Jᵒᵖ) :
    IsNatural (H.obj j.unop).toEnrichedFunctor (colimitFunctor W H) (localColimitLeg W H j) := by
  intro d e
  apply (naturality_uncurry _ _ _ _).mpr
  simp only [localColimitLeg, MonoidalClosed.uncurry_curry, comp_whiskerRight_assoc]
  let A := d ⟶[V] e
  let P := W.obj j
  let X := (H.obj j.unop).toEnrichedFunctor.obj d
  let X' := (H.obj j.unop).toEnrichedFunctor.obj e
  let f := uncurry ((H.obj j.unop).toEnrichedFunctor.map d e)
  let q : P ⊗ X ⟶ colimitObj W H d := ι W (column H d) j.unop
  let q' : P ⊗ X' ⟶ colimitObj W H e := ι W (column H e) j.unop
  change f ▷ P ≫ (β_ X' P).hom ≫ q' =
    (swapLast X A P).hom ≫ (β_ X P).hom ▷ A ≫ q ▷ A ≫ uncurry (curry (colimitAction W H d e))
  rw [MonoidalClosed.uncurry_curry, braiding_naturality_left_assoc]
  have h : q ▷ A ≫ colimitAction W H d e = (α_ P X A).hom ≫ P ◁ f ≫ q' :=
    ι_colimitAction W H d e j.unop
  rw [h]
  change (β_ (X ⊗ A) P).hom ≫ _ = _
  simp only [swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    braiding_tensor_left_hom, Category.assoc]

/-- Coend injections assemble into a parametrized family on the functor category. -/
def colimitLeg (j : Jᵒᵖ) : W.obj j ⟶ H.obj j.unop ⟶[V] colimitVertex W H :=
  NaturalHom.lift (localColimitLeg W H j) (localColimitLeg_natural W H j)

@[reassoc (attr := simp)]
theorem colimitLeg_π (j : Jᵒᵖ) (d : D) :
    colimitLeg W H j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor (colimitFunctor W H) d =
      localColimitLeg W H j d :=
  NaturalHom.lift_π _ (localColimitLeg_natural W H j) d

private theorem colimitLeg_natural :
    IsLegFamily W (opposite H) (colimitVertex W H) (colimitLeg W H) := by
  intro j k
  apply NaturalHom.hom_ext
  intro d
  let L := colimitVertex W H
  let Ld := colimitObj W H d
  let Q := column H d
  let A := j ⟶[V] k
  let Fj := H.obj j.unop
  let Fk := H.obj k.unop
  have h := leg_natural (EnrichedTensorCoend.cocone W Q) j k
  change uncurry (W.map j k) ≫ leg (EnrichedTensorCoend.cocone W Q) k =
    leg (EnrichedTensorCoend.cocone W Q) j ▷ A ≫
      uncurry (Q.map k.unop j.unop ≫ curry (eComp V (Opposite.op Ld)
        (Opposite.op (Q.obj j.unop)) (Opposite.op (Q.obj k.unop)))) at h
  change (uncurry (W.map j k) ≫ colimitLeg W H k) ≫ NaturalHom.π Fk.toEnrichedFunctor
        (colimitFunctor W H) d =
    (colimitLeg W H j ▷ A ≫ uncurry (H.map k.unop j.unop ≫ curry (eComp V (Opposite.op L)
      (Opposite.op Fj) (Opposite.op Fk)))) ≫ NaturalHom.π Fk.toEnrichedFunctor (colimitFunctor W H) d
  simp only [eComp_op_eq, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    Category.assoc]
  have hc := eComp_π Fk Fj L d
  change eComp V Fk Fj L ≫ NaturalHom.π Fk.toEnrichedFunctor (colimitFunctor W H) d = _ at hc
  rw [hc]
  let m : A ⟶ Fk ⟶[V] Fj := H.map k.unop j.unop
  let b : W.obj j ⟶ Fj ⟶[V] L := colimitLeg W H j
  change uncurry (W.map j k) ≫ colimitLeg W H k ≫
      NaturalHom.π (H.obj k.unop).toEnrichedFunctor (colimitFunctor W H) d =
    b ▷ A ≫ (Fj ⟶[V] L) ◁ m ≫ (β_ (Fj ⟶[V] L) (Fk ⟶[V] Fj)).hom ≫
      (NaturalHom.π Fk.toEnrichedFunctor Fj.toEnrichedFunctor d ⊗ₘ
        NaturalHom.π Fj.toEnrichedFunctor L.toEnrichedFunctor d) ≫ eComp V _ _ _
  rw [colimitLeg_π, ← tensorHom_def_assoc, braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]
  change _ = (β_ (W.obj j) A).hom ≫
      ((m ≫ NaturalHom.π Fk.toEnrichedFunctor Fj.toEnrichedFunctor d) ⊗ₘ
        (colimitLeg W H j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor (colimitFunctor W H) d)) ≫
      eComp V _ _ _
  rw [colimitLeg_π]
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    eComp_op_eq] at h
  let bj : W.obj j ⟶ (ihom (Q.obj j.unop)).obj Ld := leg (EnrichedTensorCoend.cocone W Q) j
  let p : A ⟶ (ihom (Q.obj k.unop)).obj (Q.obj j.unop) := Q.map k.unop j.unop
  change uncurry (W.map j k) ≫ leg (EnrichedTensorCoend.cocone W Q) k =
      bj ▷ A ≫ (ihom (Q.obj j.unop)).obj Ld ◁ p ≫ (β_ _ _).hom ≫
        eComp V (Q.obj k.unop) (Q.obj j.unop) Ld at h
  rw [← tensorHom_def_assoc, braiding_naturality_assoc] at h
  simpa only [bj, EnrichedTensorCoend.cocone_leg, localColimitLeg] using! h

/-- The colimit cocone is obtained from the canonical injections. -/
def pointwiseCocone : Cocone W H (colimitVertex W H) :=
  ofLegs (colimitLeg_natural W H)

@[simp]
theorem pointwiseCocone_leg (j : Jᵒᵖ) : leg (pointwiseCocone W H) j = colimitLeg W H j :=
  ofLegs_leg _ j

theorem mapPointwiseCocone (d : D) :
    mapCocone (NaturalHom.evaluation d) (pointwiseCocone W H) =
      EnrichedTensorCoend.cocone W (column H d) := by
  apply family_ext
  intro j
  change leg (mapCocone (NaturalHom.evaluation d) (pointwiseCocone W H)) j =
    leg (EnrichedTensorCoend.cocone W (column H d)) j
  rw [mapCocone_leg, pointwiseCocone_leg, EnrichedTensorCoend.cocone_leg]
  change colimitLeg W H j ≫ NaturalHom.π (H.obj j.unop).toEnrichedFunctor (colimitFunctor W H) d = _
  rw [colimitLeg_π]
  rfl

theorem isColimit_pointwiseCocone : IsColimit (pointwiseCocone W H) := by
  apply isColimit_of_evaluation
  intro d
  change IsColimit (mapCocone (NaturalHom.evaluation d) (pointwiseCocone W H))
  rw [mapPointwiseCocone]
  exact EnrichedTensorCoend.isColimit_cocone W (column H d)

end PointwiseColimit

open MonoidalClosed (uncurry) in
/-- Small weighted colimits in enriched functor categories have the pointwise coend formula. -/
theorem pointwiseColimit : EnrichedPointwiseSpec.PointwiseColimit.{w, v, i} := by
  intro V _ _ _ J D _ _ ops
  have hops := ops_unique ops
  subst ops
  intro W H
  refine ⟨colimitVertex W H, pointwiseCocone W H, fun _ ↦ rfl, isColimit_pointwiseCocone W H, ?_⟩
  intro d j
  change uncurry (leg (pointwiseCocone W H) j ≫
    NaturalHom.π (H.obj j.unop).toEnrichedFunctor (colimitFunctor W H) d) = _
  rw [pointwiseCocone_leg, colimitLeg_π]
  simp only [localColimitLeg, MonoidalClosed.uncurry_curry, eqToHom_refl, Category.comp_id]
  rfl

section UniversalVertices

open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics

variable {W : EnrichedFunctor V J V} {T : EnrichedFunctor V J Kᵒᵖ} {x y : K}
  (c : SectionCone W T x)

private theorem changeVertex_comparison (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) :
    NaturalHom.strictEquiv W (sections T y) (changeVertex c f) =
      ForgetEnrichment.homTo V f ≫ comparison c y := by
  let S := sectionsFunctor T
  let g : S.obj x ⟶ S.obj y :=
    (eHomEquiv V).symm (ForgetEnrichment.homTo V f ≫ S.map x y)
  change eHomEquiv V (c ≫ g) =
    ForgetEnrichment.homTo V f ≫ S.map x y ≫ eHomWhiskerRight V c (S.obj y)
  rw [eHomEquiv_comp, ← Category.assoc (ForgetEnrichment.homTo V f),
    eHomWhiskerRight, leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
  have hg : eHomEquiv V g = ForgetEnrichment.homTo V f ≫ S.map x y :=
    (eHomEquiv V).apply_symm_apply _
  rw [hg]

private theorem changeVertex_bijective (hc : IsUniversal c) (y : K) :
    Function.Bijective (fun f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y ↦ changeVertex c f) := by
  have := (isUniversal_iff c).mp hc y
  constructor
  · intro f g h
    have hh := congrArg (NaturalHom.strictEquiv W (sections T y)) h
    rw [changeVertex_comparison, changeVertex_comparison] at hh
    exact congrArg (ForgetEnrichment.homOf V) ((cancel_mono (comparison c y)).mp hh)
  · intro c'
    let f := ForgetEnrichment.homOf V
      (NaturalHom.strictEquiv W (sections T y) c' ≫ inv (comparison c y))
    refine ⟨f, (NaturalHom.strictEquiv W (sections T y)).injective ?_⟩
    rw [changeVertex_comparison]
    simp only [f, ForgetEnrichment.homTo_homOf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Universal weighted families are related by an isomorphism respecting all their legs. -/
theorem universalVertexIso (hc : IsUniversal c) (c' : SectionCone W T y) (hc' : IsUniversal c') :
    ∃ f : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V y, changeVertex c f.hom = c' := by
  obtain ⟨f, hf⟩ := (changeVertex_bijective c hc y).2 c'
  obtain ⟨g, hg⟩ := (changeVertex_bijective c' hc' x).2 c
  change changeVertex c f = c' at hf
  change changeVertex c' g = c at hg
  have compVertex {a b z : K} (e : SectionCone W T a)
      (f₁ : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
      (f₂ : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V z) :
      changeVertex e (f₁ ≫ f₂) = changeVertex (changeVertex e f₁) f₂ := by
    apply family_ext
    intro j
    change leg (changeVertex e (f₁ ≫ f₂)) j = leg (changeVertex (changeVertex e f₁) f₂) j
    rw [changeVertex_leg, changeVertex_leg, changeVertex_leg, eHomWhiskerLeft_comp, Category.assoc]
  have idVertex {a : K} (e : SectionCone W T a) :
      changeVertex e (𝟙 (ForgetEnrichment.of V a)) = e := by
    apply family_ext
    intro j
    change leg (changeVertex e (𝟙 (ForgetEnrichment.of V a))) j = leg e j
    rw [changeVertex_leg]
    have hi := eHomWhiskerLeft_id V (ForgetEnrichment.of V (T.obj j).unop) (ForgetEnrichment.of V a)
    exact (congrArg (leg e j ≫ ·) hi).trans (Category.comp_id _)
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (changeVertex_bijective c hc x).1
    change changeVertex c (f ≫ g) = changeVertex c (𝟙 _)
    rw [compVertex, hf, hg, idVertex]
  · apply (changeVertex_bijective c' hc' y).1
    change changeVertex c' (g ≫ f) = changeVertex c' (𝟙 _)
    rw [compVertex, hg, hf, idVertex]

private theorem mapFamily_changeVertex
    {M : Type*} [EnrichedCategory V M] (F : EnrichedFunctor V K M)
    (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V y) :
    mapFamily F (changeVertex c f) = changeVertex (x' := F.obj y) (mapFamily F c) (F.forget.map f) := by
  let g : ForgetEnrichment.of V (F.obj x) ⟶ ForgetEnrichment.of V (F.obj y) := F.forget.map f
  apply family_ext
  intro j
  change leg (mapFamily F (changeVertex c f)) j = leg (changeVertex (mapFamily F c) g) j
  rw [mapFamily_leg, changeVertex_leg, changeVertex_leg, mapFamily_leg, Category.assoc, Category.assoc]
  have h := map_postcomp F (T.obj j).unop (ForgetEnrichment.homTo V f)
  exact congrArg (leg c j ≫ ·) h

private theorem mapFamily_isUniversal_of_reference
    {M : Type*} [EnrichedCategory V M] (F : EnrichedFunctor V K M)
    (hc : IsUniversal c) (hm : IsUniversal (mapFamily F c))
    (c' : SectionCone W T y) (hc' : IsUniversal c') :
    IsUniversal (mapFamily F c') := by
  obtain ⟨f, hf⟩ := universalVertexIso c hc c' hc'
  rw [← hf, mapFamily_changeVertex]
  exact isUniversal_changeVertex (mapFamily F c) (F.forget.mapIso f) hm

end UniversalVertices

section Evaluation

open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

variable {H : EnrichedFunctor V J (EnrichedFunctorCategory V D V)}
  {L : EnrichedFunctorCategory V D V}

/-- Evaluation at all objects detects and preserves weighted colimit cocones. -/
theorem isColimit_iff_evaluation {W : EnrichedFunctor V Jᵒᵖ V} (c : Cocone W H L) :
    IsColimit c ↔ ∀ d : D, IsColimit (mapCocone (NaturalHom.evaluation d) c) := by
  refine ⟨fun h d ↦ ?_, isColimit_of_evaluation c⟩
  have hm : IsColimit (mapCocone (NaturalHom.evaluation d) (pointwiseCocone W H)) := by
    rw [mapPointwiseCocone]
    exact EnrichedTensorCoend.isColimit_cocone W (column H d)
  exact mapFamily_isUniversal_of_reference (pointwiseCocone W H) (NaturalHom.evaluation d)
    (isColimit_pointwiseCocone W H) hm c h

/-- Evaluation at all objects detects and preserves weighted limit cones. -/
theorem isLimit_iff_evaluation {U : EnrichedFunctor V J V} (c : Cone U H L) :
    IsLimit c ↔ ∀ d : D, IsLimit (mapCone (NaturalHom.evaluation d) c) := by
  refine ⟨fun h d ↦ ?_, isLimit_of_evaluation c⟩
  have hm : IsLimit (mapCone (NaturalHom.evaluation d) (pointwiseCone U H)) := by
    rw [mapPointwiseCone]
    exact EnrichedTensorCoend.isLimit_cone U (column H d)
  exact mapFamily_isUniversal_of_reference (pointwiseCone U H) (opposite (NaturalHom.evaluation d))
    (isLimit_pointwiseCone U H) hm c h

end Evaluation

open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

theorem colimitIffPointwise : EnrichedPointwiseSpec.ColimitIffPointwise.{w, v, i} := by
  intro V _ _ _ J D _ _ ops
  have := ops_unique ops
  subst ops
  intro W H L c
  refine (isColimit_iff_evaluation c).trans ⟨fun h d ↦ ?_, fun h d ↦ ?_⟩
  · exact ⟨mapCocone (NaturalHom.evaluation d) c, h d, mapCocone_leg _ c⟩
  · obtain ⟨c', hc', hl⟩ := h d
    have he : c' = mapCocone (NaturalHom.evaluation d) c := family_ext fun j ↦ by
      have hm := mapCocone_leg (NaturalHom.evaluation d) c j
      exact (hl j).trans hm.symm
    exact he ▸ hc'

theorem limitIffPointwise : EnrichedPointwiseSpec.LimitIffPointwise.{w, v, i} := by
  intro V _ _ _ J D _ _ ops
  have := ops_unique ops
  subst ops
  intro U H L c
  refine (isLimit_iff_evaluation c).trans ⟨fun h d ↦ ?_, fun h d ↦ ?_⟩
  · exact ⟨mapCone (NaturalHom.evaluation d) c, h d, mapCone_leg _ c⟩
  · obtain ⟨c', hc', hl⟩ := h d
    have he : c' = mapCone (NaturalHom.evaluation d) c := family_ext fun j ↦ by
      have hm := mapCone_leg (NaturalHom.evaluation d) c j
      exact (hl j).trans hm.symm
    exact he ▸ hc'

section RestrictionPreservation

private theorem isUniversal_of_diagram_eq {M : Type*} [EnrichedCategory V M]
    {W : EnrichedFunctor V J V} {T T' : EnrichedFunctor V J Mᵒᵖ} {x : M}
    (h : T = T') (c : SectionCone W T x) (c' : SectionCone W T' x)
    (hl : ∀ j, HEq (leg c j) (leg c' j)) (hc : IsUniversal c) : IsUniversal c' := by
  subst T'
  have hcc : c = c' := family_ext (fun j ↦ eq_of_heq (hl j))
  exact hcc ▸ hc

variable (S : EnrichedFunctor V E D)
  (H : EnrichedFunctor V J (EnrichedFunctorCategory V D V))

private theorem column_restriction (e : E) :
    column (H.comp V (restriction S)) e = column H (S.obj e) := by
  refine EnrichedFunctor.ext V (F := column (H.comp V (restriction S)) e)
    (G := column H (S.obj e)) (fun _ ↦ rfl) ?_
  intro j k
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, Category.assoc]
  change H.map j k ≫ (restriction S).map (H.obj j) (H.obj k) ≫
    NaturalHom.π ((restriction S).obj (H.obj j)).toEnrichedFunctor
      ((restriction S).obj (H.obj k)).toEnrichedFunctor e =
    H.map j k ≫ NaturalHom.π (H.obj j).toEnrichedFunctor (H.obj k).toEnrichedFunctor (S.obj e)
  rw [restriction_map_π]

/-- Restriction preserves every small weighted colimit. -/
theorem restriction_preservesColimit (W : EnrichedFunctor V Jᵒᵖ V) :
    PreservesColimit (restriction S) W H := by
  apply (preservesColimit_iff _ _ _).mpr
  intro L c hc
  apply (isColimit_iff_evaluation _).mpr
  intro e
  let c₁ := mapCocone (NaturalHom.evaluation (S.obj e)) c
  let c₂ := mapCocone (NaturalHom.evaluation e) (mapCocone (restriction S) c)
  have h : opposite (column H (S.obj e)) = opposite (column (H.comp V (restriction S)) e) :=
    congrArg opposite (column_restriction S H e).symm
  refine isUniversal_of_diagram_eq h c₁ c₂ ?_ ((isColimit_iff_evaluation c).mp hc (S.obj e))
  intro j
  have h₁ := mapCocone_leg (NaturalHom.evaluation (S.obj e)) c j
  have h₂ := mapCocone_leg (NaturalHom.evaluation e) (mapCocone (restriction S) c) j
  have h₃ := mapCocone_leg (restriction S) c j
  change leg c₂ j = _ at h₂
  rw [h₃, Category.assoc] at h₂
  change leg c₂ j = leg c j ≫ (restriction S).map (H.obj j.unop) L ≫
    NaturalHom.π ((restriction S).obj (H.obj j.unop)).toEnrichedFunctor
      ((restriction S).obj L).toEnrichedFunctor e at h₂
  rw [restriction_map_π] at h₂
  exact heq_of_eq (h₁.trans h₂.symm)

/-- Restriction preserves every small weighted limit. -/
theorem restriction_preservesLimit (U : EnrichedFunctor V J V) :
    PreservesLimit (restriction S) U H := by
  apply (preservesLimit_iff _ _ _).mpr
  intro L c hc
  apply (isLimit_iff_evaluation _).mpr
  intro e
  let c₁ := mapCone (NaturalHom.evaluation (S.obj e)) c
  let c₂ := mapCone (NaturalHom.evaluation e) (mapCone (restriction S) c)
  have h : doubleOpposite (column H (S.obj e)) =
      doubleOpposite (column (H.comp V (restriction S)) e) :=
    congrArg doubleOpposite (column_restriction S H e).symm
  refine isUniversal_of_diagram_eq h c₁ c₂ ?_ ((isLimit_iff_evaluation c).mp hc (S.obj e))
  intro j
  have h₁ := mapCone_leg (NaturalHom.evaluation (S.obj e)) c j
  have h₂ := mapCone_leg (NaturalHom.evaluation e) (mapCone (restriction S) c) j
  have h₃ := mapCone_leg (restriction S) c j
  change leg c₂ j = _ at h₂
  rw [h₃, Category.assoc] at h₂
  change leg c₂ j = leg c j ≫ (restriction S).map L (H.obj j) ≫
    NaturalHom.π ((restriction S).obj L).toEnrichedFunctor
      ((restriction S).obj (H.obj j)).toEnrichedFunctor e at h₂
  rw [restriction_map_π] at h₂
  exact heq_of_eq (h₁.trans h₂.symm)

end RestrictionPreservation

theorem restrictionPreserves : EnrichedPointwiseSpec.RestrictionPreserves.{w, v, i} := by
  intro V _ _ _ D E _ _ opsD opsE
  have hd := ops_unique opsD
  have he := ops_unique opsE
  subst opsD
  subst opsE
  intro S
  refine ⟨restriction S, fun _ ↦ rfl, fun F G e ↦ heq_of_eq (restriction_map_π S F G e), ?_⟩
  intro J _
  exact ⟨fun W H ↦ restriction_preservesColimit S H W, fun U H ↦ restriction_preservesLimit S H U⟩

end TopicsUA.EnrichedPointwise

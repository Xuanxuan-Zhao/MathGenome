import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedMonadRecovery
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadToTheory
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedTheoryToMonad
/-! Recovery of the monad from its free arity theory. -/

noncomputable section

namespace TopicsUA.WeightedMonadRecovery

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory BraidedCategory Opposite
open scoped MonoidalClosed
open MonoidalClosed (curry curry' uncurry uncurry')
open EnrichedNaturalHomSpec (Presheaf proj homObj)
open EnrichedTheorySpec
open EnrichedFreeArityAlgebrasSpec (ArityLaws arityComp freeObj extendHom restrictHom pureMap)
open EnrichedMonadSpec (MonadData HomData AlgebraData AlgebraOperations appHom)
open EnrichedPresheafMonadSpec (Presentation component)
open WeightedLimitsSpec (Cocone IsColimit leg homFrom homTo opposite)
open WeightedLimits (mapCocone mapCocone_leg preservesColimit_iff changeVertex changeVertex_leg)
open WeightedArityNerveSpec
open WeightedTheoryToMonadSpec (Realization arity)
open WeightedMonadRecoverySpec
open WeightClassSpec (Operations)

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

open private freeExtension_continuous from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadToTheory
open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private component_precomp component_postcomp component_comp component_id
  monad_map_summand monad_component_summand swap
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad
open private whisker_middle from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
open private extend_restrict from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedFreeArityAlgebras
open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
open private strictIsoOfComponents comparisonAt app_comp app_id strict_ext
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

universe w v i u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
  {Φ : WeightClassSpec.Class.{w,v,i} V}
  (ι : EnrichedFunctor V A K) (hι : WeightClassSpec.Cocontinuous Φ ι)

local notation "eP" => EnrichedPointwiseSpec.enrichment
local notation "⟪" X "⟫" => ForgetEnrichment.of V X

/-- Use the same labelled free theory as the monad-to-theory functor. -/
def freeTheory (P : MonadData V K) : FreeTheory Φ ι P where
  laws := FreeArity.laws P ι (EnrichedAlgebra.operations P)
  pure := FreeArity.pure P ι
  labels := rfl
  pure_homs := fun _ _ ↦ HEq.rfl
  continuous := freeExtension_continuous Φ ι hι P

variable (P : MonadData V K)

section Kernel

local notation "E" => FreeTheory.theory (freeTheory ι hι P)

variable {opsA : Operations V Aᵒᵖ} {opsB : Operations V (Lawvere.L E)ᵒᵖᵒᵖ}

private theorem projection_transport {F G F' G' : EnrichedFunctor V Aᵒᵖ V}
    (hx : F = F') (hy : G = G') (a : Aᵒᵖ) :
    HEq (eqToHom (congrArg₂ homObj hx hy) ≫ proj F' G' a) (proj F G a) := by
  subst F' G'
  simp

private theorem comp_heq {X Y Y' Z Z' : V} (hy : Y = Y') (hz : Z = Z')
    {f : X ⟶ Y} {f' : X ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst Y' Z'
  cases hf
  cases hg
  rfl

private theorem nerve_eq {opsA : Operations V Aᵒᵖ}
    (N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A))
    (hn : HasNerveAction opsA ι N) :
    HEq N (WeightedArityNerve.nerve ι) := by
  cases ops_unique opsA
  let N' := WeightedArityNerve.nerve ι
  apply heq_of_eq
  have ho (x : K) : N.obj x = N'.obj x := hn.1 x
  refine EnrichedFunctor.ext V ho ?_
  intro x y
  apply NaturalHom.hom_ext
  intro a
  have hx : (N.obj x).toEnrichedFunctor = (N'.obj x).toEnrichedFunctor := hn.1 x
  have hy : (N.obj y).toEnrichedFunctor = (N'.obj y).toEnrichedFunctor := hn.1 y
  have hh := projection_transport hx hy a
  have hnxy := (hn.2 x y a).trans (heq_of_eq
    (WeightedLimits.sectionsFunctor_map_π (opposite ι) x y a).symm)
  change (N.map x y ≫ eqToHom (congrArg₂ homObj hx hy)) ≫
    proj (N'.obj x).toEnrichedFunctor (N'.obj y).toEnrichedFunctor a =
      N'.map x y ≫ proj (N'.obj x).toEnrichedFunctor (N'.obj y).toEnrichedFunctor a
  rw [Category.assoc]
  exact eq_of_heq ((comp_heq rfl (congrArg₂ (fun F G ↦
    (ihom (F.obj a)).obj (G.obj a)) hx hy).symm
    (HEq.rfl (a := N.map x y)) hh).trans hnxy)

private theorem pure_then_free (a b c : A) :
    (pureMap P ι a b ▷ (ι.obj b ⟶[V] P.functor.obj (ι.obj c))) ≫
        arityComp P ι ⟨a⟩ ⟨b⟩ ⟨c⟩ =
      ι.map a b ▷ (ι.obj b ⟶[V] P.functor.obj (ι.obj c)) ≫
        eComp V (ι.obj a) (ι.obj b) (P.functor.obj (ι.obj c)) := by
  let f := extendHom P (ι.obj b) (freeObj P (ι.obj c))
  change (pureMap P ι a b ▷ _) ≫ _ ◁ f ≫ eComp V _ _ _ = _
  rw [pureMap, comp_whiskerRight_assoc, ← whisker_exchange_assoc, whisker_middle,
    ← whiskerLeft_comp_assoc]
  change _ ≫ _ ◁ (f ≫ restrictHom P (ι.obj b) (freeObj P (ι.obj c))) ≫ _ = _
  rw [extend_restrict, whiskerLeft_id, Category.id_comp]
  rfl

private theorem free_then_pure (a b c : A) :
    ((ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁ pureMap P ι b c) ≫
        arityComp P ι ⟨a⟩ ⟨b⟩ ⟨c⟩ =
      (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁
          (ι.map b c ≫ P.functor.map (ι.obj b) (ι.obj c)) ≫
        eComp V (ι.obj a) (P.functor.obj (ι.obj b)) (P.functor.obj (ι.obj c)) := by
  have h : pureMap P ι b c ≫ extendHom P (ι.obj b) (freeObj P (ι.obj c)) =
      ι.map b c ≫ P.functor.map (ι.obj b) (ι.obj c) := by
    simp only [pureMap, extendHom, Category.assoc]
    erw [reassoc_of% (map_postcomp P.functor (ι.obj b) (P.η.app (ι.obj c)))]
    change ι.map b c ≫ P.functor.map (ι.obj b) (ι.obj c) ≫
      eHomWhiskerLeft V ⟪P.functor.obj (ι.obj b)⟫ (P.functor.forget.map (appHom P.η (ι.obj c))) ≫
      eHomWhiskerLeft V ⟪P.functor.obj (ι.obj b)⟫ (appHom P.μ (ι.obj c)) = _
    rw [← eHomWhiskerLeft_comp, P.right_unit]
    exact congrArg (fun k ↦ ι.map b c ≫ P.functor.map (ι.obj b) (ι.obj c) ≫ k)
      (eHomWhiskerLeft_id V ⟪P.functor.obj (ι.obj b)⟫ ⟪P.functor.obj (ι.obj c)⟫) |>.trans
      (congrArg (ι.map b c ≫ ·) (Category.comp_id (P.functor.map (ι.obj b) (ι.obj c))))
  unfold arityComp
  rw [← whiskerLeft_comp_assoc]
  exact congrArg (fun k ↦ _ ◁ k ≫ _) h

private theorem kernelObject (b : A) :
    WeightedTheoryToMonadSpec.kernelPresheaf E b = nervePresheaf ι (P.functor.obj (ι.obj b)) := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro a c
  simp only [eqToHom_refl, Category.comp_id]
  change (pureMap P ι c.unop a.unop ≫ 𝟙 _) ≫ _ = ι.map c.unop a.unop ≫ _
  rw [Category.comp_id]
  apply MonoidalClosed.uncurry_injective
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change (_ ◁ pureMap P ι c.unop a.unop) ≫ eComp V (op ((arity E).obj b))
      (op ((arity E).obj a.unop)) (op ((arity E).obj c.unop)) =
    (_ ◁ ι.map c.unop a.unop) ≫ eComp V (op (P.functor.obj (ι.obj b)))
      (op (ι.obj a.unop)) (op (ι.obj c.unop))
  let L : EnrichedCategory V (Label A) :=
    WeightedMonadToTheorySpec.labelEnrichment P ι (freeTheory ι hι P).laws
  have hc := @doubleOpposite_comp V _ _ _ (Label A) L ⟨c.unop⟩ ⟨a.unop⟩ ⟨b⟩
  change (ι.obj a.unop ⟶[V] P.functor.obj (ι.obj b)) ◁ pureMap P ι c.unop a.unop ≫
    (β_ _ _).hom ≫ @eComp V _ _ (Label A)ᵒᵖᵒᵖ
      (letI := L; inferInstance) (op (op ⟨c.unop⟩)) (op (op ⟨a.unop⟩)) (op (op ⟨b⟩)) =
    (ι.obj a.unop ⟶[V] P.functor.obj (ι.obj b)) ◁ ι.map c.unop a.unop ≫
      (β_ _ _).hom ≫ eComp V (ι.obj c.unop) (ι.obj a.unop) (P.functor.obj (ι.obj b))
  rw [hc, braiding_naturality_right_assoc, braiding_naturality_right_assoc]
  exact congrArg (fun t ↦ (β_ _ _).hom ≫ t) (pure_then_free ι P c.unop a.unop b)

local notation "N" => WeightedArityNerve.nerve ι
local notation "ops" => NaturalHom.pointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)

private theorem kernel_map_uncurry (a b c : A) :
    uncurry ((arity E).map b c ≫
      (homFrom (V := V) ((arity E).obj a)).map ((arity E).obj b) ((arity E).obj c)) =
    (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁
      (ι.map b c ≫ P.functor.map (ι.obj b) (ι.obj c)) ≫
      eComp V (ι.obj a) (P.functor.obj (ι.obj b)) (P.functor.obj (ι.obj c)) := by
  letI := WeightedMonadToTheorySpec.labelEnrichment P ι (freeTheory ι hι P).laws
  simp only [MonoidalClosed.uncurry_natural_left]
  change _ ◁ (pureMap P ι b c ≫ 𝟙 _) ≫ uncurry (curry (eComp V
    (op (op (Label.mk a))) (op (op (Label.mk b))) (op (op (Label.mk c))))) = _
  rw [Category.comp_id, MonoidalClosed.uncurry_curry, doubleOpposite_comp]
  exact free_then_pure ι P a b c

private theorem nerve_map_uncurry (X Y : K) (a : A) :
    uncurry ((N).map X Y ≫ proj ((N).obj X).toEnrichedFunctor ((N).obj Y).toEnrichedFunctor (op a)) =
      eComp V (ι.obj a) X Y :=
  (congrArg uncurry (WeightedLimits.sectionsFunctor_map_π (opposite ι) X Y (op a))).trans
    (MonoidalClosed.uncurry_curry _)

private theorem nerve_component {X Y : K} (f : ⟪X⟫ ⟶ ⟪Y⟫) (a : A) :
    component ops ((N).forget.map f) a = enrichedPostcomp (ι.obj a) (ForgetEnrichment.homTo V f) := by
  change uncurry' ((ForgetEnrichment.homTo V f ≫ (N).map X Y) ≫
    proj ((N).obj X).toEnrichedFunctor ((N).obj Y).toEnrichedFunctor (op a)) = _
  rw [Category.assoc]
  have h := WeightedLimits.sectionsFunctor_map_π (opposite ι) X Y (op a)
  refine (congrArg (fun k ↦ uncurry' (ForgetEnrichment.homTo V f ≫ k)) h).trans ?_
  simp only [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rfl

private theorem kernel_eq {opsB : Operations V (Lawvere.L E)ᵒᵖᵒᵖ}
    (T : Realization E ops opsB N) :
    T.kernel = (ι.comp V P.functor).comp V N := by
  let H := (ι.comp V P.functor).comp V N
  have ho (b : A) : (T.kernel.obj b).toEnrichedFunctor = (H.obj b).toEnrichedFunctor :=
    (T.kernelAction.1 b).trans (kernelObject ι hι P b)
  refine EnrichedFunctor.ext V ho ?_
  intro b c
  apply NaturalHom.hom_ext
  rintro ⟨a⟩
  let d : Aᵒᵖ := op a
  have hh := projection_transport (ho b) (ho c) d
  have hc := T.kernelAction.2 b c d
  change (T.kernel.map b c ≫ eqToHom (congrArg₂ homObj (ho b) (ho c))) ≫
    proj (H.obj b).toEnrichedFunctor (H.obj c).toEnrichedFunctor d =
      H.map b c ≫ proj (H.obj b).toEnrichedFunctor (H.obj c).toEnrichedFunctor d
  rw [Category.assoc]
  refine eq_of_heq ((comp_heq rfl (congrArg₂ (fun F G ↦
    (ihom (F.obj d)).obj (G.obj d)) (ho b) (ho c)).symm
    (HEq.rfl (a := T.kernel.map b c)) hh).trans (hc.trans (heq_of_eq ?_)))
  apply MonoidalClosed.uncurry_injective
  rw [kernel_map_uncurry ι hι P a b c]
  simp only [H, EnrichedFunctor.comp_map, Category.assoc]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, whiskerLeft_comp_assoc]
  exact (congrArg (fun t ↦ (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁ ι.map b c ≫
    (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁ P.functor.map (ι.obj b) (ι.obj c) ≫ t)
    (nerve_map_uncurry ι (P.functor.obj (ι.obj b)) (P.functor.obj (ι.obj c)) a)).symm

private theorem mappedEvaluation_isColimit (hA : ArityHypotheses Φ ι)
    (hP : WeightClassSpec.Accessible Φ P.functor) (X : K) (hX : WeightClassSpec.Flat Φ (nervePresheaf ι X)) :
    IsColimit (mapCocone N (mapCocone P.functor (evaluationCocone ι X))) := by
  have h0 := WeightedArityNerve.evaluation_isColimit ι Φ hA X
  have h1 := (preservesColimit_iff P.functor _ ι).1 (hP _ hX ι) _ _ h0
  exact (preservesColimit_iff N _ _).1
    (WeightedArityNerve.nerve_accessible Φ ι hA.presentable _ hX _) _ _ h1

private theorem component_ext {opsA : Operations V Aᵒᵖ} :
    letI := eP opsA
    ∀ {W U : Presheaf V A} {f g : ⟪W⟫ ⟶ ⟪U⟫},
      (∀ a, component opsA f a = component opsA g a) → f = g := by
  letI := eP opsA
  intro W U f g h
  rw [← ForgetEnrichment.homOf_homTo V f, ← ForgetEnrichment.homOf_homTo V g]
  congr 1
  apply NaturalHom.hom_ext (F := W.toEnrichedFunctor) (G := U.toEnrichedFunctor)
  rintro ⟨d⟩
  have hd := congrArg curry' (h d)
  change curry' (uncurry' (ForgetEnrichment.homTo V f ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor (op d))) =
    curry' (uncurry' (ForgetEnrichment.homTo V g ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor (op d))) at hd
  simp only [MonoidalClosed.curry'_uncurry'] at hd
  exact hd

private theorem comparisonAt_exists {opsB : Operations V (Lawvere.L E)ᵒᵖᵒᵖ}
    (T : Realization E ops opsB N) (hA : ArityHypotheses Φ ι)
    (hP : WeightClassSpec.Accessible Φ P.functor) (X : K)
    (hX : WeightClassSpec.Flat Φ (nervePresheaf ι X)) :
    ∃ e : ⟪T.presheaf.monad.functor.obj ((N).obj X)⟫ ≅ ⟪(N).obj (P.functor.obj X)⟫,
      ∀ a b, T.presheaf.inclusion ((N).obj X) a b ≫ component ops e.hom a =
        WeightedMonadRecoverySpec.evaluation ι P X a b := by
  let W := (N).obj X
  let Y := T.presheaf.monad.functor.obj W
  let L := (N).obj (P.functor.obj X)
  let d := mapCocone N (mapCocone P.functor (evaluationCocone ι X))
  have hd := mappedEvaluation_isColimit ι P hA hP X hX
  obtain ⟨c, hc, hl⟩ := T.colimits W
  let H := (ι.comp V P.functor).comp V N
  have compare (J : EnrichedFunctor V A (Presheaf V A)) (c₀ : Cocone W.toEnrichedFunctor J Y)
      (hc₀ : IsColimit c₀)
      (hl₀ : ∀ a b : A, HEq
        (uncurry (leg c₀ (op b) ≫ proj (J.obj b).toEnrichedFunctor Y.toEnrichedFunctor (op a)))
        ((β_ (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) (ι.obj b ⟶[V] X)).hom ≫
          T.presheaf.inclusion W a b))
      (hj : J = H) : ∃ e : ⟪Y⟫ ≅ ⟪L⟫,
        ∀ a b, T.presheaf.inclusion W a b ≫ component ops e.hom a = WeightedMonadRecoverySpec.evaluation ι P X a b := by
    subst J
    obtain ⟨f, hf⟩ := EnrichedPointwise.universalVertexIso c₀ hc₀ d hd
    refine ⟨f, fun a b ↦ ?_⟩
    have hh := congrArg (fun k : Cocone W.toEnrichedFunctor H L ↦
      uncurry (leg k (op b) ≫ proj (H.obj b).toEnrichedFunctor L.toEnrichedFunctor (op a))) hf
    rw [changeVertex_leg, Category.assoc] at hh
    change uncurry (leg c₀ (op b) ≫ enrichedPostcomp (H.obj b) (ForgetEnrichment.homTo V f.hom) ≫
      proj (H.obj b).toEnrichedFunctor L.toEnrichedFunctor (op a)) = _ at hh
    have hh' := (component_postcomp ops (W := H.obj b) (U := Y) (T := L)
      (leg c₀ (op b)) a f.hom).symm.trans hh
    rw [eq_of_heq (hl₀ a b), Category.assoc] at hh'
    clear hh
    have hdleg : leg d (op b) =
        P.functor.map (ι.obj b) X ≫ (N).map (P.functor.obj (ι.obj b)) (P.functor.obj X) := by
      dsimp only [d]
      rw [mapCocone_leg, mapCocone_leg, WeightedArityNerve.evaluationCocone_leg]
      exact congrArg (· ≫ (N).map (P.functor.obj (ι.obj b)) (P.functor.obj X))
        (Category.id_comp (P.functor.map (ι.obj b) X))
    have hdc : uncurry (leg d (op b) ≫
        proj (H.obj b).toEnrichedFunctor L.toEnrichedFunctor (op a)) =
        (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁ P.functor.map (ι.obj b) X ≫
          eComp V (ι.obj a) (P.functor.obj (ι.obj b)) (P.functor.obj X) := by
      rw [hdleg, Category.assoc, MonoidalClosed.uncurry_natural_left]
      exact congrArg (fun t ↦ (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ◁ P.functor.map (ι.obj b) X ≫ t)
        (nerve_map_uncurry ι (P.functor.obj (ι.obj b)) (P.functor.obj X) a)
    rw [hdc] at hh'
    apply (cancel_epi (β_ (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) (ι.obj b ⟶[V] X)).hom).mp
    rw [hh', WeightedMonadRecoverySpec.evaluation, SymmetricCategory.symmetry_assoc]
  exact compare T.kernel c hc hl (kernel_eq ι hι P T)

private def pointIso {opsB : Operations V (Lawvere.L E)ᵒᵖᵒᵖ}
    (T : Realization E ops opsB N) (hA : ArityHypotheses Φ ι)
    (hP : WeightClassSpec.Accessible Φ P.functor)
    (hflat : ∀ X, WeightClassSpec.Flat Φ (nervePresheaf ι X)) (X : K) :
    ⟪T.presheaf.monad.functor.obj ((N).obj X)⟫ ≅ ⟪(N).obj (P.functor.obj X)⟫ :=
  Classical.choose (comparisonAt_exists ι hι P T hA hP X (hflat X))

@[reassoc]
private theorem pointIso_summand {opsB : Operations V (Lawvere.L E)ᵒᵖᵒᵖ}
    (T : Realization E ops opsB N) (hA : ArityHypotheses Φ ι)
    (hP : WeightClassSpec.Accessible Φ P.functor)
    (hflat : ∀ X, WeightClassSpec.Flat Φ (nervePresheaf ι X)) (X : K) (a b : A) :
    T.presheaf.inclusion ((N).obj X) a b ≫ component ops (pointIso ι hι P T hA hP hflat X).hom a =
      WeightedMonadRecoverySpec.evaluation ι P X a b :=
  Classical.choose_spec (comparisonAt_exists ι hι P T hA hP X (hflat X)) a b

end Kernel

section Extensionality

variable {A B : Type i} [EnrichedCategory V A] [EnrichedCategory V B]
  {opsA : Operations V Aᵒᵖ} {opsB : Operations V Bᵒᵖ} {j : EnrichedFunctor V A B}
  (S : Presentation opsA opsB j)

private theorem summand_tensor_ext (W : Presheaf V A) (a : A) {Z Y : V}
    {f g : (letI := eP opsA; (S.monad.functor.obj W).toEnrichedFunctor.obj (op a)) ⊗ Z ⟶ Y}
    (h : ∀ b, S.inclusion W a b ▷ Z ≫ f = S.inclusion W a b ▷ Z ≫ g) : f = g := by
  apply (cancel_epi (eqToHom (S.obj_eq W a).symm ▷ Z)).mp
  apply EnrichedTensorCoend.tensor_hom_ext (W := W.toEnrichedFunctor) (H := EnrichedChangeOfIndexSpec.kernel j (j.obj a))
  intro b
  simpa only [Presentation.inclusion, comp_whiskerRight, Category.assoc] using h b

private theorem summand_ext (W : Presheaf V A) (a : A) {Y : V}
    {f g : (letI := eP opsA; (S.monad.functor.obj W).toEnrichedFunctor.obj (op a)) ⟶ Y}
    (h : ∀ b, S.inclusion W a b ≫ f = S.inclusion W a b ≫ g) : f = g := by
  apply (cancel_epi (eqToHom (S.obj_eq W a).symm)).mp
  apply EnrichedTensorCoend.hom_ext (W := W.toEnrichedFunctor) (H := EnrichedChangeOfIndexSpec.kernel j (j.obj a))
  intro b
  simpa only [Presentation.inclusion, Category.assoc] using h b

end Extensionality

section Evaluation

private theorem swap_braid (U H Z : V) :
    swap U H Z ≫ (β_ (U ⊗ Z) H).hom =
      (β_ U H).hom ▷ Z ≫ (α_ H U Z).hom := by
  rw [braiding_tensor_left_hom]
  simp only [swap, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]

private theorem evaluation_natural (X Y : K) (a b : A) :
    WeightedMonadRecoverySpec.evaluation ι P X a b ▷ (X ⟶[V] Y) ≫
        (ι.obj a ⟶[V] P.functor.obj X) ◁ P.functor.map X Y ≫
        eComp V (ι.obj a) (P.functor.obj X) (P.functor.obj Y) =
      swap (ι.obj b ⟶[V] X) (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) (X ⟶[V] Y) ≫
        eComp V (ι.obj b) X Y ▷ (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ≫
        WeightedMonadRecoverySpec.evaluation ι P Y a b := by
  let F := P.functor
  unfold WeightedMonadRecoverySpec.evaluation
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    ← e_assoc', ← whisker_exchange_assoc, associator_naturality_middle_assoc]
  rw [braiding_naturality_left_assoc, ← Category.assoc (swap _ _ _) (β_ _ _).hom, swap_braid]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc]
  rw [associator_naturality_right_assoc]
  simp only [← whiskerLeft_comp_assoc, ← tensorHom_def'_assoc]
  rw [← P.functor.map_comp]

private theorem evaluation_unit (X : K) (a : A) :
    (ρ_ (ι.obj a ⟶[V] X)).inv ≫ (ι.obj a ⟶[V] X) ◁ P.η.app (ι.obj a) ≫
      WeightedMonadRecoverySpec.evaluation ι P X a a = enrichedPostcomp (ι.obj a) (P.η.app X) := by
  let F := P.functor
  let x := ι.obj a
  let η : 𝟙_ V ⟶ x ⟶[V] F.obj x := P.η.app x
  change (ρ_ _).inv ≫ (x ⟶[V] X) ◁ η ≫ (β_ _ _).hom ≫
    (x ⟶[V] F.obj x) ◁ F.map x X ≫ eComp V x (F.obj x) (F.obj X) = _
  rw [braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  have h := P.η.naturality_hom x X
  change 𝟙 (x ⟶[V] X) ≫ enrichedPostcomp x (P.η.app X) =
    F.map x X ≫ enrichedPrecomp (P.η.app x) (F.obj X) at h
  rw [Category.id_comp] at h
  exact h.symm

@[reassoc]
private theorem comp_postcomp {W X Y Z : K} (f : 𝟙_ V ⟶ Y ⟶[V] Z) :
    eComp V W X Y ≫ enrichedPostcomp W f =
      (W ⟶[V] X) ◁ enrichedPostcomp X f ≫ eComp V W X Z :=
  eComp_eHomWhiskerLeft V ⟪W⟫ ⟪X⟫ (ForgetEnrichment.homOf V f)

private theorem evaluation_map {P Q : MonadData V K} (p : HomData P Q) (X : K) (a b : A) :
    WeightedMonadRecoverySpec.evaluation ι P X a b ≫ enrichedPostcomp (ι.obj a) (p.toStrictNatTrans.app X) =
    (ι.obj b ⟶[V] X) ◁ WeightedMonadToTheorySpec.mapHom p ι a b ≫ WeightedMonadRecoverySpec.evaluation ι Q X a b := by
  let x := ι.obj a
  let y := ι.obj b
  have hf := p.toStrictNatTrans.naturality_hom y X
  unfold WeightedMonadRecoverySpec.evaluation WeightedMonadToTheorySpec.mapHom
  simp only [Category.assoc]
  rw [comp_postcomp, ← whiskerLeft_comp_assoc, hf, whiskerLeft_comp_assoc,
    braiding_naturality_right_assoc, ← whisker_exchange_assoc, whisker_middle]

private theorem evaluation_mul (X : K) (a b c : A) :
    (α_ _ _ _).hom ≫ (ι.obj c ⟶[V] X) ◁
        ((β_ _ _).hom ≫ arityComp P ι ⟨a⟩ ⟨b⟩ ⟨c⟩) ≫
      WeightedMonadRecoverySpec.evaluation ι P X a c =
    WeightedMonadRecoverySpec.evaluation ι P X b c ▷ (ι.obj a ⟶[V] P.functor.obj (ι.obj b)) ≫
      WeightedMonadRecoverySpec.evaluation ι P (P.functor.obj X) a b ≫
      enrichedPostcomp (ι.obj a) (P.μ.app X) := by
  let F := P.functor
  let x := ι.obj a
  let y := ι.obj b
  let z := ι.obj c
  let H := x ⟶[V] F.obj y
  let J := y ⟶[V] F.obj z
  let U := z ⟶[V] X
  let m := F.map z X
  let k := F.map y (F.obj z)
  let n := F.map (F.obj z) (F.obj X)
  let μz : 𝟙_ V ⟶ F.obj (F.obj z) ⟶[V] F.obj z := P.μ.app z
  let μX : 𝟙_ V ⟶ F.obj (F.obj X) ⟶[V] F.obj X := P.μ.app X
  let δ := enrichedPostcomp (F.obj y) μz
  let ε := enrichedPostcomp (F.obj y) μX
  let r := eComp V x (F.obj y) (F.obj z)
  let s := eComp V x (F.obj y) (F.obj X)
  let s₂ := eComp V x (F.obj y) (F.obj (F.obj X))
  let c₁ := eComp V (F.obj y) (F.obj (F.obj z)) (F.obj (F.obj X))
  let t : (U ⊗ J) ⊗ H ⟶ H ⊗ (J ⊗ U) :=
    (β_ (U ⊗ J) H).hom ≫ H ◁ (β_ U J).hom
  have braid : (α_ U J H).hom ≫ U ◁ (β_ J H).hom ≫ (β_ U (H ⊗ J)).hom =
      t ≫ (α_ H J U).inv := by
    dsimp only [t]
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
    simp only [Category.assoc]
  have hm : m ≫ enrichedPrecomp μz (F.obj X) = (m ≫ n) ≫ enrichedPostcomp (F.obj (F.obj z)) μX :=
    (P.μ.naturality_hom z X).symm
  have hn : (k ≫ δ) ▷ U ≫ (F.obj y ⟶[V] F.obj z) ◁ m ≫
      eComp V (F.obj y) (F.obj z) (F.obj X) =
      J ◁ m ≫ (k ⊗ₘ n) ≫ c₁ ≫ ε := by
    rw [comp_whiskerRight_assoc, ← whisker_exchange_assoc, whisker_middle,
      ← whiskerLeft_comp_assoc, hm, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      ← comp_postcomp]
    rw [← whisker_exchange_assoc, ← tensorHom_def_assoc]
  simp only [WeightedMonadRecoverySpec.evaluation, arityComp, extendHom, Category.assoc]
  change (α_ U J H).hom ≫ U ◁ ((β_ J H).hom ≫ (H ◁ (k ≫ δ) ≫ r)) ≫
      (β_ U _).hom ≫ (x ⟶[V] F.obj z) ◁ m ≫ eComp V x (F.obj z) (F.obj X) =
    ((β_ U J).hom ≫ J ◁ m ≫ eComp V y (F.obj z) (F.obj X)) ▷ H ≫
      (β_ _ H).hom ≫ H ◁ F.map y (F.obj X) ≫ s₂ ≫ enrichedPostcomp x μX
  calc
    _ = t ≫ H ◁ (J ◁ m ≫ (k ⊗ₘ n) ≫ c₁ ≫ ε) ≫ s := by
      rw [whiskerLeft_comp_assoc, braiding_naturality_right_assoc, reassoc_of% braid]
      simp only [comp_whiskerRight_assoc]
      rw [← whisker_exchange_assoc, ← associator_inv_naturality_middle_assoc,
        ← associator_inv_naturality_right_assoc, e_assoc, ← whiskerLeft_comp_assoc,
        ← whiskerLeft_comp_assoc]
      simp only [Category.assoc]
      rw [hn]
    _ = _ := by
      rw [braiding_naturality_left_assoc, comp_postcomp (W := x) (X := F.obj y) μX]
      dsimp only [t]
      simp only [Category.assoc, ← whiskerLeft_comp_assoc, F.map_comp]
      rw [← whiskerLeft_comp_assoc]
      simp only [Category.assoc]
      rfl

end Evaluation

section Comparison

local notation "E" => FreeTheory.theory (freeTheory ι hι P)
local notation "N" => WeightedArityNerve.nerve ι
local notation "ops" => NaturalHom.pointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)

variable {opsB : Operations V (freeTheory ι hι P).theory.Lᵒᵖᵒᵖ}
  (T : Realization (freeTheory ι hι P).theory NaturalHom.pointwiseOperations opsB
    (WeightedArityNerve.nerve ι)) (hA : ArityHypotheses Φ ι)
  (hP : WeightClassSpec.Accessible Φ P.functor)
  (hflat : ∀ X, WeightClassSpec.Flat Φ (nervePresheaf ι X))

local notation "S" => T.presheaf
local notation "d" => pointIso ι hι P T hA hP hflat

private theorem pointIso_natural (X Y : K) :
    ((N).comp V (S).monad.functor).map X Y ≫
        enrichedPostcomp ((S).monad.functor.obj ((N).obj X)) (ForgetEnrichment.homTo V ((d) Y).hom) =
      (P.functor.comp V (N)).map X Y ≫
        enrichedPrecomp (ForgetEnrichment.homTo V ((d) X).hom) ((N).obj (P.functor.obj Y)) := by
  apply NaturalHom.hom_ext
  rintro ⟨a⟩
  apply MonoidalClosed.uncurry_injective
  let f := (N).map X Y
  let m := P.functor.map X Y ≫ (N).map (P.functor.obj X) (P.functor.obj Y)
  have h₁ := component_postcomp ops (f ≫ (S).monad.functor.map ((N).obj X) ((N).obj Y)) a ((d) Y).hom
  have h₂ := component_precomp ops m a ((d) X).hom
  simp only [f, m, EnrichedFunctor.comp_map, Category.assoc] at h₁ h₂ ⊢
  refine h₁.trans ((?_ : _ = _).trans h₂.symm)
  apply summand_tensor_ext (S) ((N).obj X) a
  intro b
  have hs := monad_map_summand (S) ((N).obj X) ((N).obj Y) f a b
  simp only [f, Category.assoc] at hs
  rw [reassoc_of% hs, pointIso_summand, ← comp_whiskerRight_assoc, pointIso_summand]
  let U := ι.obj b ⟶[V] X
  let H := ι.obj a ⟶[V] P.functor.obj (ι.obj b)
  let Z := X ⟶[V] Y
  let Y₀ := P.functor.obj X
  let Y₁ := P.functor.obj Y
  have hX := nerve_map_uncurry ι X Y b
  have hP := (MonoidalClosed.uncurry_natural_left (P.functor.map X Y)
    ((N).map Y₀ Y₁ ≫ proj ((N).obj Y₀).toEnrichedFunctor ((N).obj Y₁).toEnrichedFunctor (op a))).trans
      (congrArg (fun g ↦ (ι.obj a ⟶[V] Y₀) ◁ P.functor.map X Y ≫ g) (nerve_map_uncurry ι Y₀ Y₁ a))
  calc
    _ = swap U H Z ≫ eComp V (ι.obj b) X Y ▷ H ≫ WeightedMonadRecoverySpec.evaluation ι P Y a b :=
      congrArg (fun g ↦ swap U H Z ≫ g ▷ H ≫ WeightedMonadRecoverySpec.evaluation ι P Y a b) hX
    _ = _ := (evaluation_natural ι P X Y a b).symm.trans
      (congrArg (WeightedMonadRecoverySpec.evaluation ι P X a b ▷ Z ≫ ·) hP.symm)

private theorem pointIso_unit (X : K) :
    appHom (S).monad.η ((N).obj X) ≫ ((d) X).hom =
      (N).forget.map (appHom P.η X) := by
  apply component_ext (opsA := ops)
  intro a
  rw [component_comp, T.formulas.unit, nerve_component]
  simp only [Category.assoc]
  rw [pointIso_summand]
  exact evaluation_unit ι P X a

private theorem pointIso_mul (X : K) :
    appHom (S).monad.μ ((N).obj X) ≫ ((d) X).hom =
      (S).monad.functor.forget.map ((d) X).hom ≫ ((d) (P.functor.obj X)).hom ≫
        (N).forget.map (appHom P.μ X) := by
  apply component_ext (opsA := ops)
  intro a
  simp only [component_comp]
  apply summand_ext (S) ((S).monad.functor.obj ((N).obj X)) a
  intro b
  apply summand_tensor_ext (S) ((N).obj X) b
  intro c
  rw [reassoc_of% (T.formulas.mul ((N).obj X) a b c)]
  rw [pointIso_summand, reassoc_of% (monad_component_summand (S) _ _ a b ((d) X).hom),
    ← comp_whiskerRight_assoc, pointIso_summand, pointIso_summand_assoc, nerve_component]
  change (α_ _ _ _).hom ≫ (ι.obj c ⟶[V] X) ◁ ((β_ _ _).hom ≫
        eComp V ((arity E).obj a) ((arity E).obj b) ((arity E).obj c)) ≫ _ = _
  letI := WeightedMonadToTheorySpec.labelEnrichment P ι (freeTheory ι hι P).laws
  have hc := doubleOpposite_comp (V := V) (Label.mk a) (Label.mk b) (Label.mk c)
  have hf := evaluation_mul ι P X a b c
  exact (congrArg (fun f ↦ (α_ _ _ _).hom ≫ (ι.obj c ⟶[V] X) ◁ ((β_ _ _).hom ≫ f) ≫
    WeightedMonadRecoverySpec.evaluation ι P X a c) hc).trans hf

private def comparisonIso :
    StrictNatIso ((N).comp V (S).monad.functor) (P.functor.comp V (N)) :=
  strictIsoOfComponents (F := (N).comp V (S).monad.functor) (G := P.functor.comp V (N))
    (d) (pointIso_natural ι hι P T hA hP hflat)

private def comparisonLift :
    EnrichedMonadRestrictionSpec.Lift (N) (S).monad where
  monad := P
  comparison :=
    let f := comparisonIso ι hι P T hA hP hflat
    ⟨f.inv, f.hom, f.inv_hom_id, f.hom_inv_id⟩
  unit X := by
    change (N).forget.map (appHom P.η X) ≫ ((d) X).inv = appHom (S).monad.η ((N).obj X)
    rw [← pointIso_unit ι hι P T hA hP hflat X, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  mul X := by
    change (N).forget.map (appHom P.μ X) ≫ ((d) X).inv =
      ((d) (P.functor.obj X)).inv ≫ (S).monad.functor.forget.map ((d) X).inv ≫
        appHom (S).monad.μ ((N).obj X)
    apply (Iso.cancel_iso_hom_right _ _ ((d) X)).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      pointIso_mul ι hι P T hA hP hflat X]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

open private map_injective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

private def recover (hN : EnrichedBasicsSpec.fullyFaithful (N)) :
    Recovery (N) T := by
  let L := comparisonLift ι hι P T hA hP hflat
  let idS := EnrichedMonad.idHom (S).monad
  let f := EnrichedMonadRestriction.map hN T.lift L idS
  let g := EnrichedMonadRestriction.map hN L T.lift idS
  have hf (X : K) : (N).forget.map (appHom f.toStrictNatTrans X) ≫
      appHom L.comparison.hom X = appHom T.lift.comparison.hom X := by
    have h := EnrichedMonadRestriction.map_isInduced hN T.lift L idS X
    have hi := app_id (S).monad.functor ((N).obj X)
    change _ = appHom T.lift.comparison.hom X ≫
      appHom (StrictNatTrans.id (S).monad.functor) ((N).obj X) at h
    exact h.trans ((congrArg (appHom T.lift.comparison.hom X ≫ ·) hi).trans (Category.comp_id _))
  have hg (X : K) : (N).forget.map (appHom g.toStrictNatTrans X) ≫
      appHom T.lift.comparison.hom X = appHom L.comparison.hom X := by
    have h := EnrichedMonadRestriction.map_isInduced hN L T.lift idS X
    have hi := app_id (S).monad.functor ((N).obj X)
    change _ = appHom L.comparison.hom X ≫
      appHom (StrictNatTrans.id (S).monad.functor) ((N).obj X) at h
    exact h.trans ((congrArg (appHom L.comparison.hom X ≫ ·) hi).trans (Category.comp_id _))
  refine ⟨L.comparison, L.unit, L.mul, ?_, ⟨f.toStrictNatTrans, g.toStrictNatTrans, ?_, ?_⟩,
    f, g, rfl, rfl, hf⟩
  · intro X a b
    exact heq_of_eq (pointIso_summand ι hι P T hA hP hflat X a b)
  · apply strict_ext
    intro X
    apply map_injective hN
    apply (Iso.cancel_iso_hom_right _ _ (comparisonAt T.lift.comparison X)).mp
    simp only [app_comp, app_id, Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    rw [show (comparisonAt T.lift.comparison X).hom = appHom T.lift.comparison.hom X from rfl, hg, hf]
  · apply strict_ext
    intro X
    apply map_injective hN
    apply (Iso.cancel_iso_hom_right _ _ (comparisonAt L.comparison X)).mp
    simp only [app_comp, app_id, Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    rw [show (comparisonAt L.comparison X).hom = appHom L.comparison.hom X from rfl, hf, hg]

end Comparison

section RepresentedModels

open private pure_inv from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedFreeArityAlgebras
open private isoOfComponents naturality_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private preservesLimit_of_iso from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

local notation "E" => FreeTheory.theory (freeTheory ι hι P)

/-- The Kleisli-labelled category embeds as the full enriched subcategory of free algebras. -/
private def freeLabels (opsP : AlgebraOperations P) :
    letI := opsP.enrichment
    letI := WeightedMonadToTheorySpec.labelEnrichment P ι (freeTheory ι hι P).laws
    EnrichedFunctor V (Label A) (AlgebraData P) := by
  letI := opsP.enrichment
  letI := WeightedMonadToTheorySpec.labelEnrichment P ι (freeTheory ι hι P).laws
  let e := FreeArity.inclusionWith P ι opsP
  exact
    { obj a := freeObj P (ι.obj a.arity)
      map a b := (FreeArity.homIso P ι ⟨a.arity⟩ ⟨b.arity⟩).inv
      map_id a := e.map_id ⟨a.arity⟩
      map_comp a b c := e.map_comp ⟨a.arity⟩ ⟨b.arity⟩ ⟨c.arity⟩ }

private theorem representedModels :
    RepresentedModels (freeTheory ι hι P) := by
  intro opsP
  letI := opsP.enrichment
  letI := WeightedMonadToTheorySpec.labelEnrichment P ι (freeTheory ι hι P).laws
  let F := freeLabels ι hι P opsP
  refine ⟨F, fun a ↦ rfl, fun a b ↦ by
    change IsIso (FreeArity.homIso P ι ⟨a⟩ ⟨b⟩).inv
    infer_instance, fun a b ↦ heq_of_eq (EnrichedMonad.freeHomIso_inv_π P _ _), ?_⟩
  intro X
  let M : EnrichedFunctor V (Lawvere.L E) V := nervePresheaf F X
  let G := ((E).lawvereArity).comp V M
  let J := nervePresheaf ι X.carrier
  let e (a : Aᵒᵖ) := EnrichedMonad.freeHomIso P (ι.obj a.unop) X
  have natural : StrictNaturality G J (fun a ↦ curry' (e a).hom) := (naturality_iff _).mpr (by
    rintro ⟨b⟩ ⟨a⟩
    let x := ι.obj a
    let y := ι.obj b
    let Bx := freeObj P x
    let By := freeObj P y
    let adj := EnrichedMonad.freeAdjunctionWith P opsP
    let h : (x ⟶[V] y) ⟶ (Bx ⟶[V] By) := (EnrichedMonad.freeFunctorData P opsP).map x y
    have hp : (pureMap P ι a b ≫ 𝟙 _) ≫ F.map ⟨a⟩ ⟨b⟩ = ι.map a b ≫ h := by
      rw [Category.comp_id]
      exact pure_inv P ι opsP a b
    change uncurry ((pureMap P ι a b ≫ 𝟙 _) ≫ F.map ⟨a⟩ ⟨b⟩ ≫
        curry ((β_ (By ⟶[V] X) (Bx ⟶[V] By)).hom ≫ eComp V Bx By X)) ≫ (e (op a)).hom =
      (e (op b)).hom ▷ (a ⟶[V] b) ≫
        uncurry (ι.map a b ≫ curry ((β_ (y ⟶[V] X.carrier) (x ⟶[V] y)).hom ≫
          eComp V x y X.carrier))
    rw [← Category.assoc ((pureMap P ι a b) ≫ 𝟙 _) (F.map ⟨a⟩ ⟨b⟩), hp]
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc]
    change (By ⟶[V] X) ◁ ι.map a b ≫ (By ⟶[V] X) ◁ h ≫ (β_ (By ⟶[V] X) (Bx ⟶[V] By)).hom ≫
        eComp V Bx By X ≫ (e (op a)).hom =
      (e (op b)).hom ▷ (a ⟶[V] b) ≫
        (y ⟶[V] X.carrier) ◁ ι.map a b ≫
        (β_ (y ⟶[V] X.carrier) (x ⟶[V] y)).hom ≫ eComp V x y X.carrier
    have hn := adj.naturality_left x y X
    conv_lhs => rw [← whiskerLeft_comp_assoc, braiding_naturality_right_assoc, comp_whiskerRight_assoc]
    conv_rhs =>
      rw [braiding_naturality_right_assoc, braiding_naturality_left_assoc, whisker_exchange_assoc]
    exact congrArg (fun f ↦ (β_ (By ⟶[V] X) (a ⟶[V] b)).hom ≫
      ι.map a b ▷ (By ⟶[V] X) ≫ f) hn)
  let iso : StrictNatIso G J := isoOfComponents (fun a ↦ (e a).hom) natural
    (fun a ↦ by infer_instance)
  have continuous : WeightClassSpec.Continuous Φ G := by
    intro D _ W hW H
    apply preservesLimit_of_iso (F := J) (G := G) (fun a ↦ (e a).symm)
    · have h := iso.inv.naturality
      change StrictNaturality J G (fun a ↦ curry' (inv (e a).hom)) at h
      have hinv (a : Aᵒᵖ) : inv (e a).hom = (e a).inv :=
        IsIso.inv_eq_of_hom_inv_id (e a).hom_inv_id
      simpa only [hinv, Iso.symm_hom] using h
    · exact WeightedArityNerve.nerveContinuity Φ ι hι X.carrier W hW H
  let model : Model E := ⟨StrictEnrichedFunctor.of M, continuous⟩
  refine ⟨model, HEq.rfl, iso, ?_, ?_⟩
  · intro a
    change HEq (uncurry' (curry' (e (op a)).hom)) _
    rw [MonoidalClosed.uncurry'_curry']
    have h : F.obj ⟨a⟩ = freeObj P (ι.obj a) := rfl
    change HEq (e (op a)).hom (EnrichedMonadSpec.proj (F.obj ⟨a⟩) X ≫
      eqToHom (congrArg (fun Y : AlgebraData P ↦ Y.carrier ⟶[V] X.carrier) h) ≫ _)
    simp only [eqToHom_refl, Category.id_comp]
    exact HEq.rfl
  · intro a b
    let x := ι.obj a
    let y := ι.obj b
    let Bx := freeObj P x
    let By := freeObj P y
    let f : (x ⟶[V] P.functor.obj y) ⟶ (Bx ⟶[V] By) :=
      (FreeArity.homIso P ι ⟨a⟩ ⟨b⟩).inv
    let adj := EnrichedMonad.freeAdjunctionWith P opsP
    change HEq (uncurry' (curry' (e (op b)).hom) ▷ (x ⟶[V] P.functor.obj y) ≫
      algebraAction ι P X a b)
      (uncurry (f ≫ curry ((β_ (By ⟶[V] X) (Bx ⟶[V] By)).hom ≫ eComp V Bx By X)) ≫
        uncurry' (curry' (e (op a)).hom))
    simp only [MonoidalClosed.uncurry'_curry', MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, Category.assoc]
    apply heq_of_eq
    rw [braiding_naturality_right_assoc]
    have hn := EnrichedAdjunction.inv_naturality_right adj x By X
    have h := congrArg (· ≫ (e (op a)).hom) hn
    have hcancel : (adj.homIso x X).inv ≫ (e (op a)).hom = 𝟙 _ :=
      (adj.homIso x X).inv_hom_id
    simp only [Category.assoc, hcancel, Category.comp_id] at h
    change (x ⟶[V] P.functor.obj y) ◁ EnrichedMonadSpec.proj By X ≫
      eComp V x (P.functor.obj y) X.carrier =
      f ▷ (By ⟶[V] X) ≫ eComp V Bx By X ≫ (e (op a)).hom at h
    rw [← h]
    unfold algebraAction WeightedMonadRecoverySpec.evaluation
    simp only [Category.assoc]
    rw [braiding_naturality_left_assoc, comp_postcomp]
    simp only [← whiskerLeft_comp_assoc]
    have hh : (e (op b)).hom ≫ extendHom P y X = EnrichedMonadSpec.proj By X := by
      rw [← EnrichedMonad.freeHomIso_inv_π P y X, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have eq := congrArg (fun q ↦ (β_ (By ⟶[V] X) (x ⟶[V] P.functor.obj y)).hom ≫
      (x ⟶[V] P.functor.obj y) ◁ q ≫ eComp V x (P.functor.obj y) X.carrier) hh
    rw [whiskerLeft_comp_assoc] at eq
    exact eq

end RepresentedModels

section MonadMaps

open private map_injective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

local notation "N" => WeightedArityNerve.nerve ι
local notation "ops" => NaturalHom.pointwiseOperations (V := V) (D := Aᵒᵖ) (C := V)

private theorem recover_natural
    (theoryTriangle : WeightedTheoryToMonadSpec.TheoryTriangle.{w,v,i,u})
    (hN : EnrichedBasicsSpec.fullyFaithful (N)) (hA : ArityHypotheses Φ ι)
    (hflat : ∀ X, WeightClassSpec.Flat Φ (nervePresheaf ι X))
    {P Q : MonadData V K}
    {opsP : Operations V (freeTheory ι hι P).theory.Lᵒᵖᵒᵖ}
    {opsQ : Operations V (freeTheory ι hι Q).theory.Lᵒᵖᵒᵖ}
    (T : Realization (freeTheory ι hι P).theory ops opsP N)
    (U : Realization (freeTheory ι hι Q).theory ops opsQ N)
    (hP : WeightClassSpec.Accessible Φ P.functor) (hQ : WeightClassSpec.Accessible Φ Q.functor)
    (p : HomData P Q) :
    let rP := recover ι hι P T hA hP hflat hN
    let rQ := recover ι hι Q U hA hQ hflat hN
    ∃ (t : (freeTheory ι hι P).theory ⟶ (freeTheory ι hι Q).theory)
      (h : ∀ a, (WeightedTheoryToMonadSpec.covariantTriangle t).obj
        ((arity (freeTheory ι hι P).theory).obj a) = (arity (freeTheory ι hι Q).theory).obj a)
      (q₀ : HomData T.presheaf.monad U.presheaf.monad)
      (q : HomData T.lift.monad U.lift.monad),
      (∀ a b : A, HEq (WeightedTheoryToMonadSpec.triangleHom t h a b)
        (WeightedMonadToTheorySpec.mapHom p ι a b)) ∧
      EnrichedMonadRestrictionSpec.IsInduced T.lift U.lift q₀ q ∧
      (∀ (W : Presheaf V A) (a b : A),
        T.presheaf.inclusion W a b ≫ component ops (appHom q₀.toStrictNatTrans W) a =
          W.toEnrichedFunctor.obj (op b) ◁ WeightedTheoryToMonadSpec.triangleHom t h a b ≫
            U.presheaf.inclusion W a b) ∧
      EnrichedMonadRestrictionSpec.IsInduced rP.asLift rQ.asLift q₀ p ∧
      ∀ X : K, appHom q.toStrictNatTrans X ≫ appHom rQ.hom.toStrictNatTrans X =
        appHom rP.hom.toStrictNatTrans X ≫ appHom p.toStrictNatTrans X := by
  dsimp only
  let rP := recover ι hι P T hA hP hflat hN
  let rQ := recover ι hι Q U hA hQ hflat hN
  let t : (freeTheory ι hι P).theory ⟶ (freeTheory ι hι Q).theory :=
    (WeightedMonadToTheory.functor Φ ι hι).map p
  obtain ⟨h, q₀, q, hq, _, hq₀⟩ := theoryTriangle hN T U t
  have ht (a b : A) : WeightedTheoryToMonadSpec.triangleHom t h a b =
      WeightedMonadToTheorySpec.mapHom p ι a b := by
    have hh : ∀ a, (WeightedTheoryToMonadSpec.covariantTriangle t).obj
        ((arity (freeTheory ι hι P).theory).obj a) = (arity (freeTheory ι hι Q).theory).obj a :=
      fun a ↦ rfl
    have heq : h = hh := Subsingleton.elim _ _
    subst h
    change WeightedMonadToTheorySpec.mapHom p ι a b ≫ eqToHom rfl = _
    simp
  have square (X : K) :
      appHom q₀.toStrictNatTrans ((N).obj X) ≫ appHom rQ.comparison.inv X =
      appHom rP.comparison.inv X ≫ (N).forget.map (appHom p.toStrictNatTrans X) := by
    apply component_ext (opsA := ops)
    intro a
    rw [component_comp, component_comp]
    apply summand_ext T.presheaf ((N).obj X) a
    intro b
    simp only [← Category.assoc]
    rw [hq₀, ht]
    simp only [Category.assoc]
    rw [eq_of_heq (rQ.summand X a b), reassoc_of% (eq_of_heq (rP.summand X a b)),
      nerve_component]
    exact (evaluation_map ι p X a b).symm
  have hi : EnrichedMonadRestrictionSpec.IsInduced rP.asLift rQ.asLift q₀ p := by
    intro X
    let ep := comparisonAt rP.comparison X
    let eq := comparisonAt rQ.comparison X
    change (N).forget.map (appHom p.toStrictNatTrans X) ≫ eq.hom =
      ep.hom ≫ appHom q₀.toStrictNatTrans ((N).obj X)
    apply (Iso.cancel_iso_inv_right _ _ eq).mp
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change _ = ep.hom ≫ (appHom q₀.toStrictNatTrans ((N).obj X) ≫ appHom rQ.comparison.inv X)
    rw [square X]
    exact (ep.hom_inv_id_assoc _).symm
  refine ⟨t, h, q₀, q, fun a b ↦ heq_of_eq (ht a b), hq, hq₀, hi, ?_⟩
  intro X
  apply map_injective hN
  apply (Iso.cancel_iso_hom_right _ _ (comparisonAt rQ.comparison X)).mp
  simp only [Functor.map_comp, Category.assoc]
  change (N).forget.map (appHom q.toStrictNatTrans X) ≫
      (N).forget.map (appHom rQ.hom.toStrictNatTrans X) ≫ appHom rQ.comparison.hom X =
    (N).forget.map (appHom rP.hom.toStrictNatTrans X) ≫
      (N).forget.map (appHom p.toStrictNatTrans X) ≫ appHom rQ.comparison.hom X
  rw [rQ.descends, hq, hi X, ← Category.assoc, rP.descends]

end MonadMaps

/-- Conditional recovery using the frozen theory-to-monad interfaces. -/
theorem recoverMonad_conditional.{w₁,v₁,i₁,u₁}
    (_smallTheoryModels : WeightedTheoryToMonadSpec.SmallTheoryModels.{w₁,v₁,i₁,u₁})
    (smallTheoryMonad : WeightedTheoryToMonadSpec.SmallTheoryMonad.{w₁,v₁,i₁,u₁})
    (theoryTriangle : WeightedTheoryToMonadSpec.TheoryTriangle.{w₁,v₁,i₁,u₁}) :
    RecoverMonad.{w₁,v₁,i₁,u₁} := by
  classical
  intro V _ _ _ A _ K _ Φ ι ops hls hsat hax hK hA
  cases ops_unique ops
  obtain ⟨N, hn, hff, _, _, realize⟩ :=
    smallTheoryMonad Φ ι NaturalHom.pointwiseOperations hls hsat hax hK hA
  have e : N = WeightedArityNerve.nerve ι := eq_of_heq (nerve_eq ι N hn)
  subst N
  obtain ⟨_, _, _, _, _, _, hflat⟩ :=
    WeightedArityNerve.weightedNerve Φ NaturalHom.pointwiseOperations ι hls hsat hax hK hA
  let B := freeTheory ι hA.preservesColimits
  let opsB (P : MonadData V K) : Operations V (B P).theory.Lᵒᵖᵒᵖ := NaturalHom.pointwiseOperations
  let T (P : MonadData V K) := Classical.choice (realize (B P).theory (opsB P))
  let flat (X : K) := (hflat X).1
  refine ⟨_, B, opsB, T,
    fun P hp ↦ recover ι hA.preservesColimits P (T P) hA hp flat hff, hn, hff,
    fun P _ ↦ representedModels ι hA.preservesColimits P, ?_⟩
  intro P Q hP hQ p
  exact recover_natural ι hA.preservesColimits theoryTriangle hff hA flat (T P) (T Q) hP hQ p

end TopicsUA.WeightedMonadRecovery

universe v8_closure_8b1b19dd96201528_u0 v8_closure_8b1b19dd96201528_u1 v8_closure_8b1b19dd96201528_u2 v8_closure_8b1b19dd96201528_u3
theorem _root_.«TopicsUA».«WeightedMonadRecovery».«recoverMonad» : _root_.«TopicsUA».«WeightedMonadRecoverySpec».«RecoverMonad».{v8_closure_8b1b19dd96201528_u0, v8_closure_8b1b19dd96201528_u1, v8_closure_8b1b19dd96201528_u2, v8_closure_8b1b19dd96201528_u3} :=
  @_root_.«TopicsUA».«WeightedMonadRecovery».«recoverMonad_conditional».{v8_closure_8b1b19dd96201528_u0, v8_closure_8b1b19dd96201528_u1, v8_closure_8b1b19dd96201528_u2, v8_closure_8b1b19dd96201528_u3} (@_root_.«TopicsUA».«WeightedTheoryToMonad».«smallTheoryModels».{v8_closure_8b1b19dd96201528_u0, v8_closure_8b1b19dd96201528_u1, v8_closure_8b1b19dd96201528_u2, v8_closure_8b1b19dd96201528_u3}) (@_root_.«TopicsUA».«WeightedTheoryToMonad».«smallTheoryMonad».{v8_closure_8b1b19dd96201528_u0, v8_closure_8b1b19dd96201528_u1, v8_closure_8b1b19dd96201528_u2, v8_closure_8b1b19dd96201528_u3}) (@_root_.«TopicsUA».«WeightedTheoryToMonad».«theoryTriangle».{v8_closure_8b1b19dd96201528_u0, v8_closure_8b1b19dd96201528_u1, v8_closure_8b1b19dd96201528_u2, v8_closure_8b1b19dd96201528_u3})

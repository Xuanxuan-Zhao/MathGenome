import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.SmallWeightedTheoryEquivalence
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadToTheory
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadRecovery
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedTheoryToMonad
/-! The enriched Lawvere comparison on small arities. -/

noncomputable section

namespace TopicsUA.SmallWeightedTheoryEquivalence

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped MonoidalClosed
open EnrichedTheorySpec (Lawvere Label Extension accessibleMonad triangleFunctor)
open WeightedArityNerveSpec (HasNerveAction)
open EnrichedMonadSpec (MonadData HomData AlgebraData appHom)
open EnrichedMonadRestrictionSpec (IsInduced)
open EnrichedNaturalHomSpec (Presheaf proj)
open EnrichedPresheafMonadSpec (Presentation component)
open WeightedTheoryToMonadSpec (Realization arity triangleHom
  TheoryTriangle SmallTheoryMonad SmallTheoryModels)
open SmallWeightedTheoryEquivalenceSpec (Reindexing)
open WeightClassSpec (Operations)

universe w v i u

attribute [local instance] EnrichedNaturalHomSpec.baseHasEqualizers
local notation "eP" => EnrichedPointwiseSpec.enrichment
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

section

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type i} [EnrichedCategory V A] {K : Type u} [EnrichedCategory V K]
  {Φ : WeightClassSpec.Class.{w,v,i} V} {opsA : Operations V Aᵒᵖ}

local notation "⟪" X "⟫" => ForgetEnrichment.of V X
local notation "cTri" => WeightedTheoryToMonadSpec.covariantTriangle

variable {N : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)}

open private component_id component_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

private theorem component_ext {W U : Presheaf V A} :
    letI := eP opsA
    ∀ {f g : ⟪W⟫ ⟶ ⟪U⟫}, (∀ a, component opsA f a = component opsA g a) → f = g := by
  letI := eP opsA
  intro f g h
  apply_fun ForgetEnrichment.homTo V
  swap
  · intro f g h
    simpa only [ForgetEnrichment.homOf_homTo] using congrArg (ForgetEnrichment.homOf V) h
  apply NaturalHom.hom_ext
  intro a
  have hh := congrArg MonoidalClosed.curry' (h a.unop)
  change MonoidalClosed.curry' (MonoidalClosed.uncurry'
      (ForgetEnrichment.homTo V f ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor a)) =
    MonoidalClosed.curry' (MonoidalClosed.uncurry'
      (ForgetEnrichment.homTo V g ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor a)) at hh
  change ForgetEnrichment.homTo V f ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor a =
    ForgetEnrichment.homTo V g ≫ proj W.toEnrichedFunctor U.toEnrichedFunctor a
  simpa only [MonoidalClosed.curry'_uncurry'] using hh

private theorem inclusion_ext {B : Type i} [EnrichedCategory V B] {opsB : Operations V Bᵒᵖ}
    {j : EnrichedFunctor V A B} (P : Presentation opsA opsB j)
    (W : Presheaf V A) (a : A) {Z : V} :
    letI := eP opsA
    ∀ {f g : (P.monad.functor.obj W).toEnrichedFunctor.obj (op a) ⟶ Z},
    (∀ b, P.inclusion W a b ≫ f = P.inclusion W a b ≫ g) → f = g := by
  letI := eP opsA
  intro f g h
  apply (cancel_epi (eqToHom (P.obj_eq W a).symm)).mp
  apply EnrichedTensorCoend.hom_ext
  intro b
  simpa only [Presentation.inclusion, Category.assoc] using h b

private theorem monadHom_ext {C : Type*} [EnrichedCategory V C]
    {P Q : MonadData V C} {p q : HomData P Q}
    (h : ∀ X, appHom p.toStrictNatTrans X = appHom q.toStrictNatTrans X) : p = q := by
  apply HomData.ext
  apply StrictNatTrans.ext
  funext X
  simpa only [appHom, ForgetEnrichment.homTo_homOf] using
    congrArg (ForgetEnrichment.homTo V) (h X)

private theorem map_transport {C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) {x x' y y' : C} (hx : x = x') (hy : y = y') :
    eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) hx hy) ≫ F.map x' y' =
      F.map x y ≫ eqToHom
        (congrArg₂ (fun x y : D ↦ x ⟶[V] y) (congrArg F.obj hx) (congrArg F.obj hy)) := by
  subst x'
  subst y'
  simp

private theorem triangleHom_eq {E F : Lawvere (A := A) Φ} (t : E ⟶ F)
    (h : ∀ a, (cTri t).obj ((arity E).obj a) = (arity F).obj a)
    (a b : A) :
    HEq (triangleHom t h a b)
      ((triangleFunctor t).map (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a))) :=
  comp_eqToHom_heq _ _

private theorem triangleHom_id (E : Lawvere (A := A) Φ)
    (h : ∀ a, (cTri (𝟙 E)).obj ((arity E).obj a) = (arity E).obj a)
    (a b : A) : triangleHom (𝟙 E) h a b = 𝟙 _ :=
  eq_of_heq (triangleHom_eq (𝟙 E) h a b)

private theorem triangleHom_comp {E F G : Lawvere (A := A) Φ} (f : E ⟶ F) (g : F ⟶ G)
    (hf : ∀ a, (cTri f).obj ((arity E).obj a) = (arity F).obj a)
    (hg : ∀ a, (cTri g).obj ((arity F).obj a) = (arity G).obj a)
    (hfg : ∀ a, (cTri (f ≫ g)).obj ((arity E).obj a) = (arity G).obj a)
    (a b : A) :
    triangleHom (f ≫ g) hfg a b = triangleHom f hf a b ≫ triangleHom g hg a b := by
  unfold triangleHom
  change ((cTri f).map _ _ ≫ (cTri g).map _ _) ≫ eqToHom _ =
    (_ ≫ eqToHom _) ≫ (_ ≫ eqToHom _)
  simp only [Category.assoc]
  rw [reassoc_of% (map_transport (cTri g) (hf a) (hf b))]
  rw [eqToHom_trans]

open private monadComparisonAt from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
open private appHom_id appHom_comp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad

private theorem lift_action {C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
    {N : EnrichedFunctor V C D} {S T : MonadData V D}
    (L : EnrichedMonadRestrictionSpec.Lift N S) (M : EnrichedMonadRestrictionSpec.Lift N T)
    {p : HomData S T} {q : HomData L.monad M.monad} (h : IsInduced L M p q)
    (X : AlgebraData M.monad) :
    appHom L.comparison.inv X.carrier ≫
        N.forget.map (appHom q.toStrictNatTrans X.carrier ≫ X.action) =
      appHom p.toStrictNatTrans (N.obj X.carrier) ≫ appHom M.comparison.inv X.carrier ≫
        N.forget.map X.action := by
  let l := monadComparisonAt L.comparison X.carrier
  let m := monadComparisonAt M.comparison X.carrier
  have he := h X.carrier
  change N.forget.map (appHom q.toStrictNatTrans X.carrier) ≫ m.hom =
    l.hom ≫ appHom p.toStrictNatTrans (N.obj X.carrier) at he
  have hc : N.forget.map (appHom q.toStrictNatTrans X.carrier) =
      l.hom ≫ appHom p.toStrictNatTrans (N.obj X.carrier) ≫ m.inv := by
    apply (cancel_mono m.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact he
  rw [Functor.map_comp, hc]
  change l.inv ≫ (l.hom ≫ _ ≫ m.inv) ≫ _ = _ ≫ m.inv ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

section RealizationMaps

variable {E F : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
  {opsC : Operations V F.Lᵒᵖᵒᵖ}
  (L : Realization E opsA opsB N) (M : Realization F opsA opsC N)
  (hN : letI := eP opsA; EnrichedBasicsSpec.fullyFaithful N)
  (triangles : TheoryTriangle.{w,v,i,u})

include hN triangles in
private theorem existsReindexing (t : E ⟶ F) :
    letI := eP opsA
    ∃ q : HomData L.lift.monad M.lift.monad, Reindexing L M t q := by
  letI := eP opsA
  obtain ⟨h, p, q, hq, ht, hp⟩ := triangles hN L M t
  exact ⟨q, h, p, hq, ht, hp, lift_action L.lift M.lift hq⟩

private def triangleMap (t : E ⟶ F) :
    letI := eP opsA
    HomData L.lift.monad M.lift.monad :=
  Classical.choose (existsReindexing L M hN triangles t)

private theorem triangleMap_spec (t : E ⟶ F) :
    Reindexing L M t (triangleMap L M hN triangles t) :=
  Classical.choose_spec (existsReindexing L M hN triangles t)

include hN in
private theorem induced_unique :
    letI := eP opsA
    ∀ {p : HomData L.presheaf.monad M.presheaf.monad}
      {q r : HomData L.lift.monad M.lift.monad},
      IsInduced L.lift M.lift p q → IsInduced L.lift M.lift p r → q = r := by
  letI := eP opsA
  intro p q r hq hr
  exact (EnrichedMonadRestriction.map_unique hN L.lift M.lift p hq).trans
    (EnrichedMonadRestriction.map_unique hN L.lift M.lift p hr).symm

private theorem triangleMap_id :
    letI := eP opsA
    triangleMap L L hN triangles (𝟙 E) = EnrichedMonad.idHom L.lift.monad := by
  letI := eP opsA
  obtain ⟨h, p, hpq, _, hp, _⟩ := triangleMap_spec L L hN triangles (𝟙 E)
  have pe : p = EnrichedMonad.idHom L.presheaf.monad := by
    apply monadHom_ext
    intro W
    apply component_ext
    intro a
    apply inclusion_ext L.presheaf
    intro b
    rw [hp, triangleHom_id]
    change _ = L.presheaf.inclusion W a b ≫
      component opsA (appHom (StrictNatTrans.id _) W) a
    rw [appHom_id, component_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
  subst p
  refine induced_unique L L hN hpq ?_
  intro X
  change N.forget.map (appHom (StrictNatTrans.id _) X) ≫ _ =
    _ ≫ appHom (StrictNatTrans.id _) (N.obj X)
  simp only [appHom_id, Category.comp_id]
  rw [N.forget.map_id, Category.id_comp]

private theorem triangleMap_comp {G : Lawvere (A := A) Φ}
    {opsD : Operations V G.Lᵒᵖᵒᵖ} (J : Realization G opsA opsD N)
    (f : E ⟶ F) (g : F ⟶ G) :
    letI := eP opsA
    triangleMap L J hN triangles (f ≫ g) =
      EnrichedMonad.compHom (triangleMap L M hN triangles f) (triangleMap M J hN triangles g) := by
  letI := eP opsA
  obtain ⟨hf, p, hp, _, hpf, _⟩ := triangleMap_spec L M hN triangles f
  obtain ⟨hg, q, hq, _, hqg, _⟩ := triangleMap_spec M J hN triangles g
  obtain ⟨hfg, r, hr, _, hrfg, _⟩ := triangleMap_spec L J hN triangles (f ≫ g)
  have e : r = EnrichedMonad.compHom p q := by
    apply monadHom_ext
    intro W
    apply component_ext
    intro a
    apply inclusion_ext L.presheaf
    intro b
    rw [hrfg, triangleHom_comp f g hf hg]
    change _ = L.presheaf.inclusion W a b ≫
      component opsA (appHom (StrictNatTrans.comp p.toStrictNatTrans q.toStrictNatTrans) W) a
    rw [appHom_comp, component_comp, ← Category.assoc, hpf, Category.assoc, hqg,
      whiskerLeft_comp, Category.assoc]
  subst r
  refine induced_unique L J hN hr ?_
  intro X
  change N.forget.map (appHom (StrictNatTrans.comp _ _) X) ≫ _ =
    _ ≫ appHom (StrictNatTrans.comp _ _) (N.obj X)
  simp only [appHom_comp, Functor.map_comp, Category.assoc]
  rw [hq X, ← Category.assoc, hp X, Category.assoc]

include hN triangles in
private theorem triangleMap_of_formula (t : E ⟶ F)
    (h : ∀ a, (cTri t).obj ((arity E).obj a) = (arity F).obj a) :
    letI := eP opsA
    ∀ (p : HomData L.presheaf.monad M.presheaf.monad)
      (q : HomData L.lift.monad M.lift.monad), IsInduced L.lift M.lift p q →
      (∀ W a b, L.presheaf.inclusion W a b ≫ component opsA (appHom p.toStrictNatTrans W) a =
        W.toEnrichedFunctor.obj (op b) ◁ triangleHom t h a b ≫ M.presheaf.inclusion W a b) →
      q = triangleMap L M hN triangles t := by
  letI := eP opsA
  intro p q hi hp
  obtain ⟨h', p', hi', _, hp', _⟩ := triangleMap_spec L M hN triangles t
  have ep : p = p' := by
    apply monadHom_ext
    intro W
    apply component_ext
    intro a
    apply inclusion_ext L.presheaf
    intro b
    rw [hp, hp']
  subst p'
  exact induced_unique L M hN hi hi'

/-- Two presheaf presentations of the same labelled theory give isomorphic
lifts. The isomorphism acts on coend factors by the identity triangle. -/
def realizationIso {opsC' : Operations V E.Lᵒᵖᵒᵖ} (L' : Realization E opsA opsC' N) :
    letI := eP opsA; L.lift.monad ≅ L'.lift.monad := by
  letI := eP opsA
  refine ⟨triangleMap L L' hN triangles (𝟙 E), triangleMap L' L hN triangles (𝟙 E), ?_, ?_⟩
  · change EnrichedMonad.compHom _ _ = EnrichedMonad.idHom _
    rw [← triangleMap_comp L L' hN triangles L, Category.id_comp, triangleMap_id]
  · change EnrichedMonad.compHom _ _ = EnrichedMonad.idHom _
    rw [← triangleMap_comp L' L hN triangles L', Category.id_comp, triangleMap_id]

end RealizationMaps

section Realizations

variable
  {opsB : (E : Lawvere (A := A) Φ) → Operations V E.Lᵒᵖᵒᵖ}
  (T : (E : Lawvere (A := A) Φ) → Realization E opsA (opsB E) N)
  (hN : letI := eP opsA; EnrichedBasicsSpec.fullyFaithful N)
  (triangles : TheoryTriangle.{w,v,i,u})

/-- The accessible lift is functorial, with maps induced by the coend action on
the theory hom factors. -/
def realizedMonadFunctor :
    Lawvere (A := A) Φ ⥤ ObjectProperty.FullSubcategory (accessibleMonad (K := K) Φ) := by
  letI := eP opsA
  exact {
    obj E := ⟨(T E).lift.monad, (T E).accessible⟩
    map {E F} t := ObjectProperty.homMk (triangleMap (T E) (T F) hN triangles t)
    map_id E := by
      apply ObjectProperty.hom_ext
      exact triangleMap_id (T E) hN triangles
    map_comp f g := by
      apply ObjectProperty.hom_ext
      exact triangleMap_comp (T _) (T _) hN triangles (T _) f g }

theorem realizedMonadFunctor_reindexing {E F : Lawvere (A := A) Φ} (t : E ⟶ F) :
    Reindexing (T E) (T F) t ((realizedMonadFunctor T hN triangles).map t).hom :=
  triangleMap_spec (T E) (T F) hN triangles t

end Realizations

section NerveUniqueness

variable {ι : EnrichedFunctor V A K}
  {M : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)}

private theorem nerve_unique (hn : HasNerveAction opsA ι N) (hm : HasNerveAction opsA ι M) :
    N = M := by
  letI := eP opsA
  have hobj (X : K) : N.obj X = M.obj X := (hn.1 X).trans (hm.1 X).symm
  refine EnrichedFunctor.ext V hobj (fun X Y ↦ ?_)
  apply NaturalHom.hom_ext
  intro a
  let H (P Q : Presheaf V A) := EnrichedNaturalHomSpec.homObj
    P.toEnrichedFunctor Q.toEnrichedFunctor
  let d : H (N.obj X) (N.obj Y) = H (M.obj X) (M.obj Y) := congrArg₂ H (hobj X) (hobj Y)
  let P₁ := (N.obj X).toEnrichedFunctor
  let P₂ := (N.obj Y).toEnrichedFunctor
  let Q₁ := (M.obj X).toEnrichedFunctor
  let Q₂ := (M.obj Y).toEnrichedFunctor
  change (N.map X Y ≫ eqToHom d) ≫ proj Q₁ Q₂ a = M.map X Y ≫ proj Q₁ Q₂ a
  have he (P P' Q Q' : Presheaf V A) (hp : P = P') (hq : Q = Q') :
      HEq (eqToHom (congrArg₂ H hp hq) ≫ proj P'.toEnrichedFunctor Q'.toEnrichedFunctor a)
        (proj P.toEnrichedFunctor Q.toEnrichedFunctor a) :=
    eqToHom_comp_heq _ _ |>.trans (by subst P'; subst Q'; rfl)
  rw [Category.assoc]
  apply eq_of_heq
  refine (heq_comp rfl rfl ?_ (HEq.rfl (a := N.map X Y))
    (he _ _ _ _ (hobj X) (hobj Y))).trans ?_
  · exact congrArg₂ (fun x y : V ↦ (ihom x).obj y)
      (congrArg (fun P : Presheaf V A ↦ P.toEnrichedFunctor.obj a) (hobj X).symm)
      (congrArg (fun P : Presheaf V A ↦ P.toEnrichedFunctor.obj a) (hobj Y).symm)
  · exact (hn.2 X Y a).trans (hm.2 X Y a).symm

end NerveUniqueness

section FreeTheories

open WeightedMonadRecoverySpec (FreeTheory Recovery)
open private freeLaws freeExtension_continuous from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedMonadToTheory

variable (ι : EnrichedFunctor V A K)

private def canonicalFreeTheory (hi : WeightClassSpec.Cocontinuous Φ ι) (P : MonadData V K) :
    FreeTheory Φ ι P :=
  ⟨freeLaws ι P, FreeArity.pure P ι, rfl, fun _ _ ↦ HEq.rfl,
    freeExtension_continuous Φ ι hi P⟩

private theorem freeTheory_unique {P : MonadData V K} (B C : FreeTheory Φ ι P) :
    B = C := by
  cases B with
  | mk l p ho hm hc =>
    cases C with
    | mk l' q ho' hm' hc' =>
      have e : l = l' := Subsingleton.elim _ _
      subst l'
      letI := l.enrichment P ι
      have epq : p = q := by
        refine EnrichedFunctor.ext V (fun x ↦ congrFun (ho.trans ho'.symm) x) (fun x y ↦ ?_)
        apply eq_of_heq
        exact (comp_eqToHom_heq _ _).trans ((hm x y).trans (hm' x y).symm)
      subst q
      rfl

private theorem triangle_ext_on_arities {E F : Lawvere (A := A) Φ} (s t : E ⟶ F)
    (h : ∀ a b : A,
      HEq ((triangleFunctor s).map (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a)))
        ((triangleFunctor t).map (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a)))) :
    s = t := by
  apply ObjectProperty.hom_ext
  apply Extension.Triangle.ext
  change triangleFunctor s = triangleFunctor t
  refine EnrichedFunctor.ext V (fun x ↦ (s.hom.onLabels x).trans (t.hom.onLabels x).symm) ?_
  intro x y
  obtain ⟨b, rfl⟩ := (LawvereTheory.arities_bijective E).2 x
  obtain ⟨a, rfl⟩ := (LawvereTheory.arities_bijective E).2 y
  exact eq_of_heq ((comp_eqToHom_heq _ _).trans (h a.unop b.unop))

private theorem canonical_triangle (hi : WeightClassSpec.Cocontinuous Φ ι)
    {P Q : MonadData V K} (p : HomData P Q)
    (t : (canonicalFreeTheory ι hi P).theory ⟶ (canonicalFreeTheory ι hi Q).theory)
    (h : ∀ a, (cTri t).obj ((arity (canonicalFreeTheory ι hi P).theory).obj a) =
      (arity (canonicalFreeTheory ι hi Q).theory).obj a)
    (hm : ∀ a b, HEq (triangleHom t h a b) (WeightedMonadToTheorySpec.mapHom p ι a b)) :
    t = (WeightedMonadToTheory.functor Φ ι hi).map p := by
  apply triangle_ext_on_arities
  intro a b
  have hf := WeightedMonadToTheory.functor_map_hom Φ ι hi p a b
  change HEq ((triangleFunctor t).map _ _)
    ((triangleFunctor ((WeightedMonadToTheory.functor Φ ι hi).map p)).map _ _)
  exact (triangleHom_eq t h a b).symm.trans ((hm a b).trans hf.symm)

private def recoveredMonadIso {P : MonadData V K}
    {B : FreeTheory Φ ι P} {opsB : Operations V B.theory.Lᵒᵖᵒᵖ}
    {U : Realization B.theory opsA opsB N} (r : Recovery N U) :
    letI := eP opsA; U.lift.monad ≅ P := by
  letI := eP opsA
  refine ⟨r.hom, r.inv, ?_, ?_⟩
  · apply monadHom_ext
    intro X
    change appHom (StrictNatTrans.comp _ _) X = appHom (StrictNatTrans.id _) X
    rw [r.hom_eq, r.inv_eq]
    exact congrArg (fun t ↦ appHom t X) r.iso.hom_inv_id
  · apply monadHom_ext
    intro X
    change appHom (StrictNatTrans.comp _ _) X = appHom (StrictNatTrans.id _) X
    rw [r.hom_eq, r.inv_eq]
    exact congrArg (fun t ↦ appHom t X) r.iso.inv_hom_id

private abbrev AccessibleMonads (Φ : WeightClassSpec.Class.{w,v,i} V) (K : Type u)
    [EnrichedCategory V K] := ObjectProperty.FullSubcategory (accessibleMonad (K := K) Φ)

variable (hi : WeightClassSpec.Cocontinuous Φ ι)
  {opsB : ∀ E : Lawvere (A := A) Φ, Operations V E.Lᵒᵖᵒᵖ}
  (T : ∀ E : Lawvere (A := A) Φ, Realization E opsA (opsB E) N)
  {opsU : ∀ P : MonadData V K, Operations V (canonicalFreeTheory ι hi P).theory.Lᵒᵖᵒᵖ}
  (U : ∀ P : MonadData V K, Realization (canonicalFreeTheory ι hi P).theory opsA (opsU P) N)
  (hN : letI := eP opsA; EnrichedBasicsSpec.fullyFaithful N)
  (triangles : TheoryTriangle.{w,v,i,u})
  (r : ∀ P : AccessibleMonads Φ K, Recovery N (U P.obj))

local notation "G" => WeightedMonadToTheory.accessibleFunctor Φ ι hi

private def recoveredIsoAt (P : AccessibleMonads Φ K) :
    ((realizedMonadFunctor T hN triangles).obj ((G).obj P)) ≅ P := by
  letI := eP opsA
  exact ObjectProperty.isoMk _ (realizationIso (T ((G).obj P)) hN triangles (U P.obj) ≪≫
    recoveredMonadIso ι (r P))

private def recoveredMonadNaturality
    (hr : letI := eP opsA
      ∀ (P Q : AccessibleMonads Φ K) (p : P ⟶ Q),
        ∀ X : K, appHom (triangleMap (U P.obj) (U Q.obj) hN triangles ((G).map p)).toStrictNatTrans X ≫
            appHom (r Q).hom.toStrictNatTrans X =
          appHom (r P).hom.toStrictNatTrans X ≫ appHom p.hom.toStrictNatTrans X) :
    G ⋙ realizedMonadFunctor T hN triangles ≅ 𝟭 (AccessibleMonads Φ K) := by
  letI := eP opsA
  refine NatIso.ofComponents (recoveredIsoAt ι hi T U hN triangles r) ?_
  intro P Q p
  apply ObjectProperty.hom_ext
  let t := (G).map p
  let P₀ := T ((G).obj P)
  let Q₀ := T ((G).obj Q)
  let P₁ := U P.obj
  let Q₁ := U Q.obj
  let t₀ : P₀.lift.monad ⟶ Q₀.lift.monad := triangleMap P₀ Q₀ hN triangles t
  let t₁ : P₁.lift.monad ⟶ Q₁.lift.monad := triangleMap P₁ Q₁ hN triangles t
  let iP : P₀.lift.monad ⟶ P₁.lift.monad := triangleMap P₀ P₁ hN triangles (𝟙 ((G).obj P))
  let iQ : Q₀.lift.monad ⟶ Q₁.lift.monad := triangleMap Q₀ Q₁ hN triangles (𝟙 ((G).obj Q))
  let rP : P₁.lift.monad ⟶ P.obj := (r P).hom
  let rQ : Q₁.lift.monad ⟶ Q.obj := (r Q).hom
  change t₀ ≫ (iQ ≫ rQ) = (iP ≫ rP) ≫ p.hom
  have h : t₀ ≫ iQ = iP ≫ t₁ := by
    change EnrichedMonad.compHom _ _ = EnrichedMonad.compHom _ _
    dsimp only [t₀, iQ, iP, t₁]
    rw [← triangleMap_comp P₀ Q₀ hN triangles Q₁, ← triangleMap_comp P₀ P₁ hN triangles Q₁,
      Category.id_comp, Category.comp_id]
  have hr' : t₁ ≫ rQ = rP ≫ p.hom := by
    apply monadHom_ext
    intro X
    change appHom (StrictNatTrans.comp _ _) X = appHom (StrictNatTrans.comp _ _) X
    rw [appHom_comp, appHom_comp]
    exact hr P Q p X
  rw [← Category.assoc, h, Category.assoc, hr', Category.assoc]

end FreeTheories

section Setup

open WeightedArityNerveSpec (SmallWeightedCocomplete ArityHypotheses)
open WeightedMonadRecoverySpec (RecoverMonad Recovery)
open WeightedTheoryToMonadSpec (SemanticComparison)

variable (Φ : WeightClassSpec.Class.{w,v,i} V) (ι : EnrichedFunctor V A K)
  (opsA : Operations V Aᵒᵖ) (hi : WeightClassSpec.Cocontinuous Φ ι)
  (triangles : TheoryTriangle.{w,v,i,u})

/-- The canonical functors, the model comparison, and natural recovery of the monad. -/
structure ComparisonData where
  nerve : letI := eP opsA; EnrichedFunctor V K (Presheaf V A)
  nerve_action : HasNerveAction opsA ι nerve
  fully_faithful : letI := eP opsA; EnrichedBasicsSpec.fullyFaithful nerve
  ops : ∀ E : Lawvere (A := A) Φ, Operations V E.Lᵒᵖᵒᵖ
  realization : ∀ E : Lawvere (A := A) Φ, Realization E opsA (ops E) nerve
  semantics : ∀ E, SemanticComparison (realization E)
  counit : WeightedMonadToTheory.accessibleFunctor Φ ι hi ⋙
    realizedMonadFunctor realization fully_faithful triangles ≅ 𝟭 (AccessibleMonads Φ K)

/-- Construct the monad recovery and semantic comparison from the four
independent upstream propositions in the conditional contract. -/
theorem comparisonData_exists (recover : RecoverMonad.{w,v,i,u})
    (models : SmallTheoryModels.{w,v,i,u}) (theoryMonad : SmallTheoryMonad.{w,v,i,u})
    (hsmall : WeightClassSpec.LocallySmall Φ) (hsat : WeightClassSpec.Saturated Φ)
    (hAx : WeightClassSpec.AxiomA Φ) (hc : SmallWeightedCocomplete (V := V) K)
    (ha : ArityHypotheses Φ ι) :
    Nonempty (ComparisonData Φ ι opsA ha.preservesColimits triangles) := by
  letI := eP opsA
  obtain ⟨N, B, opsU, U, rawR, hn, hff, _, rawNat⟩ := recover Φ ι opsA hsmall hsat hAx hc ha
  obtain ⟨M, hm, _, _, image, otherRealizations⟩ := theoryMonad Φ ι opsA hsmall hsat hAx hc ha
  have en : M = N := nerve_unique hm hn
  subst M
  let hi : WeightClassSpec.Cocontinuous Φ ι := ha.preservesColimits
  let canonical := canonicalFreeTheory ι hi
  have he : B = canonical := funext fun P ↦ freeTheory_unique ι (B P) (canonical P)
  subst B
  let opsB (E : Lawvere (A := A) Φ) : Operations V E.Lᵒᵖᵒᵖ :=
    NaturalHom.pointwiseOperations
  let T (E : Lawvere (A := A) Φ) := Classical.choice (otherRealizations E (opsB E))
  let r (P : AccessibleMonads Φ K) : Recovery N (U P.obj) := rawR P.obj P.property
  refine ⟨⟨N, hn, hff, opsB, T, fun E ↦ models hff image (T E), ?_⟩⟩
  apply recoveredMonadNaturality ι hi T U hff triangles r
  intro P Q p X
  obtain ⟨t, h, p₀, q, hm, hq, hp₀, _, hnat⟩ :=
    rawNat P.obj Q.obj P.property Q.property p.hom
  have ht := canonical_triangle ι hi p.hom t h hm
  have hq' := triangleMap_of_formula (U P.obj) (U Q.obj) hff triangles t h p₀ q hq hp₀
  change appHom (triangleMap (U P.obj) (U Q.obj) hff triangles
      ((WeightedMonadToTheory.functor Φ ι hi).map p.hom)).toStrictNatTrans X ≫
    appHom (r Q).hom.toStrictNatTrans X =
      appHom (r P).hom.toStrictNatTrans X ≫ appHom p.hom.toStrictNatTrans X
  rw [← ht, ← hq']
  exact hnat X

end Setup


section RepresentableWeights

open BraidedCategory
open MonoidalClosed (uncurry uncurry')
open WeightedLimitsSpec (homTo leg)
open WeightedLimits (changeWeight changeVertex)
open EnrichedTensorCoend (coend cocone ι)
open private comp_leg from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private uncurry'_id from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

/-- The co-Yoneda isomorphism in the covariant diagram variable.
Its inverse inserts the identity at the representing arity. -/
private theorem representable_insertion_isIso
    (W : EnrichedFunctor V Aᵒᵖ V) (H : EnrichedFunctor V A V)
    (b : A) (a : StrictNatIso (homTo b) W) :
    IsIso ((λ_ (H.obj b)).inv ≫
      (eId V b ≫ uncurry' (a.hom.app (op b))) ▷ H.obj b ≫ ι W H b) := by
  let c := changeWeight (cocone W H) a.hom
  let d := WeightClass.representableFamily (WeightedLimitsSpec.opposite H) (op b)
  have hc : WeightedLimitsSpec.IsColimit c :=
    WeightedLimits.isUniversal_changeWeight (cocone W H) a.toIso
      (EnrichedTensorCoend.isColimit_cocone W H)
  have hd : WeightedLimitsSpec.IsColimit d :=
    WeightClass.isUniversal_representableFamily (WeightedLimitsSpec.opposite H) (op b)
  obtain ⟨f, hf⟩ := EnrichedPointwise.universalVertexIso c hc d hd
  let g : coend W H ≅ H.obj b := (ForgetEnrichment.equivFunctor V V).mapIso f
  have he := congrArg (fun t ↦ leg t (op b)) hf
  rw [WeightedLimits.changeVertex_leg, WeightClass.representableFamily_leg] at he
  change leg c (op b) ≫ eHomWhiskerLeft V ⟪H.obj b⟫ f.hom = H.map b b at he
  have ef : (ForgetEnrichment.equivInverse V V).map g.hom = f.hom := by
    change ForgetEnrichment.homOf V (eHomEquiv V ((eHomEquiv V).symm
      (ForgetEnrichment.homTo V f.hom))) = f.hom
    rw [Equiv.apply_symm_apply, ForgetEnrichment.homOf_homTo]
  rw [← ef] at he
  have hw : eHomWhiskerLeft V ⟪H.obj b⟫ ((ForgetEnrichment.equivInverse V V).map g.hom) =
      (ihom (H.obj b)).map g.hom :=
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft V (H.obj b) g.hom
  rw [hw] at he
  have hl : leg c (op b) = uncurry' (a.hom.app (op b)) ≫
      MonoidalClosed.curry ((β_ (H.obj b) (W.obj (op b))).hom ≫ ι W H b) := by
    exact (comp_leg a.hom (cocone W H) (op b)).trans
      (congrArg (_ ≫ ·) (EnrichedTensorCoend.cocone_leg (op b)))
  rw [hl, Category.assoc, ← MonoidalClosed.curry_natural_right] at he
  have he' := congrArg uncurry (congrArg (eId V b ≫ ·) he)
  rw [← Category.assoc, H.map_id, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry] at he'
  change H.obj b ◁ (eId V b ≫ uncurry' (a.hom.app (op b))) ≫
    ((β_ (H.obj b) (W.obj (op b))).hom ≫ ι W H b) ≫ g.hom =
      uncurry (eId V (H.obj b)) at he'
  simp only [Category.assoc] at he'
  rw [braiding_naturality_right_assoc] at he'
  have hg : ((λ_ (H.obj b)).inv ≫
      (eId V b ≫ uncurry' (a.hom.app (op b))) ▷ H.obj b ≫ ι W H b) ≫ g.hom = 𝟙 _ := by
    have h := congrArg ((ρ_ (H.obj b)).inv ≫ ·) he'
    simp only [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc] at h
    change (λ_ (H.obj b)).inv ≫ (eId V b ≫ uncurry' (a.hom.app (op b))) ▷
      H.obj b ≫ ι W H b ≫ g.hom = uncurry' (eId V (H.obj b)) at h
    rw [uncurry'_id] at h
    simpa only [Category.assoc] using h
  have hi : ((λ_ (H.obj b)).inv ≫ (eId V b ≫ uncurry' (a.hom.app (op b))) ▷
      H.obj b ≫ ι W H b) = g.inv :=
    (cancel_mono g.hom).mp (hg.trans g.inv_hom_id.symm)
  rw [hi]
  infer_instance

open private mapHomFrom isoOfComponents from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

private def nerveRepresentable (ι : EnrichedFunctor V A K)
    (hi : EnrichedBasicsSpec.fullyFaithful ι) (b : A)
    {W : EnrichedFunctor V Aᵒᵖ V}
    (h : W = WeightedArityNerveSpec.nervePresheaf ι (ι.obj b)) :
    StrictNatIso (homTo b) W := by
  subst W
  exact isoOfComponents (fun a : Aᵒᵖ ↦ ι.map a.unop b)
    (mapHomFrom (WeightedLimitsSpec.opposite ι) (op b)).naturality (fun a ↦ hi a.unop b)

private theorem nerveRepresentable_component (ι : EnrichedFunctor V A K)
    (hi : EnrichedBasicsSpec.fullyFaithful ι) (a b : A)
    {W : EnrichedFunctor V Aᵒᵖ V}
    (h : W = WeightedArityNerveSpec.nervePresheaf ι (ι.obj b)) :
    uncurry' ((nerveRepresentable ι hi b h).hom.app (op a)) =
      ι.map a b ≫ eqToHom (congrArg (fun F : EnrichedFunctor V Aᵒᵖ V ↦ F.obj (op a)) h).symm := by
  subst W
  change uncurry' (MonoidalClosed.curry' (ι.map a b)) = _
  simp

variable {ι : EnrichedFunctor V A K} (hi : EnrichedBasicsSpec.fullyFaithful ι)
  (hN : HasNerveAction opsA ι N) {E : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
  (T : Realization E opsA opsB N)

include hN in
private theorem nerveValue (X : K) (a : A) :
    letI := eP opsA
    (N.obj X).toEnrichedFunctor.obj (op a) = (ι.obj a ⟶[V] X) :=
  congrArg (fun F : EnrichedFunctor V Aᵒᵖ V ↦ F.obj (op a)) (hN.1 X)

private def arityIdentity (b : A) :
    letI := eP opsA; 𝟙_ V ⟶ (N.obj (ι.obj b)).toEnrichedFunctor.obj (op b) :=
  letI := eP opsA
  eId V (ι.obj b) ≫ eqToHom (nerveValue hN (ι.obj b) b).symm

include hi in
private theorem arity_insertion_isIso (a b : A) :
    letI := eP opsA
    IsIso ((λ_ ((arity E).obj a ⟶[V] (arity E).obj b)).inv ≫
      arityIdentity hN b ▷ ((arity E).obj a ⟶[V] (arity E).obj b) ≫
      T.presheaf.inclusion (N.obj (ι.obj b)) a b) := by
  letI := eP opsA
  let W := N.obj (ι.obj b)
  let H := EnrichedChangeOfIndexSpec.kernel (arity E) ((arity E).obj a)
  let e := nerveRepresentable ι hi b (hN.1 (ι.obj b))
  have hu : eId V b ≫ uncurry' (e.hom.app (op b)) = arityIdentity hN b := by
    change eId V b ≫ uncurry' ((nerveRepresentable ι hi b _).hom.app (op b)) = _
    rw [nerveRepresentable_component, ← Category.assoc, ι.map_id]
    rfl
  have hh := representable_insertion_isIso W.toEnrichedFunctor H b e
  rw [hu] at hh
  let f := (λ_ (H.obj b)).inv ≫ arityIdentity hN b ▷ H.obj b ≫
    EnrichedTensorCoendSpec.ι W.toEnrichedFunctor H b
  haveI : IsIso f := hh
  have h : IsIso (f ≫ eqToHom (T.presheaf.obj_eq W a).symm) := inferInstance
  change IsIso ((λ_ (H.obj b)).inv ≫ arityIdentity hN b ▷ H.obj b ≫
    (EnrichedTensorCoendSpec.ι W.toEnrichedFunctor H b ≫ eqToHom (T.presheaf.obj_eq W a).symm))
  simpa only [f, Category.assoc] using h

private def componentIso {W U : Presheaf V A} :
    letI := eP opsA
    (⟪W⟫ ≅ ⟪U⟫) → ∀ a : A,
      W.toEnrichedFunctor.obj (op a) ≅ U.toEnrichedFunctor.obj (op a) := by
  letI := eP opsA
  intro e a
  refine ⟨component opsA e.hom a, component opsA e.inv a, ?_, ?_⟩
  · rw [← component_comp, e.hom_inv_id, component_id]
  · rw [← component_comp, e.inv_hom_id, component_id]

private def arityInsertion (a b : A) :
    letI := eP opsA
    ((arity E).obj a ⟶[V] (arity E).obj b) ⟶
      (T.presheaf.monad.functor.obj (N.obj (ι.obj b))).toEnrichedFunctor.obj (op a) :=
  letI := eP opsA
  let H := (arity E).obj a ⟶[V] (arity E).obj b
  (λ_ H).inv ≫ arityIdentity hN b ▷ H ≫ T.presheaf.inclusion (N.obj (ι.obj b)) a b

/-- The canonical map from the theory hom to the free algebra hom. -/
def recoveryHom (a b : A) :
    letI := eP opsA
    ((arity E).obj a ⟶[V] (arity E).obj b) ⟶
      (ι.obj a ⟶[V] T.lift.monad.functor.obj (ι.obj b)) :=
  letI := eP opsA
  arityInsertion hN T a b ≫ component opsA (appHom T.lift.comparison.inv (ι.obj b)) a ≫
    eqToHom (nerveValue hN (T.lift.monad.functor.obj (ι.obj b)) a)

include hi in
theorem recoveryHom_isIso (a b : A) :
    letI := eP opsA
    IsIso (recoveryHom hN T a b) := by
  letI := eP opsA
  let e := (monadComparisonAt T.lift.comparison (ι.obj b)).symm
  change IsIso (arityInsertion hN T a b ≫ (componentIso (opsA := opsA) e a).hom ≫
    eqToHom (nerveValue hN (T.lift.monad.functor.obj (ι.obj b)) a))
  letI : IsIso (arityInsertion hN T a b) := arity_insertion_isIso hi hN T a b
  infer_instance

open private uncurry'_transport from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

private theorem nerve_component {X Y : K} (f : ⟪X⟫ ⟶ ⟪Y⟫) (a : A) :
    letI := eP opsA
    component opsA (N.forget.map f) a ≫ eqToHom (nerveValue hN Y a) =
      eqToHom (nerveValue hN X a) ≫ enrichedPostcomp (ι.obj a) (ForgetEnrichment.homTo V f) := by
  letI := eP opsA
  let g := ForgetEnrichment.homTo V f
  let k := (WeightedLimitsSpec.homFrom (V := V) (ι.obj a)).map X Y
  have hg : uncurry' (g ≫ k) =
      enrichedPostcomp (ι.obj a) (ForgetEnrichment.homTo V f) := by
    change (ρ_ _).inv ≫ uncurry (g ≫ MonoidalClosed.curry (eComp V (ι.obj a) X Y)) = _
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rfl
  rw [← hg]
  have hc : component opsA (N.forget.map f) a =
      uncurry' ((g ≫ N.map X Y) ≫
        proj (N.obj X).toEnrichedFunctor (N.obj Y).toEnrichedFunctor (op a)) := by
    unfold component
    simp only [EnrichedFunctor.forget_map, ForgetEnrichment.homTo_homOf]
    rfl
  rw [hc]
  apply uncurry'_transport
  rw [Category.assoc]
  have hp := hN.2 X Y (op a)
  refine heq_comp rfl rfl ?_ (HEq.rfl (a := ForgetEnrichment.homTo V f)) hp
  exact congrArg₂ (fun x y : V ↦ (ihom x).obj y) (nerveValue hN X a) (nerveValue hN Y a)


private theorem induced_inv {F : Lawvere (A := A) Φ} {opsC : Operations V F.Lᵒᵖᵒᵖ}
    (U : Realization F opsA opsC N) :
    letI := eP opsA
    ∀ {p : HomData T.presheaf.monad U.presheaf.monad}
      {q : HomData T.lift.monad U.lift.monad}, IsInduced T.lift U.lift p q →
      ∀ X : K,
        appHom T.lift.comparison.inv X ≫ N.forget.map (appHom q.toStrictNatTrans X) =
          appHom p.toStrictNatTrans (N.obj X) ≫ appHom U.lift.comparison.inv X := by
  letI := eP opsA
  intro p q h X
  let t := monadComparisonAt T.lift.comparison X
  let u := monadComparisonAt U.lift.comparison X
  change t.inv ≫ N.forget.map (appHom q.toStrictNatTrans X) =
    appHom p.toStrictNatTrans (N.obj X) ≫ u.inv
  let f := N.forget.map (appHom q.toStrictNatTrans X)
  let g := appHom p.toStrictNatTrans (N.obj X)
  have he : f ≫ u.hom = t.hom ≫ g := h X
  change t.inv ≫ f = g ≫ u.inv
  calc
    _ = t.inv ≫ (f ≫ u.hom) ≫ u.inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [he]; simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The canonical recovery maps are natural for theories and their induced
monad maps, as equations on the full enriched hom-objects. -/
theorem recoveryHom_naturality {F : Lawvere (A := A) Φ} {opsC : Operations V F.Lᵒᵖᵒᵖ}
    (U : Realization F opsA opsC N) (t : E ⟶ F)
    (q : letI := eP opsA; HomData T.lift.monad U.lift.monad)
    (hq : Reindexing T U t q) (a b : A) :
    letI := eP opsA
    ∃ h : ∀ a, (cTri t).obj ((arity E).obj a) = (arity F).obj a,
      recoveryHom hN T a b ≫ WeightedMonadToTheorySpec.mapHom q ι a b =
        triangleHom t h a b ≫ recoveryHom hN U a b := by
  letI := eP opsA
  obtain ⟨h, p, hp, _, hs, _⟩ := hq
  refine ⟨h, ?_⟩
  let X := ι.obj b
  let qX := appHom q.toStrictNatTrans X
  let pNX := appHom p.toStrictNatTrans (N.obj X)
  let tInv := appHom T.lift.comparison.inv X
  let uInv := appHom U.lift.comparison.inv X
  let zT := nerveValue hN (T.lift.monad.functor.obj X) a
  let zU := nerveValue hN (U.lift.monad.functor.obj X) a
  let k := triangleHom t h a b
  change (arityInsertion hN T a b ≫ component opsA tInv a ≫ eqToHom zT) ≫
      enrichedPostcomp (ι.obj a) (ForgetEnrichment.homTo V qX) =
    k ≫ arityInsertion hN U a b ≫ component opsA uInv a ≫ eqToHom zU
  simp only [Category.assoc]
  have hInv : tInv ≫ N.forget.map qX = pNX ≫ uInv := induced_inv T U hp X
  rw [← nerve_component hN qX a, ← reassoc_of% (component_comp opsA a tInv (N.forget.map qX)),
    hInv, reassoc_of% (component_comp opsA a pNX uInv)]
  have hh : arityInsertion hN T a b ≫ component opsA pNX a =
      k ≫ arityInsertion hN U a b := by
    dsimp only [arityInsertion]
    simp only [Category.assoc]
    rw [hs, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simpa only [Category.assoc] using
    congrArg (· ≫ component opsA uInv a ≫ eqToHom zU) hh

private theorem unit_inv (X : K) :
    letI := eP opsA
    appHom T.presheaf.monad.η (N.obj X) ≫ appHom T.lift.comparison.inv X =
      N.forget.map (appHom T.lift.monad.η X) := by
  letI := eP opsA
  let e := monadComparisonAt T.lift.comparison X
  change appHom T.presheaf.monad.η (N.obj X) ≫ e.inv = _
  rw [← T.lift.unit X, Category.assoc]
  change N.forget.map (appHom T.lift.monad.η X) ≫ e.hom ≫ e.inv = _
  rw [e.hom_inv_id]
  exact Category.comp_id _

private theorem representable_action_on_identity (W : EnrichedFunctor V Aᵒᵖ V) (a b : A)
    (h : W = WeightedArityNerveSpec.nervePresheaf ι (ι.obj b)) :
    let d (c : A) := congrArg (fun F : EnrichedFunctor V Aᵒᵖ V ↦ F.obj (op c)) h
    (λ_ (a ⟶[V] b)).inv ≫ (eId V (ι.obj b) ≫ eqToHom (d b).symm) ▷ (a ⟶[V] b) ≫
        uncurry (W.map (op b) (op a)) =
      ι.map a b ≫ eqToHom (d a).symm := by
  subst W
  simp only [eqToHom_refl, Category.comp_id]
  change (λ_ (a ⟶[V] b)).inv ≫ eId V (ι.obj b) ▷ (a ⟶[V] b) ≫
    uncurry (ι.map a b ≫ MonoidalClosed.curry (eComp V (op (ι.obj b)) (op (ι.obj b)) (op (ι.obj a)))) =
      ι.map a b
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  change ι.map a b ≫ (λ_ (ι.obj a ⟶[V] ι.obj b)).inv ≫ eId V (op (ι.obj b)) ▷ _ ≫
    eComp V (op (ι.obj b)) (op (ι.obj b)) (op (ι.obj a)) = _
  exact (congrArg (ι.map a b ≫ ·) (e_id_comp V (op (ι.obj b)) (op (ι.obj a)))).trans
    (Category.comp_id _)

open private balance_unit from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

/-- Inserting an arity map into the recovery sends it to the pure arrow. -/
theorem recoveryHom_pure (a b : A) :
    letI := eP opsA
    (arity E).map a b ≫ recoveryHom hN T a b =
      EnrichedFreeArityAlgebrasSpec.pureMap T.lift.monad ι a b := by
  letI := eP opsA
  let W := N.obj (ι.obj b)
  let H := (arity E).obj a ⟶[V] (arity E).obj b
  let F := W.toEnrichedFunctor
  let d := nerveValue hN (ι.obj b) a
  have h : (arity E).map a b ≫ arityInsertion hN T a b =
      ι.map a b ≫ eqToHom d.symm ≫ component opsA (appHom T.presheaf.monad.η W) a := by
    dsimp only [arityInsertion]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, balance_unit T.presheaf W a b]
    rw [← T.formulas.unit W a]
    have hk : (λ_ (a ⟶[V] b)).inv ≫ arityIdentity hN b ▷ (a ⟶[V] b) ≫
        uncurry (W.toEnrichedFunctor.map (op b) (op a)) = ι.map a b ≫ eqToHom d.symm :=
      representable_action_on_identity W.toEnrichedFunctor a b (hN.1 (ι.obj b))
    simpa only [Category.assoc] using
      congrArg (· ≫ component opsA (appHom T.presheaf.monad.η W) a) hk
  unfold recoveryHom
  rw [← Category.assoc, h]
  simp only [Category.assoc]
  rw [← reassoc_of% (component_comp opsA a (appHom T.presheaf.monad.η W)
      (appHom T.lift.comparison.inv (ι.obj b))), unit_inv T, nerve_component hN]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end RepresentableWeights

section KleisliComparison

open MonoidalClosed (uncurry)
open private pre post map_post from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction

variable {C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]
  {F : EnrichedFunctor V C D} {S : MonadData V D}
  (L : EnrichedMonadRestrictionSpec.Lift F S)

local notation "P" => L.monad
local notation "κ" => monadComparisonAt L.comparison

private theorem multiplication_transport (z : C) :
    S.functor.forget.map (κ z).hom ≫ appHom S.μ (F.obj z) ≫ (κ z).inv =
      (κ ((P).functor.obj z)).inv ≫ F.forget.map (appHom (P).μ z) := by
  let k := κ z
  let l := κ ((P).functor.obj z)
  let f := F.forget.map (appHom (P).μ z)
  let g := S.functor.forget.map k.hom ≫ appHom S.μ (F.obj z)
  have h : f ≫ k.hom = l.hom ≫ g := L.mul z
  rw [← Category.assoc]
  change g ≫ k.inv = l.inv ≫ f
  calc
    _ = l.inv ≫ (l.hom ≫ g) ≫ k.inv := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [← h]; simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The nerve comparison transports parameterized Kleisli extension. -/
private theorem extend_transport (y z : C) :
    F.map y ((P).functor.obj z) ≫ post (F.obj y) (κ z).hom ≫
      S.functor.map (F.obj y) (S.functor.obj (F.obj z)) ≫
      post (S.functor.obj (F.obj y)) (appHom S.μ (F.obj z)) ≫
      post (S.functor.obj (F.obj y)) (κ z).inv =
    (P).functor.map y ((P).functor.obj z) ≫
      post ((P).functor.obj y) (appHom (P).μ z) ≫
      F.map ((P).functor.obj y) ((P).functor.obj z) ≫
      pre (κ y).inv (F.obj ((P).functor.obj z)) := by
  let Y := F.obj y
  let SZ := S.functor.obj (F.obj z)
  let FY := F.obj ((P).functor.obj y)
  let SY := S.functor.obj (F.obj y)
  let FPZ := F.obj ((P).functor.obj z)
  let f := (κ z).hom
  let g := (κ z).inv
  let μ := appHom S.μ (F.obj z)
  let μP := appHom (P).μ z
  let k := (κ ((P).functor.obj z)).inv
  have hn : F.map y ((P).functor.obj z) ≫ S.functor.map Y FPZ ≫ post SY k =
      (P).functor.map y ((P).functor.obj z) ≫
        F.map ((P).functor.obj y) ((P).functor.obj ((P).functor.obj z)) ≫
        pre (κ y).inv (F.obj ((P).functor.obj ((P).functor.obj z))) := by
    have he := L.comparison.inv.naturality_hom y ((P).functor.obj z)
    change (F.map y ((P).functor.obj z) ≫ S.functor.map Y FPZ) ≫ post SY k =
      ((P).functor.map y ((P).functor.obj z) ≫
        F.map ((P).functor.obj y) ((P).functor.obj ((P).functor.obj z))) ≫
        pre (κ y).inv (F.obj ((P).functor.obj ((P).functor.obj z))) at he
    simpa only [Category.assoc] using he
  change F.map y ((P).functor.obj z) ≫ post Y f ≫ S.functor.map Y SZ ≫
    post SY μ ≫ post SY g = _
  rw [reassoc_of% (map_post S.functor Y f)]
  change _ ≫ _ ≫ eHomWhiskerLeft V ⟪SY⟫ (S.functor.forget.map f) ≫
      eHomWhiskerLeft V ⟪SY⟫ μ ≫ eHomWhiskerLeft V ⟪SY⟫ g = _
  have hμ : S.functor.forget.map f ≫ μ ≫ g = k ≫ F.forget.map μP :=
    multiplication_transport L z
  rw [← eHomWhiskerLeft_comp, ← eHomWhiskerLeft_comp, hμ, eHomWhiskerLeft_comp]
  have hpost : post ((P).functor.obj y) μP ≫ F.map ((P).functor.obj y) ((P).functor.obj z) =
      F.map ((P).functor.obj y) ((P).functor.obj ((P).functor.obj z)) ≫ post FY (F.forget.map μP) :=
    map_post F ((P).functor.obj y) μP
  rw [reassoc_of% hn, ← eHom_whisker_exchange, ← reassoc_of% hpost]

end KleisliComparison

section CompositionOfRecovery

open BraidedCategory
open MonoidalClosed (uncurry)
open private pre post from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonadRestriction
open private uncurry_transport component_precomp component_postcomp
  monad_map_summand swap from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPresheafMonad

variable {ι : EnrichedFunctor V A K} (hN : HasNerveAction opsA ι N)
  {E : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ} (T : Realization E opsA opsB N)

private theorem projected_nerve {X Y : K} {Z : V} (g : Z ⟶ (X ⟶[V] Y)) (a : A) :
    letI := eP opsA
    uncurry ((g ≫ N.map X Y) ≫ proj (N.obj X).toEnrichedFunctor (N.obj Y).toEnrichedFunctor (op a)) ≫
      eqToHom (nerveValue hN Y a) =
    eqToHom (nerveValue hN X a) ▷ Z ≫ (ι.obj a ⟶[V] X) ◁ g ≫ eComp V (ι.obj a) X Y := by
  letI := eP opsA
  have he : (ι.obj a ⟶[V] X) ◁ g ≫ eComp V (ι.obj a) X Y =
      uncurry (g ≫ (WeightedLimitsSpec.homFrom (V := V) (ι.obj a)).map X Y) := by
    change _ = uncurry (g ≫ MonoidalClosed.curry (eComp V (ι.obj a) X Y))
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rw [he, Category.assoc]
  apply uncurry_transport
  refine heq_comp rfl rfl ?_ (HEq.rfl (a := g)) (hN.2 X Y (op a))
  exact congrArg₂ (fun x y : V ↦ (ihom x).obj y) (nerveValue hN X a) (nerveValue hN Y a)

local notation "P" => T.lift.monad
local notation "S" => T.presheaf.monad
local notation "κ" => monadComparisonAt T.lift.comparison
local notation "Nᵢ" b => N.obj (ι.obj b)

private theorem recoverHom_component (a b : A) :
    letI := eP opsA
    recoveryHom hN T a b ≫ eqToHom (nerveValue hN ((P).functor.obj (ι.obj b)) a).symm =
      arityInsertion hN T a b ≫ component opsA (κ (ι.obj b)).inv a := by
  letI := eP opsA
  unfold recoveryHom
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

private theorem evaluate_at_identity (a b : A) :
    letI := eP opsA
    let J := (arity E).obj a ⟶[V] (arity E).obj b
    let f := recoveryHom hN T a b ≫ N.map (ι.obj a) ((P).functor.obj (ι.obj b)) ≫
      post (Nᵢ a) (κ (ι.obj b)).hom
    (λ_ J).inv ≫ arityIdentity hN a ▷ J ≫
      uncurry (f ≫ proj (Nᵢ a).toEnrichedFunctor ((S).functor.obj (Nᵢ b)).toEnrichedFunctor (op a)) =
        arityInsertion hN T a b := by
  letI := eP opsA
  dsimp only
  let J := (arity E).obj a ⟶[V] (arity E).obj b
  let g := recoveryHom hN T a b
  let μ := N.map (ι.obj a) ((P).functor.obj (ι.obj b))
  let τ := proj (Nᵢ a).toEnrichedFunctor (N.obj ((P).functor.obj (ι.obj b))).toEnrichedFunctor (op a)
  let k := (κ (ι.obj b))
  change (λ_ J).inv ≫ arityIdentity hN a ▷ J ≫
    uncurry ((g ≫ μ ≫ post (Nᵢ a) k.hom) ≫ _) = _
  rw [← Category.assoc g μ, Category.assoc (g ≫ μ)]
  have hp : uncurry ((g ≫ μ) ≫ post (Nᵢ a) k.hom ≫
        proj (Nᵢ a).toEnrichedFunctor ((S).functor.obj (Nᵢ b)).toEnrichedFunctor (op a)) =
      uncurry ((g ≫ μ) ≫ τ) ≫ component opsA k.hom a := by
    simpa only [enrichedPostcomp, ForgetEnrichment.homOf_homTo] using
      component_postcomp opsA (g ≫ μ) a k.hom
  rw [hp]
  have h := projected_nerve hN g a
  change uncurry ((g ≫ μ) ≫ τ) ≫ eqToHom (nerveValue hN _ a) =
    eqToHom (nerveValue hN (ι.obj a) a) ▷ J ≫ (ι.obj a ⟶[V] ι.obj a) ◁ g ≫
    eComp V (ι.obj a) (ι.obj a) ((P).functor.obj (ι.obj b)) at h
  have h' : (λ_ J).inv ≫ arityIdentity hN a ▷ J ≫ uncurry ((g ≫ μ) ≫ τ) =
      g ≫ eqToHom (nerveValue hN ((P).functor.obj (ι.obj b)) a).symm := by
    apply (cancel_mono (eqToHom (nerveValue hN ((P).functor.obj (ι.obj b)) a))).mp
    simp only [Category.assoc] at h ⊢
    rw [h, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hu : arityIdentity hN a ≫ eqToHom (nerveValue hN (ι.obj a) a) = eId V (ι.obj a) := by
      simp only [arityIdentity, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← comp_whiskerRight_assoc, hu, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  have h'' := congrArg (· ≫ component opsA k.hom a) h'
  have hcast := congrArg (· ≫ component opsA k.hom a) (recoverHom_component hN T a b)
  have hκ : component opsA k.inv a ≫ component opsA k.hom a = 𝟙 _ := by
    rw [← component_comp, k.inv_hom_id, component_id]
  have he := h''.trans hcast
  simp only [k, Category.assoc] at he hκ ⊢
  exact he.trans (by rw [hκ, Category.comp_id])

private theorem swap_insertion {Q H Z R : V} (t : 𝟙_ V ⟶ Q) (f : Q ⊗ Z ⟶ R) :
    ((λ_ H).inv ≫ t ▷ H) ▷ Z ≫ swap Q H Z ≫ f ▷ H =
      (β_ H Z).hom ≫ ((λ_ Z).inv ≫ t ▷ Z ≫ f) ▷ H := by
  have left (X Y : V) : (λ_ X).inv ▷ Y ≫ (α_ (𝟙_ V) X Y).hom = (λ_ (X ⊗ Y)).inv := by
    monoidal
  have right (X Y : V) : (λ_ (X ⊗ Y)).inv ≫ (α_ (𝟙_ V) X Y).inv = (λ_ X).inv ▷ Y := by
    monoidal
  simp only [swap, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, reassoc_of% (left H Z), ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left_assoc, reassoc_of% (right Z H)]

private theorem insertion_multiplication (a b c : A) :
    letI := eP opsA
    let H := (arity E).obj a ⟶[V] (arity E).obj b
    let J := (arity E).obj b ⟶[V] (arity E).obj c
    (β_ H J).hom ≫ arityInsertion hN T b c ▷ H ≫
      T.presheaf.inclusion ((S).functor.obj (Nᵢ c)) a b ≫ component opsA (appHom (S).μ (Nᵢ c)) a =
      eComp V ((arity E).obj a) ((arity E).obj b) ((arity E).obj c) ≫ arityInsertion hN T a c := by
  letI := eP opsA
  dsimp only
  unfold arityInsertion
  simp only [comp_whiskerRight, Category.assoc]
  rw [T.formulas.mul]
  let H := (arity E).obj a ⟶[V] (arity E).obj b
  let J := (arity E).obj b ⟶[V] (arity E).obj c
  let C := (arity E).obj a ⟶[V] (arity E).obj c
  let f : H ⊗ J ⟶ C := eComp V _ _ _
  let t := arityIdentity hN c
  let m := T.presheaf.inclusion (Nᵢ c) a c
  change (β_ H J).hom ≫ (λ_ J).inv ▷ H ≫ (t ▷ J) ▷ H ≫
    (α_ _ _ _).hom ≫ _ ◁ ((β_ J H).hom ≫ f) ≫ m =
      f ≫ (λ_ C).inv ≫ t ▷ C ≫ m
  have h : (λ_ J).inv ▷ H ≫ (α_ (𝟙_ V) J H).hom = (λ_ (J ⊗ H)).inv := by monoidal
  rw [associator_naturality_left_assoc, reassoc_of% h, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc, Category.assoc, SymmetricCategory.symmetry_assoc]

private theorem presheaf_composition (a b c : A) :
    letI := eP opsA
    let J := (arity E).obj b ⟶[V] (arity E).obj c
    let f := recoveryHom hN T b c ≫ N.map (ι.obj b) ((P).functor.obj (ι.obj c)) ≫
      post (Nᵢ b) (κ (ι.obj c)).hom
    arityInsertion hN T a b ▷ J ≫
      uncurry ((f ≫ (S).functor.map (Nᵢ b) ((S).functor.obj (Nᵢ c))) ≫
        proj ((S).functor.obj (Nᵢ b)).toEnrichedFunctor
          ((S).functor.obj ((S).functor.obj (Nᵢ c))).toEnrichedFunctor (op a)) ≫
      component opsA (appHom (S).μ (Nᵢ c)) a =
    eComp V ((arity E).obj a) ((arity E).obj b) ((arity E).obj c) ≫ arityInsertion hN T a c := by
  letI := eP opsA
  dsimp only
  let J := (arity E).obj b ⟶[V] (arity E).obj c
  let H := (arity E).obj a ⟶[V] (arity E).obj b
  let f := recoveryHom hN T b c ≫ N.map (ι.obj b) ((P).functor.obj (ι.obj c)) ≫
    post (Nᵢ b) (κ (ι.obj c)).hom
  let u := arityIdentity hN b
  let Q := (Nᵢ b).toEnrichedFunctor.obj (op b)
  let h := uncurry (f ≫ proj (Nᵢ b).toEnrichedFunctor ((S).functor.obj (Nᵢ c)).toEnrichedFunctor (op b))
  let v := T.presheaf.inclusion ((S).functor.obj (Nᵢ c)) a b
  let μ := component opsA (appHom (S).μ (Nᵢ c)) a
  unfold arityInsertion at ⊢
  rw [← Category.assoc (λ_ H).inv, comp_whiskerRight_assoc]
  change ((λ_ H).inv ≫ u ▷ H) ▷ J ≫ T.presheaf.inclusion (Nᵢ b) a b ▷ J ≫
    uncurry ((f ≫ (S).functor.map (Nᵢ b) ((S).functor.obj (Nᵢ c))) ≫ _) ≫ μ = _
  calc
    _ = ((λ_ H).inv ≫ u ▷ H) ▷ J ≫ swap Q H J ≫ h ▷ H ≫ v ≫ μ := by
      simpa only [Category.assoc] using!
        congrArg (fun m ↦ ((λ_ H).inv ≫ u ▷ H) ▷ J ≫ m ≫ μ)
          (monad_map_summand T.presheaf (Nᵢ b) ((S).functor.obj (Nᵢ c)) f a b)
    _ = _ := by
      rw [reassoc_of% (swap_insertion u h)]
      have ht : (λ_ J).inv ≫ u ▷ J ≫ h = arityInsertion hN T b c :=
        evaluate_at_identity hN T b c
      rw [ht]
      exact insertion_multiplication hN T a b c

private theorem recovery_extension_at (a b c : A) :
    letI := eP opsA
    let J := (arity E).obj b ⟶[V] (arity E).obj c
    let X := ι.obj a
    let Y := ι.obj b
    let Z := ι.obj c
    let g := recoveryHom hN T b c
    let f := g ≫ N.map Y ((P).functor.obj Z) ≫ post (Nᵢ b) (κ Z).hom
    let l := g ≫ EnrichedFreeArityAlgebrasSpec.extendHom (P) Y
      (EnrichedFreeArityAlgebrasSpec.freeObj (P) Z)
    uncurry ((f ≫ (S).functor.map (Nᵢ b) ((S).functor.obj (Nᵢ c))) ≫
        proj ((S).functor.obj (Nᵢ b)).toEnrichedFunctor
          ((S).functor.obj ((S).functor.obj (Nᵢ c))).toEnrichedFunctor (op a)) ≫
      component opsA (appHom (S).μ (Nᵢ c)) a ≫ component opsA (κ Z).inv a ≫
      eqToHom (nerveValue hN ((P).functor.obj Z) a) =
    component opsA (κ Y).inv a ▷ J ≫
      eqToHom (nerveValue hN ((P).functor.obj Y) a) ▷ J ≫
      (X ⟶[V] (P).functor.obj Y) ◁ l ≫ eComp V X ((P).functor.obj Y) ((P).functor.obj Z) := by
  letI := eP opsA
  dsimp only
  let J := (arity E).obj b ⟶[V] (arity E).obj c
  let X := ι.obj a
  let Y := ι.obj b
  let Z := ι.obj c
  let g := recoveryHom hN T b c
  let f := g ≫ N.map Y ((P).functor.obj Z) ≫ post (Nᵢ b) (κ Z).hom
  let l := g ≫ EnrichedFreeArityAlgebrasSpec.extendHom (P) Y
    (EnrichedFreeArityAlgebrasSpec.freeObj (P) Z)
  let C := (S).functor.obj (Nᵢ b)
  let D := (S).functor.obj (Nᵢ c)
  let D' := N.obj ((P).functor.obj Z)
  let h := f ≫ (S).functor.map (Nᵢ b) D
  let k : ⟪(S).functor.obj D⟫ ⟶ ⟪D⟫ := appHom (S).μ (Nᵢ c)
  let d := nerveValue hN ((P).functor.obj Z) a
  change uncurry (h ≫ proj C.toEnrichedFunctor ((S).functor.obj D).toEnrichedFunctor (op a)) ≫
      component opsA k a ≫ component opsA (κ Z).inv a ≫ eqToHom d = _
  have hp₁ := component_postcomp opsA (W := C) (U := (S).functor.obj D) (T := D) h a k
  have hp₂ := component_postcomp opsA (W := C) (U := D) (T := D') (h ≫ post C k) a (κ Z).inv
  simp only [enrichedPostcomp, ForgetEnrichment.homOf_homTo, Category.assoc] at hp₁ hp₂
  have hstep :
      uncurry (h ≫ proj C.toEnrichedFunctor ((S).functor.obj D).toEnrichedFunctor (op a)) ≫
        component opsA k a ≫ component opsA (κ Z).inv a =
      uncurry ((h ≫ post C k) ≫ post C (κ Z).inv ≫
        proj C.toEnrichedFunctor D'.toEnrichedFunctor (op a)) := by
    calc
      _ = uncurry ((h ≫ post C k) ≫ proj C.toEnrichedFunctor D.toEnrichedFunctor (op a)) ≫
          component opsA (κ Z).inv a := by
        simpa only [Category.assoc, post] using
          congrArg (· ≫ component opsA (κ Z).inv a) hp₁.symm
      _ = _ := by simpa only [Category.assoc, post] using hp₂.symm
  rw [reassoc_of% hstep]
  have ht : (h ≫ post C k) ≫ post C (κ Z).inv =
      (l ≫ N.map ((P).functor.obj Y) ((P).functor.obj Z)) ≫ pre (κ Y).inv D' := by
    simpa only [h, f, l, EnrichedFreeArityAlgebrasSpec.extendHom,
      EnrichedFreeArityAlgebrasSpec.freeObj, enrichedPostcomp, ForgetEnrichment.homOf_homTo,
      post, Category.assoc] using! congrArg (g ≫ ·) (extend_transport T.lift Y Z)
  have hpre := component_precomp opsA
    (l ≫ N.map ((P).functor.obj Y) ((P).functor.obj Z)) a (κ Y).inv
  simp only [enrichedPrecomp, ForgetEnrichment.homOf_homTo] at hpre
  have hw : uncurry ((h ≫ post C k) ≫ post C (κ Z).inv ≫
        proj C.toEnrichedFunctor D'.toEnrichedFunctor (op a)) =
      component opsA (κ Y).inv a ▷ J ≫
        uncurry ((l ≫ N.map ((P).functor.obj Y) ((P).functor.obj Z)) ≫
          proj (N.obj ((P).functor.obj Y)).toEnrichedFunctor D'.toEnrichedFunctor (op a)) := by
    rw [← Category.assoc, ht]
    simpa only [Category.assoc, pre] using hpre
  have hv := projected_nerve hN (X := (P).functor.obj Y) (Y := (P).functor.obj Z) l a
  have he := congrArg (· ≫ eqToHom d) hw
  calc
    _ = _ := by simpa only [Category.assoc] using he
    _ = _ := by
      simpa only [Category.assoc] using! congrArg (component opsA (κ Y).inv a ▷ J ≫ ·) hv

/-- The theory hom comparison preserves composition as a map on the tensor
of the two enriched hom-objects. -/
theorem recoveryHom_comp (a b c : A) :
    letI := eP opsA
    eComp V ((arity E).obj a) ((arity E).obj b) ((arity E).obj c) ≫ recoveryHom hN T a c =
      (recoveryHom hN T a b ⊗ₘ recoveryHom hN T b c) ≫
        EnrichedFreeArityAlgebrasSpec.arityComp (P) ι ⟨a⟩ ⟨b⟩ ⟨c⟩ := by
  letI := eP opsA
  let Z := ι.obj c
  let Y := ι.obj b
  let X := ι.obj a
  let J := (arity E).obj b ⟶[V] (arity E).obj c
  let z := eqToHom (nerveValue hN ((P).functor.obj Z) a)
  let d := eqToHom (nerveValue hN ((P).functor.obj Y) a)
  let r := recoveryHom hN T a b
  let s := recoveryHom hN T b c
  let k := arityInsertion hN T a b
  let g := EnrichedFreeArityAlgebrasSpec.extendHom (P) Y
    (EnrichedFreeArityAlgebrasSpec.freeObj (P) Z)
  have h := congrArg (· ≫ component opsA (κ Z).inv a ≫ z) (presheaf_composition hN T a b c)
  have hd := recovery_extension_at hN T a b c
  dsimp only at h hd
  simp only [Category.assoc] at h
  have hf : eComp V ((arity E).obj a) ((arity E).obj b) ((arity E).obj c) ≫ recoveryHom hN T a c =
      k ▷ J ≫ component opsA (κ Y).inv a ▷ J ≫ d ▷ J ≫
        (X ⟶[V] (P).functor.obj Y) ◁ (s ≫ g) ≫ eComp V X ((P).functor.obj Y) ((P).functor.obj Z) := by
    have he := congrArg (k ▷ J ≫ ·) hd
    simp only [Category.assoc] at he
    -- The coend formula and the transported extension have the same left side.
    exact (show _ = _ from h.symm).trans he
  rw [hf]
  change _ = (r ⊗ₘ s) ≫ (X ⟶[V] (P).functor.obj Y) ◁ g ≫ eComp V X _ _
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc k]
  change r ▷ J ≫ (X ⟶[V] (P).functor.obj Y) ◁ (s ≫ g) ≫ _ = _
  rw [whiskerLeft_comp, Category.assoc, tensorHom_def_assoc]
  rfl

end CompositionOfRecovery

section LabelledIsomorphism

variable {I C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D]

/-- Isomorphisms on hom-objects, with identity and composition on a common
set of labels. -/
private structure LabelledComparison (source : I ≃ C) (target : I ≃ D) where
  homIso (a b : I) : (source a ⟶[V] source b) ≅ (target a ⟶[V] target b)
  map_id (a : I) : eId V (source a) ≫ (homIso a a).hom = eId V (target a)
  map_comp (a b c : I) : eComp V (source a) (source b) (source c) ≫ (homIso a c).hom =
    ((homIso a b).hom ⊗ₘ (homIso b c).hom) ≫ eComp V (target a) (target b) (target c)

namespace LabelledComparison

variable {source : I ≃ C} {target : I ≃ D} (r : LabelledComparison (V := V) source target)

private def map (x y : C) :
    (x ⟶[V] y) ⟶ (target (source.symm x) ⟶[V] target (source.symm y)) :=
  eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y)
    (source.apply_symm_apply x).symm (source.apply_symm_apply y).symm) ≫
      (r.homIso (source.symm x) (source.symm y)).hom

private theorem map_at (a b : I) :
    HEq (r.map (source a) (source b)) (r.homIso a b).hom := by
  have hfun {a a' b b' : I} (ha : a = a') (hb : b = b') :
      HEq (r.homIso a b).hom (r.homIso a' b').hom := by
    subst a' b'
    rfl
  exact (eqToHom_comp_heq _ _).trans
    (hfun (source.symm_apply_apply a) (source.symm_apply_apply b))

private theorem map_id_at (a : I) {x : C} (e : x = source a) :
    eId V x ≫
      (eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) e e) ≫ (r.homIso a a).hom) =
        eId V (target a) := by
  subst x
  simpa only [eqToHom_refl, Category.id_comp] using r.map_id a

private theorem map_comp_at (a b c : I) {x y z : C}
    (ex : x = source a) (ey : y = source b) (ez : z = source c) :
    eComp V x y z ≫ (eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ex ez) ≫ (r.homIso a c).hom) =
      ((eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ex ey) ≫ (r.homIso a b).hom) ⊗ₘ
        (eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ey ez) ≫ (r.homIso b c).hom)) ≫
          eComp V (target a) (target b) (target c) := by
  subst x y z
  simpa only [eqToHom_refl, Category.id_comp] using r.map_comp a b c

private def functor : EnrichedFunctor V C D where
  obj x := target (source.symm x)
  map := r.map
  map_id x := r.map_id_at (source.symm x) (source.apply_symm_apply x).symm
  map_comp x y z := r.map_comp_at (source.symm x) (source.symm y) (source.symm z)
    (source.apply_symm_apply x).symm (source.apply_symm_apply y).symm (source.apply_symm_apply z).symm

private theorem functor_obj_at (a : I) : r.functor.obj (source a) = target a :=
  congrArg target (source.symm_apply_apply a)

private def symm : LabelledComparison (V := V) target source where
  homIso a b := (r.homIso a b).symm
  map_id a := by
    rw [Iso.symm_hom, ← r.map_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  map_comp a b c := by
    apply (cancel_mono (r.homIso a c).hom).mp
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, r.map_comp,
      tensorHom_comp_tensorHom_assoc, tensorHom_id, id_whiskerRight, Category.id_comp]

private theorem comp_inverse : r.functor.comp V r.symm.functor = EnrichedFunctor.id V C := by
  refine EnrichedFunctor.ext V (fun x ↦ ?_) (fun x y ↦ ?_)
  · change source (target.symm (target (source.symm x))) = x
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · obtain ⟨a, rfl⟩ := source.surjective x
    obtain ⟨b, rfl⟩ := source.surjective y
    let x := source a
    let y := source b
    let u := target a
    let v := target b
    let f := r.functor
    let g := r.symm.functor
    have ha : f.obj x = u := r.functor_obj_at a
    have hb : f.obj y = v := r.functor_obj_at b
    have h1 : HEq (f.map x y) (r.homIso a b).hom := r.map_at a b
    have hm {u u' v v' : D} (eu : u = u') (ev : v = v') :
        HEq (g.map u v) (g.map u' v') := by
      subst u' v'
      rfl
    have h2 : HEq (g.map (f.obj x) (f.obj y)) (r.homIso a b).inv :=
      (hm ha hb).trans (r.symm.map_at a b)
    have hobj (a : I) : g.obj (f.obj (source a)) = source a :=
      (congrArg g.obj (r.functor_obj_at a)).trans (r.symm.functor_obj_at a)
    have hhom := heq_comp rfl (congrArg₂ (fun x y : D ↦ x ⟶[V] y) ha hb)
      (congrArg₂ (fun x y : C ↦ x ⟶[V] y) (hobj a) (hobj b)) h1 h2
    apply eq_of_heq
    exact (comp_eqToHom_heq _ _).trans (hhom.trans (heq_of_eq (r.homIso a b).hom_inv_id))

end LabelledComparison
end LabelledIsomorphism

section RecoveringTheTheory

open WeightedMonadRecoverySpec (FreeTheory)
open SmallWeightedTheoryEquivalenceSpec (RecoveryOnHoms)
open BraidedCategory

variable {ι : EnrichedFunctor V A K}
  (hi : WeightClassSpec.Cocontinuous Φ ι) (hf : EnrichedBasicsSpec.fullyFaithful ι)
  (hN : HasNerveAction opsA ι N)
  {E : Lawvere (A := A) Φ} {opsB : Operations V E.Lᵒᵖᵒᵖ}
  (T : Realization E opsA opsB N)

private def theoryLabels (E : Lawvere (A := A) Φ) : A ≃ E.L :=
  Equiv.ofBijective (fun a ↦ E.lawvereArity.obj (op a))
    ((LawvereTheory.arities_bijective E).comp
      (⟨op, unop, fun _ ↦ rfl, fun _ ↦ rfl⟩ : A ≃ Aᵒᵖ).bijective)

private def freeLabels (P : MonadData V K) :
    A ≃ (canonicalFreeTheory ι hi P).theory.L :=
  ⟨fun a ↦ op ⟨a⟩, fun a ↦ a.unop.arity, fun _ ↦ rfl, fun _ ↦ rfl⟩

private abbrev recoveredTheory : Lawvere (A := A) Φ :=
  letI := eP opsA
  (canonicalFreeTheory ι hi T.lift.monad).theory

local notation "F" => recoveredTheory hi T

private def theoryHomComparison :
    letI := eP opsA
    LabelledComparison (V := V) (theoryLabels E) (freeLabels hi T.lift.monad) := by
  letI := eP opsA
  let isos (a b : A) : (theoryLabels E a ⟶[V] theoryLabels E b) ≅
      (freeLabels hi T.lift.monad a ⟶[V] freeLabels hi T.lift.monad b) :=
    letI := recoveryHom_isIso hf hN T b a
    asIso (recoveryHom hN T b a)
  refine ⟨isos, ?_, ?_⟩
  · intro a
    change eId V ((arity E).obj a) ≫ recoveryHom hN T a a =
      EnrichedFreeArityAlgebrasSpec.arityId T.lift.monad ι ⟨a⟩
    rw [← (arity E).map_id a, Category.assoc, recoveryHom_pure hN T]
    exact (FreeArity.pure T.lift.monad ι).map_id a
  · intro a b c
    let x := theoryLabels E a
    let y := theoryLabels E b
    let z := theoryLabels E c
    let H := x ⟶[V] y
    let J := y ⟶[V] z
    let r := recoveryHom hN T b a
    let s := recoveryHom hN T c b
    have h := recoveryHom_comp hN T c b a
    change eComp V (op z) (op y) (op x) ≫ recoveryHom hN T c a =
      (s ⊗ₘ r) ≫ EnrichedFreeArityAlgebrasSpec.arityComp T.lift.monad ι ⟨c⟩ ⟨b⟩ ⟨a⟩ at h
    rw [eComp_op_eq] at h
    have he := congrArg ((β_ H J).hom ≫ ·) h
    simp only [H, J, Category.assoc, SymmetricCategory.symmetry_assoc,
      ← braiding_naturality_assoc] at he
    exact he

private theorem theoryHomComparison_commutes :
    letI := eP opsA
    E.lawvereArity.comp V (theoryHomComparison hi hf hN T).functor = (F).lawvereArity := by
  letI := eP opsA
  let r := theoryHomComparison hi hf hN T
  let f := r.functor
  refine EnrichedFunctor.ext V (fun x ↦ r.functor_obj_at x.unop) ?_
  intro x y
  apply eq_of_heq
  refine (comp_eqToHom_heq _ _).trans ?_
  have hr : HEq (f.map (E.lawvereArity.obj x) (E.lawvereArity.obj y))
      (recoveryHom hN T y.unop x.unop) := r.map_at x.unop y.unop
  have he : (f.obj (E.lawvereArity.obj x) ⟶[V] f.obj (E.lawvereArity.obj y)) =
      (ι.obj y.unop ⟶[V] T.lift.monad.functor.obj (ι.obj x.unop)) :=
    congrArg₂ (fun x y : (F).L ↦ x ⟶[V] y)
      (r.functor_obj_at x.unop) (r.functor_obj_at y.unop)
  have hp := heq_comp rfl rfl he (HEq.rfl (a := E.lawvereArity.map x y)) hr
  have hu := recoveryHom_pure hN T y.unop x.unop
  have hv := WeightedMonadToTheory.theory_arities_map Φ ι hi T.lift.monad y.unop x.unop
  exact hp.trans ((heq_of_eq hu).trans hv.symm)

/-- Recover the original theory on its fixed labels. -/
private def theoryRecoveryIso :
    letI := eP opsA
    E ≅ (F) := by
  letI := eP opsA
  let r := theoryHomComparison hi hf hN T
  let p := theoryHomComparison_commutes hi hf hN T
  let q : (F).lawvereArity.comp V r.symm.functor = E.lawvereArity := by
    rw [← p, Extension.enriched_assoc, r.comp_inverse, Extension.enriched_comp_id]
  refine ⟨⟨⟨r.functor, p⟩⟩, ⟨⟨r.symm.functor, q⟩⟩, ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    apply Extension.Triangle.ext
    exact r.comp_inverse
  · apply ObjectProperty.hom_ext
    apply Extension.Triangle.ext
    exact r.symm.comp_inverse

private theorem theoryRecoveryIso_map (a b : A) :
    letI := eP opsA
    HEq ((triangleFunctor (theoryRecoveryIso hi hf hN T).hom).map
      (E.lawvereArity.obj (op b)) (E.lawvereArity.obj (op a))) (recoveryHom hN T a b) := by
  letI := eP opsA
  exact (theoryHomComparison hi hf hN T).map_at b a

private theorem theoryRecoveryIso_onHoms :
    letI := eP opsA
    RecoveryOnHoms T hN (canonicalFreeTheory ι hi T.lift.monad) (theoryRecoveryIso hi hf hN T).hom := by
  letI := eP opsA
  intro a b
  simpa only [recoveryHom, arityInsertion, arityIdentity, Category.assoc] using!
    theoryRecoveryIso_map hi hf hN T a b

end RecoveringTheTheory

section FinalComparison

open WeightedArityNerveSpec (ArityHypotheses)
open WeightedMonadRecoverySpec (RecoverMonad)
open SmallWeightedTheoryEquivalenceSpec (RecoveryOnHoms SmallComparison)

private theorem triangle_arity_labels {E F : Lawvere (A := A) Φ} (t : E ⟶ F) (a : A) :
    (cTri t).obj ((arity E).obj a) = (arity F).obj a := by
  have ho : (triangleFunctor t).obj (E.lawvereArity.obj (op a)) = E.lawvereArity.obj (op a) :=
    t.hom.onLabels _
  have he : E.lawvereArity.obj (op a) = F.lawvereArity.obj (op a) :=
    (E.obj.onLabels (op a)).trans (F.obj.onLabels (op a)).symm
  exact congrArg op (ho.trans he)

variable (ι : EnrichedFunctor V A K) (hι : ArityHypotheses Φ ι)
  (triangles : TheoryTriangle.{w,v,i,u})
  (d : ComparisonData Φ ι opsA hι.preservesColimits triangles)

local notation "L" => realizedMonadFunctor d.realization d.fully_faithful triangles
local notation "G" => WeightedMonadToTheory.accessibleFunctor Φ ι hι.preservesColimits

private def unitIsoAt (E : Lawvere (A := A) Φ) :
    E ≅ (G).obj ((L).obj E) :=
  theoryRecoveryIso hι.preservesColimits hι.fullyFaithful d.nerve_action (d.realization E)

private theorem unitIsoAt_map (E : Lawvere (A := A) Φ) (a b : A) :
    letI := eP opsA
    triangleHom (unitIsoAt ι hι triangles d E).hom
        (triangle_arity_labels (unitIsoAt ι hι triangles d E).hom) a b =
      recoveryHom d.nerve_action (d.realization E) a b := by
  letI := eP opsA
  let t := (unitIsoAt ι hι triangles d E).hom
  apply eq_of_heq
  exact (triangleHom_eq t (triangle_arity_labels t) a b).trans
    (theoryRecoveryIso_map hι.preservesColimits hι.fullyFaithful d.nerve_action
      (d.realization E) a b)

private def theoryUnit : 𝟭 (Lawvere (A := A) Φ) ≅ (L) ⋙ (G) := by
  letI := eP opsA
  refine NatIso.ofComponents (unitIsoAt ι hι triangles d) ?_
  intro E F t
  let tE := (unitIsoAt ι hι triangles d E).hom
  let tF := (unitIsoAt ι hι triangles d F).hom
  let q := (L).map t
  let g := (G).map q
  change t ≫ tF = tE ≫ g
  apply triangle_ext_on_arities
  intro a b
  have htf := triangleHom_comp t tF (triangle_arity_labels t) (triangle_arity_labels tF)
    (triangle_arity_labels (t ≫ tF)) a b
  have heg := triangleHom_comp tE g (triangle_arity_labels tE) (triangle_arity_labels g)
    (triangle_arity_labels (tE ≫ g)) a b
  have huE := unitIsoAt_map ι hι triangles d E a b
  have huF := unitIsoAt_map ι hι triangles d F a b
  change triangleHom tE _ a b = _ at huE
  change triangleHom tF _ a b = _ at huF
  have hm : triangleHom g (triangle_arity_labels g) a b =
      WeightedMonadToTheorySpec.mapHom q.hom ι a b := by
    apply eq_of_heq
    exact (triangleHom_eq g (triangle_arity_labels g) a b).trans
      (WeightedMonadToTheory.functor_map_hom Φ ι hι.preservesColimits q.hom a b)
  obtain ⟨ha, he⟩ := recoveryHom_naturality d.nerve_action (d.realization E) (d.realization F) t
    q.hom (realizedMonadFunctor_reindexing d.realization d.fully_faithful triangles t) a b
  have heq : triangleHom (t ≫ tF) (triangle_arity_labels (t ≫ tF)) a b =
      triangleHom (tE ≫ g) (triangle_arity_labels (tE ≫ g)) a b := by
    rw [htf, heg, huE, huF, hm]
    exact he.symm
  exact (triangleHom_eq (t ≫ tF) _ a b).symm.trans
    ((heq_of_eq heq).trans (triangleHom_eq (tE ≫ g) _ a b))

/-- Use the two natural isomorphisms with the canonical theory recovery as
the unit of the resulting equivalence. -/
private def comparisonEquivalence :
    Lawvere (A := A) Φ ≌ AccessibleMonads Φ K :=
  ((CategoryTheory.Equivalence.mk (G) (L) d.counit.symm
    (theoryUnit ι hι triangles d).symm).symm)

end FinalComparison

end

open WeightedMonadRecoverySpec (RecoverMonad)
open SmallWeightedTheoryEquivalenceSpec (SmallComparison)

/-- The conditional small-arity Lawvere comparison, using the independent
upstream formulations in their prescribed order. -/
theorem smallComparison_conditional.{w₀,v₀,i₀,u₀}
    (recover : RecoverMonad.{w₀,v₀,i₀,u₀})
    (models : SmallTheoryModels.{w₀,v₀,i₀,u₀})
    (theoryMonad : SmallTheoryMonad.{w₀,v₀,i₀,u₀})
    (triangles : TheoryTriangle.{w₀,v₀,i₀,u₀}) :
    SmallComparison.{w₀,v₀,i₀,u₀} := by
  intro V _ _ _ A _ K _ Φ ι opsA hsmall hsat hAx hc hι
  letI := eP opsA
  obtain ⟨d⟩ := comparisonData_exists Φ ι opsA triangles recover models theoryMonad hsmall hsat hAx hc hι
  let B := canonicalFreeTheory ι hι.preservesColimits
  let e := comparisonEquivalence ι hι triangles d
  refine ⟨inferInstance, fun _ _ ↦ Equiv.refl _, d.nerve, d.nerve_action, d.ops, d.realization, B, e,
    fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, d.semantics⟩
  · intro E F t
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact realizedMonadFunctor_reindexing d.realization d.fully_faithful triangles t
  · intro P Q p a b
    simp only [eqToHom_refl]
    let F := WeightedMonadToTheory.functor Φ ι hι.preservesColimits
    change HEq ((triangleFunctor (𝟙 (F.obj P.obj) ≫ F.map p.hom ≫ 𝟙 (F.obj Q.obj))).map
      (op (Label.mk b)) (op (Label.mk a))) (WeightedMonadToTheorySpec.mapHom p.hom ι a b)
    rw [Category.id_comp, Category.comp_id]
    exact WeightedMonadToTheory.functor_map_hom Φ ι hι.preservesColimits p.hom a b
  · intro E
    simp only [eqToHom_refl, Category.comp_id]
    exact theoryRecoveryIso_onHoms hι.preservesColimits hι.fullyFaithful d.nerve_action (d.realization E)

end TopicsUA.SmallWeightedTheoryEquivalence

universe v8_closure_d8ac02a0f6fe9678_u0 v8_closure_d8ac02a0f6fe9678_u1 v8_closure_d8ac02a0f6fe9678_u2 v8_closure_d8ac02a0f6fe9678_u3
theorem _root_.«TopicsUA».«SmallWeightedTheoryEquivalence».«smallComparison» : _root_.«TopicsUA».«SmallWeightedTheoryEquivalenceSpec».«SmallComparison».{v8_closure_d8ac02a0f6fe9678_u0, v8_closure_d8ac02a0f6fe9678_u1, v8_closure_d8ac02a0f6fe9678_u2, v8_closure_d8ac02a0f6fe9678_u3} :=
  @_root_.«TopicsUA».«SmallWeightedTheoryEquivalence».«smallComparison_conditional».{v8_closure_d8ac02a0f6fe9678_u0, v8_closure_d8ac02a0f6fe9678_u1, v8_closure_d8ac02a0f6fe9678_u2, v8_closure_d8ac02a0f6fe9678_u3} (@_root_.«TopicsUA».«WeightedMonadRecovery».«recoverMonad».{v8_closure_d8ac02a0f6fe9678_u0, v8_closure_d8ac02a0f6fe9678_u1, v8_closure_d8ac02a0f6fe9678_u2, v8_closure_d8ac02a0f6fe9678_u3}) (@_root_.«TopicsUA».«WeightedTheoryToMonad».«smallTheoryModels».{v8_closure_d8ac02a0f6fe9678_u0, v8_closure_d8ac02a0f6fe9678_u1, v8_closure_d8ac02a0f6fe9678_u2, v8_closure_d8ac02a0f6fe9678_u3}) (@_root_.«TopicsUA».«WeightedTheoryToMonad».«smallTheoryMonad».{v8_closure_d8ac02a0f6fe9678_u0, v8_closure_d8ac02a0f6fe9678_u1, v8_closure_d8ac02a0f6fe9678_u2, v8_closure_d8ac02a0f6fe9678_u3}) (@_root_.«TopicsUA».«WeightedTheoryToMonad».«theoryTriangle».{v8_closure_d8ac02a0f6fe9678_u0, v8_closure_d8ac02a0f6fe9678_u1, v8_closure_d8ac02a0f6fe9678_u2, v8_closure_d8ac02a0f6fe9678_u3})

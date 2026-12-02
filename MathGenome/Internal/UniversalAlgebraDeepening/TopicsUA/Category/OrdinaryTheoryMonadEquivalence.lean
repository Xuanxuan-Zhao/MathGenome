import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryTheoryMonadEquivalence
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryTheoryToMonad
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.FinitaryPowerPresentation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LawvereTheoryMonadCorrespondence
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits Opposite

namespace TopicsUA.OrdinaryTheoryMonadEquivalence

open AritySkeleton OrdinaryMonadTheory OrdinaryTheoryToMonad OrdinaryPresheaf
open Specs.TopicsUA.OrdinaryTheoryToMonad (Theory S triangleMap)

universe w v u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable E κ]

local notation "A" => AritySkeleton E κ
local notation "I" => inclusion E κ
local notation "N" => nerve E κ
local notation "F" => theoryToMonad E κ
local notation "G" => theoryFunctor E κ

section MonadRecovery

variable (T : AccessibleMonads E κ)

local instance : T.obj.toFunctor.IsCardinalAccessible κ := T.property
local notation "P" => T.obj
local notation "B" => OrdinaryMonadTheory.theory E κ P
local notation "Q" => theoryMonad B
local notation "α" => nerveComparison B
local notation "β" => comparisonIso E κ P

/-- The nerve of the reconstructed monad maps to the nerve of the original monad. -/
def monadNerveIso : (Q).toFunctor ⋙ N ≅ (P).toFunctor ⋙ N := α ≪≫ β

def recoveredEndofunctorIso : (Q).toFunctor ≅ (P).toFunctor :=
  NatIso.ofComponents
    (fun X => (N).preimageIso ((monadNerveIso E κ T).app X))
    (fun f => (N).map_injective (by
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact (monadNerveIso E κ T).hom.naturality f))

@[reassoc]
theorem recoveredEndofunctorIso_map (X : E) :
    (N).map ((recoveredEndofunctorIso E κ T).hom.app X) = (α).hom.app X ≫ (β).hom.app X :=
  (N).map_preimage _

/-- Recovery on monads respects the unit and multiplication. -/
def recoverMonad : Q ≅ P := by
  refine MonadIso.mk (recoveredEndofunctorIso E κ T) ?_ ?_
  · intro X
    apply (N).map_injective
    simp only [Functor.map_comp, recoveredEndofunctorIso_map, ← Category.assoc]
    erw [(nerveComparison_compatible B).unit X]
    exact (comparisonHom_laws E κ P X).1
  · intro X
    let z := (recoveredEndofunctorIso E κ T).hom.app X
    apply (N).map_injective
    simp only [Functor.map_comp, recoveredEndofunctorIso_map]
    simp only [Category.assoc]
    erw [reassoc_of% ((nerveComparison_compatible B).mul X)]
    change (α).hom.app ((Q).obj X) ≫
        (S B).map ((α).hom.app X) ≫ (S B).μ.app ((N).obj X) ≫ (β).hom.app X =
      (N).map ((Q).map z) ≫ (α).hom.app ((P).obj X) ≫ (β).hom.app ((P).obj X) ≫ (N).map ((P).μ.app X)
    erw [(comparisonHom_laws E κ P X).2]
    have h := (α).hom.naturality z
    change (N).map ((Q).map z) ≫ (α).hom.app ((P).obj X) =
      (α).hom.app ((Q).obj X) ≫ (S B).map ((N).map z) at h
    erw [reassoc_of% h, show (N).map z = (α).hom.app X ≫ (β).hom.app X from
      recoveredEndofunctorIso_map E κ T X, Functor.map_comp, Category.assoc]
    rfl

@[reassoc]
theorem recoverMonad_map (X : E) :
    (N).map ((recoverMonad E κ T).hom.app X) = (α).hom.app X ≫ (β).hom.app X :=
  recoveredEndofunctorIso_map E κ T X

end MonadRecovery

private def accessibleIso {T U : AccessibleMonads E κ} (e : T.obj ≅ U.obj) : T ≅ U where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := InducedCategory.hom_ext e.hom_inv_id
  inv_hom_id := InducedCategory.hom_ext e.inv_hom_id

/-- The recovery of a monad is natural in its monad morphisms. -/
def monadRecovery : G ⋙ F ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun T => accessibleIso E κ (recoverMonad E κ T)) (by
    intro T U p
    apply InducedCategory.hom_ext
    apply MonadHom.ext
    funext X
    apply (N).map_injective
    change (N).map ((theoryMonadMap ((G).obj T) ((G).map p)).app X ≫
      (recoverMonad E κ U).hom.app X) =
      (N).map ((recoverMonad E κ T).hom.app X ≫ p.hom.app X)
    simp only [Functor.map_comp, recoverMonad_map, Category.assoc]
    erw [theoryMonadMap_comparison_assoc]
    congr 1
    have h := (changeFreeArity_compatibility E κ p.hom).2
      (comparisonHom E κ T.obj) (comparisonHom E κ U.obj)
      (comparisonHom_formula E κ T.obj) (comparisonHom_formula E κ U.obj) X
    change (triangleMap ((G).obj T) ((G).map p)).app ((N).obj X) ≫
      (comparisonHom E κ U.obj).app X =
      (comparisonHom E κ T.obj).app X ≫ (N).map (p.hom.app X)
    rw [triangleMap, NatTrans.comp_app, eqToHom_app, Category.assoc]
    exact h)

section TheoryRecovery

variable {E κ} (T : Theory E κ)

local notation "P" => theoryMonad T
local notation "α" => nerveComparison T
local notation "J" => T.j

private def identityElement (b : A) : ((N).obj ((I).obj b)).obj (op b) :=
  (nerveHomEquiv E κ ((I).obj b) (op b)).symm (𝟙 _)

private def entry (a : A) {X : E} (f : (I).obj a ⟶ X) : ((N).obj X).obj (op a) :=
  (nerveHomEquiv E κ X (op a)).symm f

private theorem entry_map (a : A) {X Y : E} (f : (I).obj a ⟶ X) (g : X ⟶ Y) :
    ((N).map g).app (op a) (entry a f) = entry a (f ≫ g) := by
  apply (nerveHomEquiv E κ Y (op a)).injective
  rw [nerveHomEquiv_map_app]
  simp [entry]

private theorem identityElement_map {a b : A} (f : a ⟶ b) :
    ((N).obj ((I).obj b)).map f.op (identityElement b) = entry a ((I).map f) := by
  apply (nerveHomEquiv E κ ((I).obj b) (op a)).injective
  rw [nerveHomEquiv_obj_map]
  simp [entry, identityElement]

private def unpack (a b : A) :
    Value J ((N).obj ((I).obj b)) ((J).obj a) → ((J).obj a ⟶ (J).obj b) :=
  desc J (fun c z h => h ≫ (J).map ((I).preimage (nerveHomEquiv E κ ((I).obj b) (op c) z)))
    (by
      intro c d f z h
      rw [nerveHomEquiv_obj_map E κ _ f.op z]
      have he : (I).preimage ((I).map f ≫ nerveHomEquiv E κ ((I).obj b) (op d) z) =
          f ≫ (I).preimage (nerveHomEquiv E κ ((I).obj b) (op d) z) := by
        apply (I).map_injective
        simp
      erw [he, Functor.map_comp, Category.assoc])

private theorem unpack_pair (a b c : A) (z : ((N).obj ((I).obj b)).obj (op c))
    (h : (J).obj a ⟶ (J).obj c) :
    unpack T a b (ofPair J z h) =
      h ≫ (J).map ((I).preimage (nerveHomEquiv E κ ((I).obj b) (op c) z)) := rfl

private theorem unpack_identity (a b : A) (h : (J).obj a ⟶ (J).obj b) :
    unpack T a b (ofPair J (identityElement b) h) = h := by
  rw [unpack_pair]
  rw [identityElement, Equiv.apply_symm_apply, Functor.preimage_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

private def representableEquiv (a b : A) :
    Value J ((N).obj ((I).obj b)) ((J).obj a) ≃ ((J).obj a ⟶ (J).obj b) where
  toFun := unpack T a b
  invFun h := ofPair J (identityElement b) h
  right_inv := unpack_identity T a b
  left_inv q := by
    induction q using value_induction with
    | h c z h =>
      change ofPair J (identityElement b) (unpack T a b (ofPair J z h)) = _
      rw [unpack_pair, ← ofPair_balance]
      have e : ((N).obj ((I).obj b)).map
          ((I).preimage (nerveHomEquiv E κ ((I).obj b) (op c) z)).op (identityElement b) = z := by
        rw [identityElement_map, (I).map_preimage]
        exact Equiv.symm_apply_apply _ _
      rw [e]

private def coord (a : A) {X : E} (f : (I).obj a ⟶ (P).obj X) :
    Value J ((N).obj X) ((J).obj a) :=
  ((α).hom.app X).app (op a) (entry a f)

private def coordEquiv (a : A) (X : E) :
    ((I).obj a ⟶ (P).obj X) ≃ Value J ((N).obj X) ((J).obj a) :=
  (nerveHomEquiv E κ ((P).obj X) (op a)).symm.trans
    (CategoryTheory.Iso.toEquiv (((α).app X).app (op a)))

private theorem coord_unit {a : A} {X : E} (f : (I).obj a ⟶ X) :
    coord T a (f ≫ (P).η.app X) = ofPair J (entry a f) (𝟙 ((J).obj a)) := by
  rw [coord, ← entry_map]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((nerveComparison_compatible T).unit X) (op a)) (entry a f)

private theorem coord_pure {a b : A} (f : a ⟶ b) :
    coord T a ((I).map f ≫ (P).η.app ((I).obj b)) = ofPair J (identityElement b) ((J).map f) := by
  rw [coord_unit, ← identityElement_map, ofPair_balance, Category.id_comp]

private theorem coord_comp {a b c : A} (f : (I).obj a ⟶ (P).obj ((I).obj b))
    (g : (I).obj b ⟶ (P).obj ((I).obj c)) (h : (J).obj a ⟶ (J).obj b) (k : (J).obj b ⟶ (J).obj c)
    (hf : coord T a f = ofPair J (identityElement b) h)
    (hg : coord T b g = ofPair J (identityElement c) k) :
    coord T a (f ≫ (P).map g ≫ (P).μ.app ((I).obj c)) =
      ofPair J (identityElement c) (h ≫ k) := by
  let X := (I).obj c
  have hn := ((α).hom.naturality g)
  change (N).map ((P).map g) ≫ (α).hom.app ((P).obj X) =
    (α).hom.app ((I).obj b) ≫ (S T).map ((N).map g) at hn
  have e : (N).map ((P).map g ≫ (P).μ.app X) ≫ (α).hom.app X =
      (α).hom.app ((I).obj b) ≫ (S T).map ((N).map g ≫ (α).hom.app X) ≫ (S T).μ.app ((N).obj X) := by
    erw [Functor.map_comp, Category.assoc, (nerveComparison_compatible T).mul X,
      ← Category.assoc, hn, Functor.map_comp, Category.assoc]
  have evaluated := ConcreteCategory.congr_hom (NatTrans.congr_app e (op a)) (entry a f)
  change ((α).hom.app X).app (op a)
      (((N).map ((P).map g ≫ (P).μ.app X)).app (op a) (entry a f)) =
    ((S T).μ.app ((N).obj X)).app (op a)
      (((S T).map ((N).map g ≫ (α).hom.app X)).app (op a) (coord T a f)) at evaluated
  rw [entry_map] at evaluated
  rw [show coord T a (f ≫ (P).map g ≫ (P).μ.app X) = _ from evaluated, hf]
  change ((S T).μ.app ((N).obj X)).app (op a)
    (ofPair J (((α).hom.app X).app (op b) (((N).map g).app (op b) (identityElement b))) h) = _
  rw [show identityElement b = entry b (𝟙 ((I).obj b)) from rfl, entry_map, Category.id_comp]
  change ((S T).μ.app ((N).obj X)).app (op a) (ofPair J (coord T b g) h) = _
  rw [hg, monad_mul_ofPair]

/-- The hom bijection between the recovered free arities and the original theory. -/
def recoveredHomEquiv (a b : FreeArity I P) :
    (a ⟶ b) ≃ ((J).obj a ⟶ (J).obj b) :=
  (homEquiv I P a b).trans ((coordEquiv T a ((I).obj b)).trans (representableEquiv T a b))

private theorem recoveredHomEquiv_coord {a b : FreeArity I P} (h : a ⟶ b) :
    coord T a (homEquiv I P a b h) = ofPair J (identityElement b) (recoveredHomEquiv T a b h) :=
  ((representableEquiv T a b).symm_apply_apply _).symm

/-- The category of recovered free arities gives the original theory on its labels. -/
def recoveredTheoryFunctor : FreeArity I P ⥤ T.target where
  obj := (J).obj
  map := recoveredHomEquiv T _ _
  map_id a := by
    change unpack T a a (coord T a (homEquiv I P a a (𝟙 a))) = _
    rw [homEquiv_id, ← Category.id_comp ((P).η.app ((I).obj a)), coord_unit]
    exact unpack_identity T _ _ _
  map_comp {a b c} f g := by
    change unpack T a c (coord T a (homEquiv I P a c (f ≫ g))) = _
    rw [homEquiv_comp, coord_comp T _ _ _ _ (recoveredHomEquiv_coord T f)
      (recoveredHomEquiv_coord T g)]
    exact unpack_identity T _ _ _

theorem recoveredTheoryFunctor_pure :
    pureArity I P ⋙ recoveredTheoryFunctor T = J := by
  refine CategoryTheory.Functor.ext (fun a => rfl) ?_
  intro a b f
  change unpack T a b (coord T a (homEquiv I P a b ((pureArity I P).map f))) =
    eqToHom rfl ≫ (J).map f ≫ eqToHom rfl
  erw [homEquiv_pure, coord_pure, unpack_identity]
  simp

end TheoryRecovery

section TheoryNaturality

variable {E κ} {T U : Theory E κ} (f : T ⟶ U)

open private transport_pair from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryMonadToTheory

private theorem triangleMap_pair (W : Aᵒᵖ ⥤ Type w) (a b : A)
    (z : W.obj (op b)) (h : T.j.obj a ⟶ T.j.obj b) :
    ((triangleMap T f).app W).app (op a) (ofPair T.j z h) =
      ofPair U.j z (eqToHom (CategoryTheory.Functor.congr_obj f.comm a).symm ≫
        f.functor.map h ≫ eqToHom (CategoryTheory.Functor.congr_obj f.comm b)) := by
  rw [triangleMap, NatTrans.comp_app, eqToHom_app]
  change (eqToHom (congrArg (fun j => (presheafMonad.{w,w,w,w,w} j).obj W) f.comm)).app (op a)
    (((triangleNatTrans T.j f.functor).app W).app (op a) (ofPair T.j z h)) = _
  rw [triangleNatTrans_ofPair]
  exact transport_pair E κ f.comm W a b z (f.functor.map h)

private theorem coord_change (a b : A) (h : (I).obj a ⟶ (theoryMonad T).obj ((I).obj b)) :
    coord U a (h ≫ (theoryMonadMap T f).app ((I).obj b)) =
      ((triangleMap T f).app ((N).obj ((I).obj b))).app (op a) (coord T a h) := by
  rw [coord, ← entry_map]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (theoryMonadMap_comparison T f ((I).obj b)) (op a)) (entry a h)

private theorem theoryRecovery_naturality :
    recoveredTheoryFunctor T ⋙ f.functor =
      changeFreeArity E κ (theoryMonadMap T f) ⋙ recoveredTheoryFunctor U := by
  refine CategoryTheory.Functor.ext (fun a => CategoryTheory.Functor.congr_obj f.comm a) ?_
  intro a b h
  change f.functor.map (recoveredHomEquiv T a b h) =
    eqToHom (CategoryTheory.Functor.congr_obj f.comm a) ≫
      recoveredHomEquiv U a b ((changeFreeArity E κ (theoryMonadMap T f)).map h) ≫
        eqToHom (CategoryTheory.Functor.congr_obj f.comm b).symm
  rw [← cancel_mono (eqToHom (CategoryTheory.Functor.congr_obj f.comm b)),
    Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← cancel_epi (eqToHom (CategoryTheory.Functor.congr_obj f.comm a).symm),
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  apply (representableEquiv U a b).symm.injective
  change ofPair U.j (identityElement b)
      (eqToHom (CategoryTheory.Functor.congr_obj f.comm a).symm ≫
        f.functor.map (recoveredHomEquiv T a b h) ≫
          eqToHom (CategoryTheory.Functor.congr_obj f.comm b)) =
    ofPair U.j (identityElement b)
      (recoveredHomEquiv U a b ((changeFreeArity E κ (theoryMonadMap T f)).map h))
  erw [← recoveredHomEquiv_coord U, changeFreeArity_map, coord_change f,
    recoveredHomEquiv_coord T, triangleMap_pair]

end TheoryNaturality

open private inverse_triangle from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryTheoryDefinitions

private instance recoveredTheoryFunctor_isIso (T : Theory E κ) :
    (recoveredTheoryFunctor T).IsIso where
  bijective_obj := T.bijective
  full := ⟨fun f => (recoveredHomEquiv T _ _).surjective f⟩
  faithful := ⟨fun h => (recoveredHomEquiv T _ _).injective h⟩

private def recoverTheory (T : Theory E κ) : ((F) ⋙ (G)).obj T ≅ T := by
  let e := (recoveredTheoryFunctor T).asIsomorphism
  have h : (((F) ⋙ (G)).obj T).j ⋙ e.functor = T.j :=
    recoveredTheoryFunctor_pure T
  refine ⟨⟨e.functor, h⟩, ⟨e.inverse, inverse_triangle e h⟩, ?_, ?_⟩
  · exact Specs.TopicsUA.OrdinaryTheory.hom_ext e.unit_eq.symm
  · exact Specs.TopicsUA.OrdinaryTheory.hom_ext e.counit_eq

/-- The recovery of a theory commutes with its strict triangles. -/
def theoryRecovery : (F) ⋙ (G) ≅ 𝟭 _ :=
  NatIso.ofComponents (recoverTheory E κ) (fun f =>
    Specs.TopicsUA.OrdinaryTheory.hom_ext (theoryRecovery_naturality f).symm)

/-- The ordinary equivalence at regular arities. -/
def correspondence : Theory E κ ≌ AccessibleMonads E κ :=
  CategoryTheory.Equivalence.mk (F) (G) (theoryRecovery E κ).symm (monadRecovery E κ)

open private pullCarrierIso plainCarrier_pull from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryTheoryToMonad

private theorem correspondence_spec :
    Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.IsOrdinaryCorrespondence E κ
      (correspondence E κ) := by
  refine ⟨fun T => purePreserves E κ T.obj, fun T => rfl,
    nerveComparison, nerveComparison_compatible, ?_, ?_, ?_, ?_, ?_⟩
  · intro T U f X
    exact theoryMonadMap_comparison T f X
  · intro T U p
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (changeFreeArity_compatibility E κ p.hom).1
  · refine ⟨theoryRecovery E κ, ?_⟩
    intro T a b h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact recoveredHomEquiv_coord T h
  · let β (T : AccessibleMonads E κ) :=
      letI : T.obj.toFunctor.IsCardinalAccessible κ := T.property
      comparisonIso E κ T.obj
    refine ⟨β, ?_, ?_⟩
    · intro T
      simp only [eqToIso_refl, Iso.refl_trans]
      exact ⟨comparisonHom_formula E κ T.obj, comparisonHom_laws E κ T.obj⟩
    · intro T X
      exact recoverMonad_map E κ T X
  · refine ⟨concreteToAlgebra, concreteToAlgebra_isEquivalence, concreteToAlgebra_over,
      fun T => ⟨modelEquivalence T⟩, ?_⟩
    intro T U f
    refine ⟨concreteToAlgebra_pull T f, fun M => ?_⟩
    change HEq ((pullCarrierIso (W := N) f.functor f.comm).hom.app M) (𝟙 M.obj.right)
    let h := (plainCarrier_pull (W := N) f.functor f.comm).symm
    change HEq ((eqToHom h).app M) (𝟙 M.obj.right)
    exact (eqToHom_app h M).heq.trans (eqToHom_heq_id_dom _ _ _)

theorem ordinaryCorrespondenceAt :
    Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.ordinaryCorrespondenceAt E κ :=
  ⟨correspondence E κ, correspondence_spec E κ⟩

theorem ordinaryCorrespondence :
    Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.ordinaryCorrespondence.{w,v,u} :=
  ordinaryCorrespondenceAt

section AlgebraModels

open Specs.TopicsUA.OrdinaryMonadTheory (AlgebraModelFormula)
open private modelValue from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryMonadToTheory
open private concreteAlgebra_map from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.OrdinaryTheoryToMonad

private theorem algebraModels_formula (P : Monad E) :
    AlgebraModelFormula (E := E) (κ := κ) (algebraModels E κ P) (algebraModelRestriction E κ P) := by
  intro X a b f z
  change Specs.TopicsUA.OrdinaryMonadTheory.nerveEquiv E κ X.A a (modelValue E κ P X f z) = _
  simp only [modelValue, Equiv.apply_symm_apply]
  rfl

variable (T : AccessibleMonads E κ)

local notation "P" => T.obj
local notation "B" => OrdinaryMonadTheory.theory E κ P
local notation "Q" => theoryMonad B
local notation "M" => algebraModels E κ P
local notation "ρ" => algebraModelRestriction E κ P

/-- An algebra gives a model with the same carrier and the given restriction isomorphism. -/
def algebraToConcreteModels : (P).Algebra ⥤ OrdinaryTheory.ConcreteModels B N :=
  (Specs.TopicsUA.OrdinaryTheory.isConcreteModel (pureArity I P) N).lift
    { obj := fun X => ⟨(M).obj X, X.A, (ρ).hom.app X⟩
      map := fun f => ⟨(M).map f, f.f, (ρ).hom.naturality f⟩
      map_id := fun X => CommaMorphism.ext ((M).map_id X) rfl
      map_comp := fun f g => CommaMorphism.ext ((M).map_comp f g) rfl }
    (fun X => inferInstanceAs (IsIso ((ρ).app X).hom))

private theorem algebraToConcreteModels_isEquivalence :
    (algebraToConcreteModels E κ T).IsEquivalence := by
  let H := algebraToConcreteModels E κ T
  let K := concreteToAlgebra B
  let i := recoverMonad E κ T
  let R := Monad.algebraFunctorOfMonadHom i.hom
  have c : H ⋙ K ≅ R := NatIso.ofComponents (fun X => Monad.Algebra.isoMk (Iso.refl X.A) (by
    change (Q).map (𝟙 X.A) ≫ i.hom.app X.A ≫ X.a = (K.obj (H.obj X)).a ≫ 𝟙 X.A
    erw [(Q).toFunctor.map_id, Category.id_comp, Category.comp_id]
    apply (N).map_injective
    simp only [CategoryTheory.Functor.map_comp]
    erw [recoverMonad_map E κ T X.A, concreteAlgebra_map B (H.obj X), Category.assoc]
    congr 1
    have h := modelPresheaf_comparison_action E κ P X
    change (comparisonHom E κ P).app X.A ≫ (N).map X.a =
      (S B).map (inv ((ρ).hom.app X)) ≫
        ((OrdinaryPresheaf.comparison (pureArity I P)).obj ((M).obj X)).a ≫ (ρ).hom.app X
    erw [h, ← Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl)) (by
    intro X Y f
    apply Monad.Algebra.Hom.ext
    change f.f ≫ 𝟙 Y.A = 𝟙 X.A ≫ f.f
    simp)
  have : R.IsEquivalence :=
    inferInstanceAs ((Monad.algebraEquivOfIsoMonads i).inverse.IsEquivalence)
  have : (H ⋙ K).IsEquivalence := CategoryTheory.Functor.isEquivalence_of_iso c.symm
  have : K.IsEquivalence := concreteToAlgebra_isEquivalence B
  exact CategoryTheory.Functor.isEquivalence_of_comp_right H K

theorem algebraModelCorrespondenceAt :
    Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.algebraModelsAt E κ := by
  intro T'
  let H := algebraToConcreteModels E κ T'
  have hH : H.IsEquivalence := algebraToConcreteModels_isEquivalence E κ T'
  let B' := OrdinaryMonadTheory.theory E κ T'.obj
  refine ⟨purePreserves E κ T'.obj, algebraModels E κ T'.obj, algebraModelRestriction E κ T'.obj,
    H, toModels E κ T'.obj, algebraModels_formula E κ T'.obj, hH, ?_, rfl, rfl, rfl⟩
  change (H ⋙ (modelEquivalence B').inverse).IsEquivalence
  infer_instance

theorem algebraModelCorrespondence :
    Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.algebraModelCorrespondence.{w,v,u} :=
  algebraModelCorrespondenceAt

end AlgebraModels

section Finite

open _root_.UniversalAlgebra (LawvereTheory FinitarySetMonad FinSetSkeleton)
open _root_.UniversalAlgebra.LawvereTheoryMonadCorrespondence
open FinitaryPowerPresentation
open Specs.TopicsUA.OrdinaryTheoryMonadEquivalence
  (prepull AlgebraPresheaves FiniteChange FiniteForwardFor)
open Specs.TopicsUA.OrdinaryMonadTheory (AlgebraModelFormula ChangeFormula)
open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (ofMonad)
open Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms (toTheoryHom)
open Specs.UniversalAlgebra.ReconstructFinitaryMonadAction (MonadModel)

attribute [local instance] Cardinal.fact_isRegular_aleph0
local instance : Category.{w} LawvereTheory.{w} := Specs.UniversalAlgebra.LawvereTheory.category

set_option hygiene false in
local notation "κ₀" => Cardinal.aleph0.{w}
set_option hygiene false in
local notation "I₀" => inclusion (Type w) κ₀
set_option hygiene false in
local notation "N₀" => nerve (Type w) κ₀

private theorem finiteForwardOf (M : ∀ T : FinitarySetMonad.{w}, AlgebraPresheaves T)
    (ρ : ∀ T, M T ⋙ OrdinaryTheory.restriction (pureArity I₀ T.obj) ≅ T.obj.forget ⋙ N₀)
    (hM : ∀ T, AlgebraModelFormula (E := Type w) (κ := κ₀) (M T) (ρ T))
    (D₀ : FiniteChange.{w})
    (hC : ∀ {T U : FinitarySetMonad.{w}} (p : T.obj ⟶ U.obj),
      pureArity I₀ T.obj ⋙ D₀ p = pureArity I₀ U.obj)
    (hD : ∀ {T U : FinitarySetMonad.{w}} (p : T.obj ⟶ U.obj),
      ChangeFormula (E := Type w) (κ := κ₀) p (D₀ p) (hC p)) :
    FiniteForwardFor M ρ (@D₀) := by
  obtain ⟨a, ha, ⟨α⟩⟩ := finiteAritySkeleton.{w}
  obtain ⟨e, he, hp⟩ := model_compatibility.{w}
  let c (T : FinitarySetMonad.{w}) :=
    (finiteFreeArityComparison.{w} a α ha T.obj).some
  have hβ (T : FinitarySetMonad.{w}) :=
    finiteFreeArityModels.{w} (c T) (M T) (ρ T) (hM T) (e T) (he T)
  let β (T : FinitarySetMonad.{w}) :=
    Classical.choose (hβ T)
  refine ⟨a, α, c, e, he, β, ha, fun T => Classical.choose_spec (hβ T), ?_⟩
  intro T U p
  let D := D₀ p
  have hd := finiteFreeArityChange.{w} (c T) (c U) p D (hC p) (hD p)
  obtain ⟨R, hR, hR₀, s, hs⟩ := hp p
  refine ⟨hd, ⟨R, hR, hR₀, s, hs⟩, ⟨?_⟩⟩
  let L := (ofMonad T.obj).modelProperty.ι
  let K := (ofMonad U.obj).modelProperty.ι
  let Q := Specs.UniversalAlgebra.LawvereTheory.toFunctor (toTheoryHom p)
  let P := Monad.algebraFunctorOfMonadHom p
  have square : prepull (c U).theory.functor ⋙ prepull Q =
      prepull D.op ⋙ prepull (c T).theory.functor := by
    change prepull (Q ⋙ (c U).theory.functor) = prepull ((c T).theory.functor ⋙ D.op)
    rw [hd]
  calc
    P ⋙ M T ⋙ prepull (c T).theory.functor ≅ P ⋙ (e T).functor ⋙ L :=
      CategoryTheory.Functor.isoWhiskerLeft P (β T)
    _ ≅ (P ⋙ (e T).functor) ⋙ L := (CategoryTheory.Functor.associator _ _ _).symm
    _ ≅ ((e U).functor ⋙ R) ⋙ L := CategoryTheory.Functor.isoWhiskerRight s L
    _ ≅ (e U).functor ⋙ R ⋙ L := CategoryTheory.Functor.associator _ _ _
    _ ≅ (e U).functor ⋙ K ⋙ prepull Q := CategoryTheory.Functor.isoWhiskerLeft _ (eqToIso hR)
    _ ≅ ((e U).functor ⋙ K) ⋙ prepull Q := (CategoryTheory.Functor.associator _ _ _).symm
    _ ≅ (M U ⋙ prepull (c U).theory.functor) ⋙ prepull Q :=
      CategoryTheory.Functor.isoWhiskerRight (β U).symm _
    _ ≅ M U ⋙ prepull (c U).theory.functor ⋙ prepull Q :=
      CategoryTheory.Functor.associator _ _ _
    _ ≅ M U ⋙ prepull D.op ⋙ prepull (c T).theory.functor :=
      CategoryTheory.Functor.isoWhiskerLeft _ (eqToIso square)

theorem finiteForward : Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.finiteForward.{w} := by
  let M (T : FinitarySetMonad.{w}) := algebraModels (Type w) κ₀ T.obj
  let ρ (T : FinitarySetMonad.{w}) := algebraModelRestriction (Type w) κ₀ T.obj
  let D : FiniteChange.{w} := fun {_ _} p => changeFreeArity (Type w) κ₀ p
  let hc {T U : FinitarySetMonad.{w}} (p : T.obj ⟶ U.obj) :=
    changeFreeArity_comm (Type w) κ₀ p
  have hM (T : FinitarySetMonad.{w}) : AlgebraModelFormula (M T) (ρ T) :=
    algebraModels_formula (Type w) κ₀ T.obj
  have hd {T U : FinitarySetMonad.{w}} (p : T.obj ⟶ U.obj) :
      ChangeFormula (E := Type w) (κ := κ₀) p (D p) (hc p) :=
    (changeFreeArity_compatibility (Type w) κ₀ p).1
  exact ⟨M, ρ, @D, @hc, hM, @hd, finiteForwardOf M ρ @hM @D @hc @hd⟩

/-- The equivalence between the two presentations of the category of finitary set monads. -/
def finitaryReindexing : AccessibleMonads (Type w) κ₀ ≌ FinitarySetMonad.{w} := by
  let F₀ : AccessibleMonads (Type w) κ₀ ⥤ FinitarySetMonad.{w} :=
    { obj := fun T => ⟨T.obj, (finitaryMonadCriterion T.obj).1 T.property⟩
      map := fun p => ⟨p.hom⟩ }
  let G₀ : FinitarySetMonad.{w} ⥤ AccessibleMonads (Type w) κ₀ :=
    { obj := fun T => ⟨T.obj, (finitaryMonadCriterion T.obj).2 T.property⟩
      map := fun p => ⟨p.hom⟩ }
  exact CategoryTheory.Equivalence.mk F₀ G₀ (Iso.refl _) (Iso.refl _)

private def oppositeIsoCat {C D : Type*} [Category* C] [Category* D] (e : IsoCat C D) :
    IsoCat Cᵒᵖ Dᵒᵖ where
  functor := e.functor.op
  inverse := e.inverse.op
  unit_eq := congrArg CategoryTheory.Functor.op e.unit_eq
  counit_eq := congrArg CategoryTheory.Functor.op e.counit_eq

theorem finiteInverse : Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.finiteInverse.{w} := by
  obtain ⟨l', hl, _⟩ := theory_equivalence.{w}
  obtain ⟨a, ha, ⟨α⟩⟩ := finiteAritySkeleton.{w}
  let c (T : Monad (Type w)) := (finiteFreeArityComparison.{w} a α ha T).some
  let d := correspondence (Type w) κ₀
  let r := finitaryReindexing.{w}
  let l := l'.changeFunctor (eqToIso hl)
  let e := d.trans (r.trans l)
  let b (X : Theory (Type w) κ₀) :
      IsoCat (e.functor.obj X).Obj X.targetᵒᵖ :=
    (c (theoryMonad X)).theory.trans
      (oppositeIsoCat ((recoveredTheoryFunctor X).asIsomorphism))
  refine ⟨d, r, l, e, a, b, correspondence_spec (Type w) κ₀, ha, ⟨α⟩, ?_, ?_,
    fun T => rfl, fun p => HEq.rfl, rfl, rfl, ⟨?_⟩⟩
  · intro X
    let P := theoryMonad X
    change (ofMonad P).J ⋙ (c P).theory.functor ⋙ (recoveredTheoryFunctor X).op =
      a.functor.op ⋙ X.j.op
    rw [← CategoryTheory.Functor.assoc, (c P).pure, CategoryTheory.Functor.assoc]
    exact congrArg (a.functor.op ⋙ ·)
      (congrArg CategoryTheory.Functor.op (recoveredTheoryFunctor_pure X))
  · intro X Y f
    let p := theoryMonadMap X f
    let D := changeFreeArity (Type w) κ₀ p
    let H := Specs.UniversalAlgebra.LawvereTheory.toFunctor (toTheoryHom p)
    change H ⋙ (c (theoryMonad Y)).theory.functor ⋙ (recoveredTheoryFunctor Y).op =
      ((c (theoryMonad X)).theory.functor ⋙ (recoveredTheoryFunctor X).op) ⋙ f.functor.op
    have h := finiteFreeArityChange.{w} (c (theoryMonad X)) (c (theoryMonad Y)) p D
      (changeFreeArity_comm (Type w) κ₀ p) (changeFreeArity_compatibility (Type w) κ₀ p).1
    change (c (theoryMonad X)).theory.functor ⋙ D.op = H ⋙ (c (theoryMonad Y)).theory.functor at h
    rw [← CategoryTheory.Functor.assoc, ← h, CategoryTheory.Functor.assoc,
      CategoryTheory.Functor.assoc]
    exact congrArg ((c (theoryMonad X)).theory.functor ⋙ ·)
      (congrArg CategoryTheory.Functor.op (theoryRecovery_naturality f).symm)
  · calc
      e.inverse ⋙ d.functor ⋙ r.functor ≅
          l.inverse ⋙ r.inverse ⋙ d.inverse ⋙ d.functor ⋙ r.functor :=
        eqToIso (by simp only [e, CategoryTheory.Equivalence.trans_inverse, CategoryTheory.Functor.assoc])
      _ ≅ l.inverse ⋙ r.inverse ⋙ r.functor :=
        CategoryTheory.Functor.isoWhiskerLeft _ (CategoryTheory.Functor.isoWhiskerLeft _ (d.invFunIdAssoc r.functor))
      _ ≅ l.inverse ⋙ 𝟭 _ := CategoryTheory.Functor.isoWhiskerLeft _ r.counitIso
      _ ≅ l.inverse := CategoryTheory.Functor.rightUnitor _

theorem finitarySpecialization :
    Specs.TopicsUA.OrdinaryTheoryMonadEquivalence.finitarySpecialization.{w,v,u} :=
  ⟨chosenTheoryPresentation, lawvereModels, finiteForward, finiteInverse⟩

end Finite

end

end TopicsUA.OrdinaryTheoryMonadEquivalence

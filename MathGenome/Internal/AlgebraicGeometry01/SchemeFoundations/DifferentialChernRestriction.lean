import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernRestriction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialChernClassConstruction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ClosedImmersionCohomology
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped AlgebraicGeometry

set_option maxRecDepth 1000
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.DifferentialChernRestriction
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ClosedImmersionCohomology
open LinearAlgebraicGroups.ClosedImmersionCohomology
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.DifferentialChernClassConstruction

noncomputable section

universe u

namespace SchemeFoundations.DifferentialChernRestriction

open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullback_frame_bijective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private res_refl res_comp res_app pairCochain_closed from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialChernClassConstruction

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
  (p : X ⟶ base k) (i : Y ⟶ X)

local notation "ΩX" => relativeDifferentials p
local notation "ΩY" => relativeDifferentials (i ≫ p)
local notation "P" => Scheme.Modules.pushforward i
local notation "P₊" => Functor.mapHomologicalComplex (Scheme.Modules.pushforward i) (ComplexShape.up ℕ)

private abbrev differentialAdjoint
    (β : (Scheme.Modules.pullback i).obj ΩX ⟶ ΩY) : ΩX ⟶ (P).obj ΩY :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ β

set_option backward.isDefEq.respectTransparency false in
private theorem adjoint_dlog
    (β : (Scheme.Modules.pullback i).obj ΩX ⟶ ΩY) (hβ : IsClosedCoefficient p i β)
    (U : X.Opens) (g : Γ(X, U)ˣ) :
    (differentialAdjoint p i β).app U (dlog p U g) =
      dlog (i ≫ p) (i ⁻¹ᵁ U) (Units.map (i.app U).hom g) := by
  let α := differentialAdjoint p i β
  have hd (b : Γ(X, U)) : α.app U ((relativeDifferential p).d b) =
      (relativeDifferential (i ≫ p)).d (i.app U b) := by
    dsimp only [α, differentialAdjoint]
    rw [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app]
    exact hβ U b
  change α.app U ((↑g⁻¹ : Γ(X, U)) • (relativeDifferential p).d (↑g : Γ(X, U))) = _
  rw [Scheme.Modules.Hom.app_smul, hd]
  rfl

variable [IsClosedImmersion i]

include p in
private theorem preimage_affineIntersections {J : Type u} [LinearOrder J]
    (U : J → X.Opens) (hU : AffineIntersections U) :
    AffineIntersections (fun a => i ⁻¹ᵁ U a) := by
  intro n e
  rw [tupleOpen_pullback (X := Over.mk p) (Y := Over.mk (i ≫ p)) i U e]
  exact (hU n e).preimage i

set_option backward.isDefEq.respectTransparency false in
private abbrev pullFrames {J : Type u} {M : X.Modules} (T : AffineFrames M J) :
    AffineFrames ((Scheme.Modules.pullback i).obj M) J where
  opens a := i ⁻¹ᵁ T.opens a
  isAffine a := (T.isAffine a).preimage i
  cover := i.iSup_preimage_eq_top T.cover
  frame a := pullSection i M (T.opens a) (T.frame a)
  isFrame a := (isIso_sectionMap_iff _).2 fun W h =>
    pullback_frame_bijective i (T.frame a) (T.isFrame a) h
  transition a b := by
    change Γ(Y, i ⁻¹ᵁ (T.opens a ⊓ T.opens b))ˣ
    exact Units.map (i.app (T.opens a ⊓ T.opens b)).hom (T.transition a b)
  transition_eq a b := by
    let η : M ⟶ (P).obj ((Scheme.Modules.pullback i).obj M) :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
    have e := congrArg (η.app (T.opens a ⊓ T.opens b)) (T.transition_eq a b)
    change η.app _ (res M inf_le_right (T.frame b)) =
      η.app _ ((T.transition a b : Γ(X, T.opens a ⊓ T.opens b)) •
        res M inf_le_left (T.frame a)) at e
    rw [Scheme.Modules.Hom.app_smul] at e
    have hb := res_app η (show T.opens a ⊓ T.opens b ≤ T.opens b from inf_le_right) (T.frame b)
    have ha := res_app η (show T.opens a ⊓ T.opens b ≤ T.opens a from inf_le_left) (T.frame a)
    rw [← hb, ← ha] at e
    exact e

omit [IsClosedImmersion i] in
private theorem sameBase :
    i ≫ (Over.mk p).hom = (Over.mk (i ≫ p)).hom ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
  change i ≫ p = (i ≫ p) ≫ Spec.map (𝟙 (CommRingCat.of k))
  simp

/-- Restriction on derived cohomology is the map of the adjoint coefficient
morphism followed by the closed-immersion comparison. -/
private def closedCohomologyMap
    (β : (Scheme.Modules.pullback i).obj ΩX ⟶ ΩY) : HOne p ⟶ HOne (i ≫ p) :=
  let e := closedImmersionCohomologyIso (X := Over.mk p) (Z := Over.mk (i ≫ p))
    (RingHom.id k) i (sameBase p i) 1
  (sectionCohomologyIso p 1).inv.app ΩX ≫
    (cohomology (Over.mk p) 1).map (differentialAdjoint p i β) ≫ e.hom.app ΩY ≫
    (ModuleCat.restrictScalarsId k).hom.app _ ≫ (sectionCohomologyIso (i ≫ p) 1).hom.app ΩY

section OrderedPairs

open private resolutionRow_exact_succ cochainFamily cochainFamily_diff
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

variable {J : Type u} [LinearOrder J] (U : J → X.Opens) {F : X.Modules}

private def increasingPair {a b : J} (h : a < b) : Fin 2 ↪o J :=
  OrderEmbedding.ofStrictMono ![a,b] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro l
    have : l = 0 := Subsingleton.elim _ _
    subst l
    exact h)

private lemma tuplePair_le (e : Fin 2 ↪o J) : tupleOpen U e ≤ U (e 0) ⊓ U (e 1) :=
  le_inf (iInf_le _ 0) (iInf_le _ 1)

private lemma le_tuplePair (e : Fin 2 ↪o J) : U (e 0) ⊓ U (e 1) ≤ tupleOpen U e := by
  apply le_iInf
  exact Fin.forall_fin_two.mpr ⟨inf_le_left, inf_le_right⟩

private def increasingValue (c : (SheafCech (X := Over.mk p) U F).X 1)
    (a b : J) (h : a < b) : Γ(F, U a ⊓ U b) :=
  res F (le_tuplePair U (increasingPair h)) (c (increasingPair h))

/-- Extend an increasing-pair cochain by antisymmetry and give it zero
diagonal. The restrictions transport between the two orders of each intersection. -/
private def allPairValues (c : (SheafCech (X := Over.mk p) U F).X 1)
    (a b : J) : Γ(F, U a ⊓ U b) :=
  if h : a < b then increasingValue p U c a b h
  else if h' : b < a then
    -res F (le_inf inf_le_right inf_le_left) (increasingValue p U c b a h')
  else 0

set_option backward.isDefEq.respectTransparency false in
private lemma allPairValues_ordered (c : (SheafCech (X := Over.mk p) U F).X 1) :
    pairCochain p U F (allPairValues p U c) = c := by
  funext e
  have h : e 0 < e 1 := e.strictMono (by decide)
  have he : increasingPair h = e := by
    apply RelEmbedding.ext
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  change res F (tuplePair_le U e) (allPairValues p U c (e 0) (e 1)) = c e
  rw [allPairValues, dite_eq_left h]
  unfold increasingValue
  erw [res_comp]
  have aux (q : Fin 2 ↪o J) (hqe : q = e) (hq : tupleOpen U e ≤ tupleOpen U q) :
      res F hq (c q) = c e := by
    subst q
    exact res_refl F (c e)
  exact aux _ he _

private lemma section_injective {E : X.Modules} (f : F ⟶ E) [Mono f] (W : X.Opens) :
    Function.Injective (f.app W) := by
  let f' : (F : SheafOfModules.{u} X.ringCatSheaf) ⟶ E := f
  have hf : Mono f' := ‹Mono f›
  let eval := SheafOfModules.evaluation.{u} X.ringCatSheaf (op W)
  have hm : Mono (eval.map f') := @Functor.map_mono _ _ _ _ eval inferInstance _ _ f' hf
  exact (ModuleCat.mono_iff_injective (eval.map f')).mp hm

omit [LinearOrder J] in
set_option backward.isDefEq.respectTransparency false in
private lemma pairCocycle_of_primitives {E : X.Modules} (η : F ⟶ E) [Mono η]
    (z : ∀ a b, Γ(F, U a ⊓ U b)) (s : ∀ a, Γ(E, U a))
    (hs : ∀ a b, res E inf_le_left (s a) - res E inf_le_right (s b) =
      η.app (U a ⊓ U b) (z a b)) : PairCocycle U F z := by
  intro a b c W ha hb hc
  have hp (a b : J) (ha : W ≤ U a) (hb : W ≤ U b) :
      res E ha (s a) - res E hb (s b) =
        η.app W (res F (le_inf ha hb) (z a b)) := by
    have h := congrArg (res E (le_inf ha hb)) (hs a b)
    rwa [map_sub, res_comp, res_comp, res_app] at h
  apply section_injective η W
  rw [map_add, ← hp a b ha hb, ← hp b c hb hc, ← hp a c ha hc]
  abel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- In an injective coefficient sheaf, row exactness writes the ordered cocycle
as a difference of local sections. The same difference computes its extension
on all pairs, so the cocycle condition follows by injectivity on sections. -/
private lemma orderedCycle_pairCocycle [Fintype J]
    (hU : (⨆ a, U a) = ⊤) (I : InjectiveResolution F)
    (c : (SheafCech (X := Over.mk p) U F).X 1)
    (hc : (SheafCech (X := Over.mk p) U F).d 1 2 c = 0) :
    PairCocycle U F (allPairValues p U c) := by
  let E := I.cocomplex.X 0
  let η : F ⟶ E := I.ι.f 0
  let K := SheafCech (X := Over.mk p) U E
  let f : SheafCech (X := Over.mk p) U F ⟶ K :=
    (sheafCechFunctor (X := Over.mk p) U).map η
  have hfc : K.d 1 2 (f.f 1 c) = 0 := by
    have h := ConcreteCategory.congr_hom (f.comm 1 2) c
    simpa only [ConcreteCategory.comp_apply, hc, map_zero] using h
  have hK := resolutionRow_exact_succ (X := Over.mk p) U hU E (I.injective 0) 0
  have he := (exactAt_iff' K 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (by rfl : (ComplexShape.up ℕ).Rel 0 1))
    ((ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2))).mp hK
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp he (f.f 1 c) hfc
  let s (a : J) : Γ(E, U a) := -cochainFamily (Over.mk p) U E v a
  have hlt (a b : J) (hab : a < b) :
      res E inf_le_left (s a) - res E inf_le_right (s b) =
        η.app (U a ⊓ U b) (increasingValue p U c a b hab) := by
    let e := increasingPair hab
    have h := congrFun hv e
    change K.d 0 1 v e = η.app (tupleOpen U e) (c e) at h
    rw [cochainFamily_diff] at h
    have ha : tupleOpen U e ≤ U a := iInf_le _ (0 : Fin 2)
    have hb : tupleOpen U e ≤ U b := iInf_le _ (1 : Fin 2)
    change res E hb (cochainFamily (Over.mk p) U E v b) -
      res E ha (cochainFamily (Over.mk p) U E v a) = _ at h
    let hw : U a ⊓ U b ≤ tupleOpen U e := le_tuplePair U e
    have hh := congrArg (res E hw) h
    change res E hw (res E hb (cochainFamily (Over.mk p) U E v b) -
      res E ha (cochainFamily (Over.mk p) U E v a)) = _ at hh
    rw [map_sub, res_comp, res_comp, res_app] at hh
    change res E inf_le_right (cochainFamily (Over.mk p) U E v b) -
      res E inf_le_left (cochainFamily (Over.mk p) U E v a) =
      η.app (U a ⊓ U b) (increasingValue p U c a b hab) at hh
    change res E inf_le_left (-cochainFamily (Over.mk p) U E v a) -
      res E inf_le_right (-cochainFamily (Over.mk p) U E v b) = _
    rw [map_neg, map_neg, neg_sub_neg]
    exact hh
  have : Mono η := by dsimp only [η]; infer_instance
  apply pairCocycle_of_primitives U η _ s
  intro a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · simpa only [allPairValues, dite_eq_left hab] using hlt a b hab
  · simp only [allPairValues, lt_irrefl, dite_false, map_zero, sub_self]
  · rw [allPairValues, dite_eq_right (not_lt_of_gt hba), dite_eq_left hba]
    have hh := congrArg (res E (le_inf inf_le_right inf_le_left : U a ⊓ U b ≤ U b ⊓ U a))
      (hlt b a hba)
    rw [map_sub, res_comp, res_comp, res_app] at hh
    calc
      _ = -(res E inf_le_right (s b) - res E inf_le_left (s a)) := (neg_sub _ _).symm
      _ = _ := by
        rw [hh]
        exact ((η.app (U a ⊓ U b)).hom.map_neg _).symm

end OrderedPairs


section ResolutionMaps

private abbrev globalComplex {X : Scheme.{u}} (p : X ⟶ base k)
    (K : CochainComplex X.Modules ℕ) :=
  ((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).obj K

set_option backward.isDefEq.respectTransparency false in
private def globalPushLift {K : CochainComplex Y.Modules ℕ} {L : CochainComplex X.Modules ℕ}
    (l : (P₊).obj K ⟶ L) : globalComplex (i ≫ p) K ⟶ globalComplex p L :=
  (NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsId k).inv (.up ℕ)).app
    (globalComplex (i ≫ p) K) ≫
  (pushforwardSectionsComplexIso (X := Over.mk p) (Z := Over.mk (i ≫ p)) (RingHom.id k) i (sameBase p i) K).inv ≫
  ((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).map l

set_option backward.isDefEq.respectTransparency false in
private lemma identityScalar_homology (K : CochainComplex (ModuleCat.{u} k) ℕ) :
    (ModuleCat.restrictScalarsId k).inv.app (K.homology 1) ≫
      (restrictCohomologyIso (RingHom.id k) K 1).hom =
    homologyMap ((NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsId k).inv
      (.up ℕ)).app K) 1 := by
  let S := K.sc 1
  let R := ModuleCat.restrictScalars.{u} (RingHom.id k)
  let τ := (ModuleCat.restrictScalarsId.{u} k).inv
  change τ.app S.homology ≫ (S.mapHomologyIso R).inv =
    ShortComplex.homologyMap (S.mapNatTrans τ)
  have hid : (S.mapHomologyIso (𝟭 (ModuleCat.{u} k))).hom = 𝟙 S.homology := by
    let h := S.homologyData.left
    have hi : (h.map (𝟭 (ModuleCat.{u} k))).cyclesIso.hom = h.cyclesIso.hom := by
      apply (cancel_mono h.i).mp
      exact ((h.map (𝟭 (ModuleCat.{u} k))).cyclesIso_hom_comp_i).trans h.cyclesIso_hom_comp_i.symm
    have hh : (h.map (𝟭 (ModuleCat.{u} k))).homologyIso.hom = h.homologyIso.hom := by
      apply (cancel_epi S.homologyπ).mp
      exact ((h.map (𝟭 (ModuleCat.{u} k))).homologyπ_comp_homologyIso_hom).trans
        ((congrArg (fun g => g ≫ h.π) hi).trans h.homologyπ_comp_homologyIso_hom.symm)
    rw [h.mapHomologyIso_eq (𝟭 _), Iso.trans_hom, hh]
    exact h.homologyIso.hom_inv_id
  have hid' : (S.mapHomologyIso (𝟭 (ModuleCat.{u} k))).inv = 𝟙 S.homology := by
    apply (cancel_mono (S.mapHomologyIso (𝟭 (ModuleCat.{u} k))).hom).mp
    refine (S.mapHomologyIso (𝟭 (ModuleCat.{u} k))).inv_hom_id.trans ?_
    exact hid.symm.trans (Category.id_comp (S.mapHomologyIso (𝟭 (ModuleCat.{u} k))).hom).symm
  rw [τ.app_homology S, hid']
  dsimp only [R]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact Category.id_comp (ShortComplex.homologyMap (S.mapNatTrans τ))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private lemma closedMap_resolution
    (β : (Scheme.Modules.pullback i).obj ΩX ⟶ ΩY)
    (I : InjectiveResolution ΩX) (J : InjectiveResolution ΩY)
    (H : InjectiveResolution ((P).obj ΩY))
    (l : (P₊).obj J.cocomplex ⟶ H.cocomplex) (hl : LiftsIdentity J H l) :
    closedCohomologyMap p i β ≫ (sectionResolutionIso (i ≫ p) ΩY J).hom ≫
      homologyMap (globalPushLift p i l) 1 =
    (sectionResolutionIso p ΩX I).hom ≫
      homologyMap (((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).map
        (InjectiveResolution.desc (differentialAdjoint p i β) H I)) 1 := by
  let α := differentialAdjoint p i β
  let SX := sectionsFunctor (Over.mk p)
  let SY := sectionsFunctor (Over.mk (i ≫ p))
  have : SX.Additive := inferInstanceAs (sectionsFunctor (Over.mk p)).Additive
  have : SY.Additive := inferInstanceAs (sectionsFunctor (Over.mk (i ≫ p))).Additive
  let SYc := SY.mapHomologicalComplex (.up ℕ)
  let SXc := SX.mapHomologicalComplex (.up ℕ)
  let R := ModuleCat.restrictScalars.{u} (RingHom.id k)
  let t := ModuleCat.restrictScalarsId.{u} k
  let K := SYc.obj J.cocomplex
  let d := J.isoRightDerivedObj SY 1
  let e := closedImmersionCohomologyIso (X := Over.mk p) (Z := Over.mk (i ≫ p))
    (RingHom.id k) i (sameBase p i) 1
  let b := pushforwardSectionsComplexIso (X := Over.mk p) (Z := Over.mk (i ≫ p)) (RingHom.id k) i (sameBase p i) J.cocomplex
  let f := InjectiveResolution.desc α H I
  have hRight := SX.rightDerived_map_eq 1 α f (InjectiveResolution.desc_commutes α H I)
  have hLeft := closedImmersionCohomologyIso_inv_app (X := Over.mk p) (Z := Over.mk (i ≫ p)) (RingHom.id k) i (sameBase p i)
    1 J H l hl
  change R.map d.hom ≫ (restrictCohomologyIso (RingHom.id k) K 1).hom ≫
    homologyMap (b.inv ≫ SXc.map l) 1 ≫ (H.isoRightDerivedObj SX 1).inv =
      e.inv.app ΩY at hLeft
  have h : t.hom.app ((cohomology (Over.mk (i ≫ p)) 1).obj ΩY) ≫ d.hom ≫
      homologyMap (globalPushLift p i l) 1 =
    e.inv.app ΩY ≫ (H.isoRightDerivedObj SX 1).hom := by
    rw [← hLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ ≫ _ ≫ homologyMap
      ((NatTrans.mapHomologicalComplex t.inv (.up ℕ)).app K ≫ (b.inv ≫ SXc.map l)) 1 = _
    rw [homologyMap_comp, ← identityScalar_homology]
    have hn : t.hom.app ((SY.rightDerived 1).obj ΩY) ≫ d.hom =
        R.map d.hom ≫ t.hom.app (K.homology 1) := (t.hom.naturality d.hom).symm
    rw [← Category.assoc]
    erw [hn]
    simp only [Category.assoc]
    change R.map d.hom ≫ t.hom.app (K.homology 1) ≫ t.inv.app (K.homology 1) ≫ _ = _
    simp only [Iso.hom_inv_id_app_assoc]
  change ((sectionCohomologyIso p 1).inv.app ΩX ≫ (cohomology (Over.mk p) 1).map α ≫
      e.hom.app ΩY ≫ t.hom.app _ ≫ (sectionCohomologyIso (i ≫ p) 1).hom.app ΩY) ≫
      (((sectionCohomologyIso (i ≫ p) 1).inv.app ΩY) ≫ d.hom) ≫ _ =
    (((sectionCohomologyIso p 1).inv.app ΩX) ≫ (I.isoRightDerivedObj SX 1).hom) ≫
      homologyMap (SXc.map f) 1
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [h]
  simp only [Iso.hom_inv_id_app_assoc]
  change _ ≫ (SX.rightDerived 1).map α ≫ _ = _
  rw [hRight]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end ResolutionMaps

private abbrev inverseImageCover {J : Type u} (i : Y ⟶ X) (U : J → X.Opens) :
    J → Y.Opens := fun a => i ⁻¹ᵁ U a

section PullPairs

variable {J : Type u} [LinearOrder J] (U : J → X.Opens)
  {F : X.Modules} {G : Y.Modules}

local notation "V" => inverseImageCover i U

private abbrev pulledPairs (α : F ⟶ (P).obj G) (z : ∀ a b, Γ(F, U a ⊓ U b)) :
    ∀ a b, Γ(G, V a ⊓ V b) :=
  fun a b => α.app (U a ⊓ U b) (z a b)

omit [IsClosedImmersion i] [LinearOrder J] in
set_option backward.isDefEq.respectTransparency false in
private lemma pull_pairCocycle (α : F ⟶ (P).obj G)
    (z : ∀ a b, Γ(F, U a ⊓ U b)) (hz : PairCocycle U F z) :
    PairCocycle V G (pulledPairs i U α z) := by
  intro a b c W ha hb hc
  let T := U a ⊓ U b ⊓ U c
  let h₁ : T ≤ U a := inf_le_left.trans inf_le_left
  let h₂ : T ≤ U b := inf_le_left.trans inf_le_right
  let h₃ : T ≤ U c := inf_le_right
  have hW : W ≤ i ⁻¹ᵁ T := le_inf (le_inf ha hb) hc
  have h := congrArg (fun t => res G hW (α.app T t)) (hz a b c T h₁ h₂ h₃)
  rw [map_add, map_add] at h
  have eq (j l : J) (hj : T ≤ U j) (hl : T ≤ U l) :
      res G hW (α.app T (res F (le_inf hj hl) (z j l))) =
        res G (hW.trans (i.preimage_mono (le_inf hj hl))) (pulledPairs i U α z j l) := by
    rw [← res_app α]
    exact res_comp G _ _ _
  rwa [eq a b h₁ h₂, eq b c h₂ h₃, eq a c h₁ h₃] at h

omit [IsClosedImmersion i] in
set_option backward.isDefEq.respectTransparency false in
private lemma pulled_pairCochain_apply (α : F ⟶ (P).obj G)
    (z : ∀ a b, Γ(F, U a ⊓ U b)) (e : Fin 2 ↪o J) :
    pairCochain (i ≫ p) V G (pulledPairs i U α z) e =
      G.presheaf.map (pullbackToIntersection (X := Over.mk p) (Y := Over.mk (i ≫ p)) i U e).op
        (α.app (tupleOpen U e) (pairCochain p U F z e)) := by
  let h := tuplePair_le U e
  let h' := (tupleOpen_pullback (X := Over.mk p) (Y := Over.mk (i ≫ p)) i U e).le
  change res G (tuplePair_le V e) (pulledPairs i U α z (e 0) (e 1)) =
      res G h' (α.app (tupleOpen U e) (res F h (z (e 0) (e 1))))
  rw [← res_app α]
  exact (res_comp G h' (i.preimage_mono h) _).symm

end PullPairs

section PrimitiveMaps

variable {J : Type u} (U : J → X.Opens)

private abbrev evalChain {K L : CochainComplex X.Modules ℕ} (l : K ⟶ L)
    (n : ℕ) (W : X.Opens) := (l.f n).app W

set_option backward.isDefEq.respectTransparency false in
private lemma mapPrimitiveDifference
    {K L : CochainComplex X.Modules ℕ} (l : K ⟶ L)
    (s : ∀ a, Γ(K.X 0, U a)) (x : Γ(K.X 1, ⊤))
    (hx : ∀ a, res (K.X 1) le_top x = (K.d 0 1).app (U a) (s a)) (a : J) :
    res (L.X 1) le_top (evalChain l 1 ⊤ x) =
      (L.d 0 1).app (U a) (evalChain l 0 (U a) (s a)) := by
  change res (L.X 1) le_top ((l.f 1).app ⊤ x) = _
  rw [res_app, hx, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    ← l.comm, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]

set_option backward.isDefEq.respectTransparency false in
private lemma map_closed {K L : CochainComplex X.Modules ℕ} (l : K ⟶ L)
    (x : Γ(K.X 1, ⊤)) (hx : (K.d 1 2).app ⊤ x = 0) :
    (L.d 1 2).app ⊤ (evalChain l 1 ⊤ x) = 0 := by
  change (L.d 1 2).app ⊤ ((l.f 1).app ⊤ x) = _
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, l.comm,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hx, map_zero]

set_option backward.isDefEq.respectTransparency false in
private lemma global_boundary_of_primitives
    (hU : (⨆ a, U a) = ⊤) (K : CochainComplex X.Modules ℕ)
    (s t : ∀ a, Γ(K.X 0, U a))
    (hst : ∀ a b, res (K.X 0) inf_le_left (s a) - res (K.X 0) inf_le_right (s b) =
      res (K.X 0) inf_le_left (t a) - res (K.X 0) inf_le_right (t b))
    (x y : Γ(K.X 1, ⊤))
    (hx : ∀ a, res (K.X 1) le_top x = (K.d 0 1).app (U a) (s a))
    (hy : ∀ a, res (K.X 1) le_top y = (K.d 0 1).app (U a) (t a)) :
    ∃ q : Γ(K.X 0, ⊤), (K.d 0 1).app ⊤ q = x - y := by
  let A : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨(K.X 0).presheaf, (K.X 0).isSheaf⟩
  let B : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨(K.X 1).presheaf, (K.X 1).isSheaf⟩
  have hst' : TopCat.Presheaf.IsCompatible A.obj U (fun a => s a - t a) := by
    intro a b
    change res (K.X 0) inf_le_left (s a - t a) = res (K.X 0) inf_le_right (s b - t b)
    rw [map_sub, map_sub]
    have h := hst a b
    have h := sub_eq_iff_eq_add.mp h
    rw [h]
    abel
  obtain ⟨q, hq, _⟩ := A.existsUnique_gluing' U ⊤ (fun a => (U a).leTop) hU.ge _ hst'
  refine ⟨q, ?_⟩
  apply B.eq_of_locally_eq' U ⊤ (fun a => (U a).leTop) hU.ge
  intro a
  have hqa : res (K.X 0) le_top q = s a - t a := hq a
  change res (K.X 1) le_top ((K.d 0 1).app ⊤ q) = res (K.X 1) le_top (x - y)
  rw [res_app, hqa, map_sub, map_sub, hx, hy]

end PrimitiveMaps
section Comparison

private lemma nextOne : (ComplexShape.up ℕ).next 1 = 2 :=
  (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)

private lemma prevOne : (ComplexShape.up ℕ).prev 1 = 0 :=
  (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)

set_option backward.isDefEq.respectTransparency false in
private lemma cycleClass_iCycles (K : CochainComplex (ModuleCat.{u} k) ℕ)
    (z : K.cycles 1) (c : K.X 1) (hc : K.d 1 2 c = 0) (e : K.iCycles 1 z = c) :
    cycleClass K nextOne c hc = K.homologyπ 1 z := by
  apply congrArg (K.homologyπ 1)
  apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  exact (K.i_cyclesMk c 2 nextOne hc).trans e.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- In a resolution of the direct image, the two images of the primitives
have equal Čech differences. Their difference glues to a global primitive
whose differential gives the difference of the two global cycles. -/
private lemma classes_from_primitives
    (β : (Scheme.Modules.pullback i).obj ΩX ⟶ ΩY)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
    (hU : (⨆ a, U a) = ⊤)
    (I : InjectiveResolution ΩX) (IY : InjectiveResolution ΩY)
    (z : ∀ a b, Γ(ΩX, U a ⊓ U b))
    (s : ∀ a, Γ(I.cocomplex.X 0, U a))
    (t : ∀ a, Γ(IY.cocomplex.X 0, i ⁻¹ᵁ U a))
    (hs : ∀ a b, res (I.cocomplex.X 0) inf_le_left (s a) -
      res (I.cocomplex.X 0) inf_le_right (s b) = (I.ι.f 0).app _ (z a b))
    (ht : ∀ a b, res (IY.cocomplex.X 0) inf_le_left (t a) -
      res (IY.cocomplex.X 0) inf_le_right (t b) =
      (IY.ι.f 0).app _ (pulledPairs i U (differentialAdjoint p i β) z a b))
    (x : Γ(I.cocomplex.X 1, ⊤)) (y : Γ(IY.cocomplex.X 1, ⊤))
    (hx : ∀ a, res (I.cocomplex.X 1) le_top x = (I.cocomplex.d 0 1).app (U a) (s a))
    (hy : ∀ a, res (IY.cocomplex.X 1) le_top y =
      (IY.cocomplex.d 0 1).app (i ⁻¹ᵁ U a) (t a))
    (dx : (I.cocomplex.d 1 2).app ⊤ x = 0) (dy : (IY.cocomplex.d 1 2).app ⊤ y = 0) :
    closedCohomologyMap p i β ((sectionResolutionIso p ΩX I).inv
      (cycleClass (globalComplex p I.cocomplex) nextOne x dx)) =
    (sectionResolutionIso (i ≫ p) ΩY IY).inv
      (cycleClass (globalComplex (i ≫ p) IY.cocomplex) nextOne y dy) := by
  let H := injectiveResolution ((P).obj ΩY)
  obtain ⟨l, hl⟩ := exists_lift i IY H
  let α := differentialAdjoint p i β
  let f := InjectiveResolution.desc α H I
  let f' := ((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).map f
  let l' := globalPushLift p i l
  let e := sectionResolutionIso p ΩX I
  let e' := sectionResolutionIso (i ≫ p) ΩY IY
  let m := closedCohomologyMap p i β
  let x' := evalChain f 1 ⊤ x
  let y' := evalChain l 1 ⊤ y
  have hy' (a : J) : res (H.cocomplex.X 1) le_top y' =
      (H.cocomplex.d 0 1).app (U a) (evalChain l 0 (U a) (t a)) :=
    mapPrimitiveDifference U l t y (fun b => hy b) a
  have hst (a b : J) :
      res (H.cocomplex.X 0) inf_le_left (evalChain f 0 (U a) (s a)) -
      res (H.cocomplex.X 0) inf_le_right (evalChain f 0 (U b) (s b)) =
      res (H.cocomplex.X 0) inf_le_left (evalChain l 0 (U a) (t a)) -
      res (H.cocomplex.X 0) inf_le_right (evalChain l 0 (U b) (t b)) := by
    let E := (P₊).obj IY.cocomplex
    have ht' : res (E.X 0) inf_le_left (t a) - res (E.X 0) inf_le_right (t b) =
        ((P).map (IY.ι.f 0)).app (U a ⊓ U b) (α.app (U a ⊓ U b) (z a b)) := ht a b
    have hl' : (P).map (IY.ι.f 0) ≫ l.f 0 = H.ι.f 0 := hl
    have hf : I.ι.f 0 ≫ f.f 0 = α ≫ (P).map (IY.ι.f 0) ≫ l.f 0 := by
      rw [hl']
      exact InjectiveResolution.desc_commutes_zero α H I
    dsimp only [evalChain]
    rw [res_app, res_app, res_app, res_app, ← map_sub, ← map_sub, hs, ht']
    exact ConcreteCategory.congr_hom
      (congrArg (fun g : ΩX ⟶ H.cocomplex.X 0 => g.app (U a ⊓ U b)) hf) (z a b)
  obtain ⟨q, hq⟩ := global_boundary_of_primitives U hU H.cocomplex
    (fun a => evalChain f 0 (U a) (s a)) (fun a => evalChain l 0 (U a) (t a))
    hst
    x' y' (mapPrimitiveDifference U f s x hx) hy'
  have hd : (H.cocomplex.d 1 2).app ⊤ x' = 0 := map_closed f x dx
  have hd' : (H.cocomplex.d 1 2).app ⊤ y' = 0 := map_closed l y dy
  have hy_apply : l'.f 1 y = y' := rfl
  have hxy : homologyMap f' 1 (cycleClass (globalComplex p I.cocomplex) nextOne x dx) =
      homologyMap l' 1 (cycleClass (globalComplex (i ≫ p) IY.cocomplex) nextOne y dy) := by
    rw [cycleClass_map f' nextOne x dx hd]
    have hd'' : (globalComplex p H.cocomplex).d 1 2 (l'.f 1 y) = 0 :=
      hy_apply.symm ▸ hd'
    rw [cycleClass_map l' nextOne y dy hd'']
    exact cycleClass_boundary (globalComplex p H.cocomplex) nextOne prevOne
      x' y' hd hd' q hq
  have : IsIso (homologyMap l' 1) := by
    have := sections_quasiIso (X := Over.mk p) i IY H l hl
    have h : IsIso ((NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsId k).inv
      (.up ℕ)).app (globalComplex (i ≫ p) IY.cocomplex)) :=
      inferInstanceAs (IsIso ((NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsId k)
        (.up ℕ)).inv.app (globalComplex (i ≫ p) IY.cocomplex)))
    dsimp only [l', globalPushLift]
    rw [homologyMap_comp, homologyMap_comp]
    infer_instance
  apply (ModuleCat.mono_iff_injective (e'.hom ≫ homologyMap l' 1)).mp inferInstance
  have hh := closedMap_resolution p i β I IY H l hl
  change (e'.hom ≫ homologyMap l' 1)
      (m (e.inv (cycleClass (globalComplex p I.cocomplex) nextOne x dx))) =
    (e'.hom ≫ homologyMap l' 1)
      (e'.inv (cycleClass (globalComplex (i ≫ p) IY.cocomplex) nextOne y dy))
  rw [← ConcreteCategory.comp_apply, show m ≫ e'.hom ≫ homologyMap l' 1 = e.hom ≫ homologyMap f' 1 from hh]
  simpa only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] using hxy

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private lemma closedCohomologyMap_representatives
    (β : (Scheme.Modules.pullback i).obj ΩX ⟶ ΩY) :
    IsClosedCohomologyRestriction p i β (closedCohomologyMap p i β) := by
  intro J _ _ U hU _
  dsimp only
  let V : J → Y.Opens := fun a => i ⁻¹ᵁ U a
  let F := ΩX
  let G := ΩY
  let K := differentialCech p U
  let L := differentialCech (i ≫ p) V
  let α := differentialAdjoint p i β
  intro a b ha hb z
  let I := injectiveResolution F
  let IY := injectiveResolution G
  let c := K.iCycles 1 z
  have hc : K.d 1 2 c = 0 := by
    have h := ConcreteCategory.congr_hom (K.iCycles_d 1 2) z
    exact h
  let Z := allPairValues p U c
  let W := pulledPairs i U α Z
  have hZ : PairCocycle U F Z := orderedCycle_pairCocycle p U hU I c hc
  have hW : PairCocycle V G W := pull_pairCocycle i U α Z hZ
  have hV : (⨆ j, V j) = ⊤ := i.iSup_preimage_eq_top hU
  obtain ⟨s, hs⟩ := exists_localPrimitives p U F hU I Z hZ
  obtain ⟨t, ht⟩ := exists_localPrimitives (i ≫ p) V G hV IY W hW
  obtain ⟨x, hx, dx⟩ := glueDifferentials U F hU I Z s hs
  obtain ⟨y, hy, dy⟩ := glueDifferentials V G hV IY W t ht
  let w := L.cyclesMk (pairCochain (i ≫ p) V G W) 2 nextOne
    (pairCochain_closed (i ≫ p) V G W hW)
  have hw : L.iCycles 1 w = pairCochain (i ≫ p) V G W :=
    L.i_cyclesMk _ 2 nextOne _
  have hZc : pairCochain p U F Z = c := allPairValues_ordered p U c
  refine ⟨w, ?_, ?_⟩
  · intro e
    change L.iCycles 1 w e =
      G.presheaf.map (pullbackToIntersection (X := Over.mk p) (Y := Over.mk (i ≫ p)) i U e).op
        (α.app (tupleOpen U e) (c e))
    rw [hw, ← hZc]
    exact pulled_pairCochain_apply p i U α Z e
  · let u := (sectionResolutionIso p F I).inv
      (cycleClass (globalComplex p I.cocomplex) nextOne x dx)
    let v := (sectionResolutionIso (i ≫ p) G IY).inv
      (cycleClass (globalComplex (i ≫ p) IY.cocomplex) nextOne y dy)
    have h₁ : (a 1).hom u = K.homologyπ 1 z := by
      refine (compares_localPrimitive p U F I Z hZ s hs x hx dx a (ha I)).trans ?_
      exact cycleClass_iCycles K z _ _ hZc.symm
    have h₂ : (b 1).hom v = L.homologyπ 1 w := by
      refine (compares_localPrimitive (i ≫ p) V G IY W hW t ht y hy dy b (hb IY)).trans ?_
      exact cycleClass_iCycles L w _ _ hw
    have h₃ : closedCohomologyMap p i β u = v :=
      classes_from_primitives p i β U hU I IY Z s t hs ht x y hx hy dx dy
    change (b 1).hom (closedCohomologyMap p i β ((a 1).inv (K.homologyπ 1 z))) =
      L.homologyπ 1 w
    rw [← h₁, Iso.hom_inv_id_apply, h₃, h₂]

end Comparison

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private lemma restricts_chern (c : ChernFamily.{u}) (hc : IsChernFamily c)
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (β : (Scheme.Modules.pullback i).obj ΩX ⟶ ΩY) (hβ : IsClosedCoefficient p i β)
    (M : LineBundle X) :
    ∃ h : IsLineBundle ((Scheme.Modules.pullback i).obj M.val),
      closedCohomologyMap p i β (c p (picClass M)) = c (i ≫ p) (picClass ⟨_, h⟩) := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let h := SchemeFoundations.LineBundles.pullbackIsLineBundle i M.val M.property
  refine ⟨h, ?_⟩
  obtain ⟨J, hJ, ⟨T⟩⟩ := finiteAffineFrames M
  let : Fintype J := hJ
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  let T' := pullFrames i T
  have hA := SchemeFoundations.AffineCoverCohomology.affineIntersections p T.opens T.isAffine
  have hA' := preimage_affineIntersections p i T.opens hA
  have hF := SchemeFoundations.QuasiCoherentDifferentials.quasicoherent p
  have hG := SchemeFoundations.QuasiCoherentDifferentials.quasicoherent (i ≫ p)
  obtain ⟨a, _, ha⟩ :=
    SchemeFoundations.AffineCoverCohomology.affineCoverComparison p T.opens T.cover hA
  obtain ⟨b, _, hb⟩ :=
    SchemeFoundations.AffineCoverCohomology.affineCoverComparison (i ≫ p) T'.opens T'.cover hA'
  let a₁ := a ΩX hF
  let b₁ := b ΩY hG
  obtain ⟨z, hz, hcz⟩ := (hc p).1 M T
  obtain ⟨w, hw, hcw⟩ := (hc (i ≫ p)).1 ⟨_, h⟩ T'
  have hcz' := hcz a₁ (ha ΩX hF)
  have hcw' := hcw b₁ (hb ΩY hG)
  obtain ⟨w', hw', hr⟩ :=
    closedCohomologyMap_representatives p i β T.opens T.cover hA a₁ b₁
      (ha ΩX hF) (hb ΩY hG) z
  have he : w' = w := by
    apply (ModuleCat.mono_iff_injective ((differentialCech (i ≫ p) T'.opens).iCycles 1)).mp
      inferInstance
    funext e
    rw [hw' e, hw e, hz e]
    let α := differentialAdjoint p i β
    let g (a b : J) := dlog p _ (T.transition a b)
    let ρ := (ΩY).presheaf.map
      (pullbackToIntersection (X := Over.mk p) (Y := Over.mk (i ≫ p)) i T.opens e).op
    have hz₁ := congrArg (fun v : Γ(ΩX, tupleOpen T.opens e) =>
      ρ (α.app (tupleOpen T.opens e) v)) (dlog_pairCochain p T e).symm
    have hz₂ := pulled_pairCochain_apply p i T.opens α g e
    refine hz₁.trans (hz₂.symm.trans ?_)
    have hpairs : pulledPairs i T.opens α g = fun a b => dlog (i ≫ p) _ (T'.transition a b) :=
      funext fun a => funext fun b => adjoint_dlog p i β hβ _ _
    rw [hpairs]
    exact dlog_pairCochain (i ≫ p) T' e
  apply (ModuleCat.mono_iff_injective (b₁ 1).hom).mp inferInstance
  have hr' := hr
  change (b₁ 1).hom (closedCohomologyMap p i β
    ((a₁ 1).inv ((differentialCech p T.opens).homologyπ 1 z))) =
      (differentialCech (i ≫ p) T'.opens).homologyπ 1 w' at hr'
  rw [← hcz', Iso.hom_inv_id_apply, he, ← hcw'] at hr'
  exact hr'

/-- The canonical closed restriction carries every logarithmic Chern family to
its values on the sheaf-theoretic restrictions of line bundles. -/
theorem closedRestriction : ClosedRestriction.{u} := by
  intro c hc k _ X Y p _ _ _ i _
  obtain ⟨_, β, _, _, _, _, hβ⟩ := SchemeFoundations.ConormalDifferentialSequence.right_exact i p
  exact ⟨β, closedCohomologyMap p i β, hβ, closedCohomologyMap_representatives p i β,
    restricts_chern p i c hc β hβ⟩

end SchemeFoundations.DifferentialChernRestriction

import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.SteinbergDegreeTwo
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.RingPlusModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.StableSteinbergExtension
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory P202Specs.Topology P202Specs.SingularChains P202.Cellular
open scoped MonoidAlgebra

namespace KTheoryFoundations.Plus

open TopologyModelSpec GroupClassifyingSpec CoverSpec CoverHomologySpec
open PlusCellModelSpec PlusExtensionSpec RingPlusModelSpec SteinbergDegreeTwoSpec
open RelativeHurewiczSpec SimplicialHomologySpec
open Specs.SteinbergPresentation (elementaryMap k₂Map)
open P103.BalancedTensor (leftUnit leftUnit_natural)
open ALG02GroupTheory.IntegralBar (homologyMap)

universe u

set_option backward.isDefEq.respectTransparency false

section RegularCoefficients

variable {D : Type u} [Group D]
variable {V W : ModuleCat.{u} ℤ} {A : D →* End V} {B : D →* End W}

open private integralScalarsIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology

private def regularDegreeIso (A : D →* End V) :
    (rightTensor ℤ[D] ℤ[D]).obj (representedModule A) ≅ V :=
  (leftUnit (R := ℤ[D]) (B := representedModule A)).toIntLinearEquiv.toModuleIso ≪≫
    integralScalarsIso A

private lemma regularDegreeIso_natural (f : V ⟶ W)
    (hf : ∀ q, (A q).asHom ≫ f = f ≫ (B q).asHom) :
    (rightTensor ℤ[D] ℤ[D]).map (representedMap f hf) ≫ (regularDegreeIso B).hom =
      (regularDegreeIso A).hom ≫ f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact leftUnit_natural (representedMap f hf).hom z

variable {K L : ChainComplex (ModuleCat.{u} ℤ) ℤ}

private abbrev regularChains (D : Type u) [Group D] :=
  (rightTensor ℤ[D] ℤ[D]).mapHomologicalComplex (ComplexShape.down ℤ)

private def regularChainIso (a : D →* End K) :
    (regularChains D).obj (representedComplex a) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i => regularDegreeIso (degreeAction a i))
    (fun i j _ => (regularDegreeIso_natural (K.d i j) (fun q => (a q).asHom.comm i j)).symm)

private lemma regularChainIso_natural {a : D →* End K} {b : D →* End L}
    (f : K ⟶ L) (hf : ∀ q, (a q).asHom ≫ f = f ≫ (b q).asHom) :
    (regularChains D).map (representedChainMap f hf) ≫ (regularChainIso b).hom =
      (regularChainIso a).hom ≫ f := by
  ext i : 1
  exact regularDegreeIso_natural (A := degreeAction a i) (B := degreeAction b i)
    (f.f i) (fun q => congrArg (fun g : K ⟶ L => g.f i) (hf q))

private lemma regular_homology_isIso {a : D →* End K} {b : D →* End L}
    (f : K ⟶ L) (hf : ∀ q, (a q).asHom ≫ f = f ≫ (b q).asHom) (n : ℤ)
    (h : IsIso (HomologicalComplex.homologyMap
      ((regularChains D).map (representedChainMap f hf)) n)) :
    IsIso (HomologicalComplex.homologyMap f n) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) n
  let : IsIso (H.map ((regularChains D).map (representedChainMap f hf))) := h
  have hn := congrArg H.map (regularChainIso_natural f hf)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hn
  have : IsIso (H.map (regularChainIso a).hom ≫ H.map f) :=
    hn ▸ inferInstanceAs (IsIso
      (H.map ((regularChains D).map (representedChainMap f hf)) ≫ H.map (regularChainIso b).hom))
  exact IsIso.of_isIso_comp_left (H.map (regularChainIso a).hom) (H.map f)

end RegularCoefficients

set_option maxHeartbeats 280000 in
private lemma pullbackLift_homologyIso
    (h : RingPlusModelSpec.ringPlusModel.{u,u}) {R : Type u} [Ring R] (X : PlusPair R) :
    IsIso (H₂.map (TopCat.ofHom (pullbackLift X.incl X.universalPlus.projection.map))) := by
  let := X.normal
  let p := X.universalPlus.projection.map
  let a := (X.piPlus.trans X.universalPlus.deckEquiv).toMonoidHom
  let g := (ordinaryFunctor ℤ ℤ).map (TopCat.ofHom (pullbackLift X.incl p))
  let a₁ := (Functor.mapEnd (TopCat.of (CoverPullback X.incl p)) (ordinaryFunctor ℤ ℤ)).comp
    (deckSpaceAction (E := TopCat.of (CoverPullback X.incl p)) (pullbackProjection X.incl p)
      ((pullbackDeck X.incl p).comp a))
  let a₂ := (Functor.mapEnd X.universalPlus.space (ordinaryFunctor ℤ ℤ)).comp (deckSpaceAction p a)
  have hg : ∀ q, (a₁ q).asHom ≫ g = g ≫ (a₂ q).asHom := by
    intro q
    let l := TopCat.ofHom (pullbackLift X.incl p)
    let d₁ := (deckSpaceAction (E := TopCat.of (CoverPullback X.incl p))
      (pullbackProjection X.incl p) ((pullbackDeck X.incl p).comp a) q).asHom
    let d₂ := (deckSpaceAction p a q).asHom
    change (ordinaryFunctor ℤ ℤ).map d₁ ≫ (ordinaryFunctor ℤ ℤ).map l =
      (ordinaryFunctor ℤ ℤ).map l ≫ (ordinaryFunctor ℤ ℤ).map d₂
    exact ((ordinaryFunctor ℤ ℤ).map_comp d₁ l).symm.trans
      ((ordinaryFunctor ℤ ℤ).map_comp l d₂)
  exact regular_homology_isIso g hg 2 ((h.2 R X).2.2.2 ℤ[Q R] 2)

section BarComparison

private def liftGroup (G : GrpCat.{u}) : SingleObj G ⥤ GroupCategory G where
  obj x := ULift.up x
  map g := g

private def liftGroupNerve (G : GrpCat.{u}) : groupNerve G ⟶ nerve (GroupCategory G) where
  app _ := ↾fun x => (liftGroup G).mapComposableArrows _ |>.obj x
  naturality _ _ _ := rfl

private def groupNerveIso (G : GrpCat.{u}) : nerve (GroupCategory G) ≅ groupNerve G where
  hom := forgetGroupLiftNerve G
  inv := liftGroupNerve G
  hom_inv_id := rfl
  inv_hom_id := rfl

private lemma forgetGroupLift_natural {G H : GrpCat.{u}} (f : G ⟶ H) :
    nerveMap (groupFunctor f.hom) ≫ forgetGroupLiftNerve H =
      forgetGroupLiftNerve G ≫ groupNerveMap f := rfl

private def groupBarIso
    (b : ∀ G : GrpCat.{u}, H₂.obj (realization.obj (groupNerve G)) ≅
      integralRestriction.obj (ALG02GroupTheory.IntegralBar.homology G 2))
    (G : GrpCat.{u}) :
    H₂.obj (BG G) ≅ integralRestriction.obj (ALG02GroupTheory.IntegralBar.homology G 2) :=
  (realization ⋙ H₂).mapIso (groupNerveIso G) ≪≫ b G

private lemma groupBarIso_natural
    (b : ∀ G : GrpCat.{u}, H₂.obj (realization.obj (groupNerve G)) ≅
      integralRestriction.obj (ALG02GroupTheory.IntegralBar.homology G 2))
    (hb : ∀ {G H : GrpCat.{u}} (f : G ⟶ H),
      H₂.map (realization.map (groupNerveMap f)) ≫ (b H).hom =
        (b G).hom ≫ integralRestriction.map (homologyMap f.hom 2))
    {G H : GrpCat.{u}} (f : G ⟶ H) :
    H₂.map (classifyingSpace.map (groupFunctor f.hom).toCatHom) ≫ (groupBarIso b H).hom =
      (groupBarIso b G).hom ≫ integralRestriction.map (homologyMap f.hom 2) := by
  change (realization ⋙ H₂).map (nerveMap (groupFunctor f.hom)) ≫
      (realization ⋙ H₂).map (forgetGroupLiftNerve H) ≫ (b H).hom =
    ((realization ⋙ H₂).map (forgetGroupLiftNerve G) ≫ (b G).hom) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, forgetGroupLift_natural f, Functor.map_comp]
  simp only [Category.assoc, CategoryTheory.Functor.comp_map, hb f]

end BarComparison

section CoverComparison

variable {R S : Type u} [Ring R] [Ring S]

private abbrev elementaryToGeneral (R : Type u) [Ring R] : BG (P R) ⟶ BG (G R) :=
  classifyingSpace.map (groupFunctor (P R).subtype).toCatHom

private abbrev elementaryClassifyingMap (f : R →+* S) : BG (P R) ⟶ BG (P S) :=
  classifyingSpace.map (groupFunctor (elementaryMap f)).toCatHom

private lemma subgroupMap_over_BG (R : Type u) [Ring R] [(P R).Normal] :
    (translationMap (QuotientGroup.mk' (P R))).comp
      (classifyingSpace.map (subgroupInclusion (P R)).toCatHom).hom =
    (elementaryToGeneral R).hom := by
  change (classifyingSpace.map (subgroupInclusion (P R)).toCatHom ≫
    classifyingSpace.map (translationProjection (QuotientGroup.mk' (P R))).toCatHom).hom = _
  rw [← Functor.map_comp]
  rfl

private lemma elementarySquare (f : R →+* S) :
    (classifyingRingMap f).comp (elementaryToGeneral R).hom =
      (elementaryToGeneral S).hom.comp (elementaryClassifyingMap f).hom := by
  change (elementaryToGeneral R ≫
    classifyingSpace.map (groupFunctor (Specs.StableLinear.map f)).toCatHom).hom =
    (elementaryClassifyingMap f ≫ elementaryToGeneral S).hom
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

open private integralHomology_homotopic bgPathConnected classifyingMap_vertex
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.GroupClassifyingSpace

private abbrev continuousHomeomorph {T V : TopCat.{u}} (e : T ≃ₜ V) : C(T, V) :=
  ⟨e, e.continuous⟩

private def homotopyHomologyIso {T V : TopCat.{u}} {t : T} {v : V}
    (b : BasedHomotopyEquiv t v) : H₂.obj T ≅ H₂.obj V where
  hom := H₂.map (TopCat.ofHom b.forward.map)
  inv := H₂.map (TopCat.ofHom b.backward.map)
  hom_inv_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id H₂ T]
    exact integralHomology_homotopic ⟨b.left.toHomotopy⟩ 2
  inv_hom_id := by
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id H₂ V]
    exact integralHomology_homotopic ⟨b.right.toHomotopy⟩ 2

private def homeomorphIso {T V : TopCat.{u}} (e : T ≃ₜ V) : T ≅ V where
  hom := TopCat.ofHom (continuousHomeomorph e)
  inv := TopCat.ofHom (continuousHomeomorph e.symm)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

private structure ElementaryLift (X : PlusPair R) where
  map : BasedMap (bgPoint (P R)) X.universalPlus.point
  projects : X.universalPlus.projection.map.comp map.map =
    X.incl.comp (elementaryToGeneral R).hom
  comparison :
    letI := X.normal
    let p := X.universalPlus.projection.map
    ∃ q : QuotientModel (P R) ≃ₜ CoverPullback X.incl p,
      q (translationPoint (QuotientGroup.mk' (P R))) = pullbackPoint X.basedIncl X.universalPlus.projection ∧
      (∀ z, pullbackProjection X.incl p (q z) = translationMap (QuotientGroup.mk' (P R)) z) ∧
      map.map = (pullbackLift X.incl p).comp
        ((continuousHomeomorph (V := TopCat.of (CoverPullback X.incl p)) q).comp
          (classifyingSpace.map (subgroupInclusion (P R)).toCatHom).hom)
  homologyIso : IsIso (H₂.map (TopCat.ofHom map.map))

private def elementaryLift (h : RingPlusModelSpec.ringPlusModel.{u,u})
    (X : PlusPair R) : ElementaryLift X := by
  letI := X.normal
  letI := X.universalPlus.simplyConnected
  let p := X.universalPlus.projection
  have hq := KTheoryFoundations.Topology.quotientPullback (P R) X.piBG X.edges
    X.basedIncl p X.universalPlus.regular.1 X.piPlus (h.2 R X).2.1
  let q := hq.choose
  have hs := KTheoryFoundations.Topology.subgroupModel (P R)
  let b := hs.choose
  have hb := hs.choose_spec
  let qMap := continuousHomeomorph (V := TopCat.of (CoverPullback X.incl p.map)) q
  let j := (pullbackLift X.incl p.map).comp (qMap.comp b.forward.map)
  have hj : j (bgPoint (P R)) = X.universalPlus.point := by
    change pullbackLift X.incl p.map (q (b.forward.map (bgPoint (P R)))) = _
    rw [b.forward.point, hq.choose_spec.1]
    rfl
  refine ⟨⟨j, hj⟩, ?_, ?_, ?_⟩
  · ext x
    change p.map (pullbackLift X.incl p.map (q (b.forward.map x))) = _
    rw [show p.map (pullbackLift X.incl p.map (q (b.forward.map x))) =
        X.incl (pullbackProjection X.incl p.map (q (b.forward.map x))) from
          (q (b.forward.map x)).property,
      hq.choose_spec.2, hb]
    exact congrArg X.incl (ContinuousMap.congr_fun (subgroupMap_over_BG R) x)
  · refine ⟨q, hq.choose_spec.1, hq.choose_spec.2, ?_⟩
    change j = _
    rw [show j = (pullbackLift X.incl p.map).comp (qMap.comp b.forward.map) from rfl, hb]
  · let := pullbackLift_homologyIso h X
    change IsIso (H₂.map (TopCat.ofHom b.forward.map ≫ (homeomorphIso (V := TopCat.of (CoverPullback X.incl p.map)) q).hom ≫
      TopCat.ofHom (pullbackLift X.incl p.map)))
    rw [Functor.map_comp, Functor.map_comp]
    change IsIso ((homotopyHomologyIso b).hom ≫
      H₂.map (homeomorphIso (V := TopCat.of (CoverPullback X.incl p.map)) q).hom ≫ H₂.map (TopCat.ofHom (pullbackLift X.incl p.map)))
    infer_instance

@[instance_reducible] private def plusCoverCW (X : PlusPair R) : CWStructure X.universalPlus.space := by
  letI := X.normal
  letI := X.bgCW
  letI := X.twoCW.cw
  letI : CWStructure X.space := X.threeCW.cw
  exact CoverHomology.liftedCWStructure X.universalPlus.projection.map X.universalPlus.regular.1

private lemma liftPlusMap (X : PlusPair R) (Y : PlusPair S) (F : BasedMap X.point Y.point) :
    ∃ L : BasedMap X.universalPlus.point Y.universalPlus.point,
      Y.universalPlus.projection.comp L = F.comp X.universalPlus.projection := by
  let := X.universalPlus.simplyConnected
  let := plusCoverCW X
  let := (KTheoryFoundations.Topology.cwCoveringConditions X.universalPlus.space).1
  let p := X.universalPlus.projection
  let q := Y.universalPlus.projection
  have h := KTheoryFoundations.Topology.basedCoverLift (F.comp p) q Y.universalPlus.regular.1
  have hr : (F.comp p).induced.range ≤ q.induced.range := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a 1, map_one]
    exact q.induced.range.one_mem
  obtain ⟨L, ⟨hL, hbase⟩, _⟩ := h.mpr hr
  exact ⟨⟨L, hbase⟩, P202.Topology.pointedMap_ext (ContinuousMap.ext hL)⟩

private lemma elementaryLift_natural (X : PlusPair R) (Y : PlusPair S)
    (jX : ElementaryLift X) (jY : ElementaryLift Y) (f : R →+* S)
    (F : BasedMap X.point Y.point) (hF : F.map.comp X.incl = Y.incl.comp (classifyingRingMap f))
    (L : BasedMap X.universalPlus.point Y.universalPlus.point)
    (hL : Y.universalPlus.projection.comp L = F.comp X.universalPlus.projection) :
    H₂.map (TopCat.ofHom jX.map.map) ≫ H₂.map (TopCat.ofHom L.map) =
      H₂.map (elementaryClassifyingMap f) ≫ H₂.map (TopCat.ofHom jY.map.map) := by
  let := bgPathConnected (P R)
  have hp := (P202.Topology.coveringBridge _ _ _).mp Y.universalPlus.regular.1
  have hj : L.map.comp jX.map.map = jY.map.map.comp (elementaryClassifyingMap f).hom := by
    apply ContinuousMap.ext
    apply congrFun (hp.1.eq_of_comp_eq (L.map.comp jX.map.map).continuous
      (jY.map.map.comp (elementaryClassifyingMap f).hom).continuous ?_ (bgPoint (P R)) ?_)
    · have hLp := congrArg PointedMap.map hL
      have hs := elementarySquare f
      apply funext
      intro x
      change (Y.universalPlus.projection.map.comp L.map) (jX.map.map x) =
        (Y.universalPlus.projection.map.comp jY.map.map) ((elementaryClassifyingMap f) x)
      rw [show Y.universalPlus.projection.map.comp L.map =
        F.map.comp X.universalPlus.projection.map from hLp, jY.projects]
      exact calc
        F.map (X.universalPlus.projection.map (jX.map.map x)) =
          F.map (X.incl ((elementaryToGeneral R) x)) :=
            congrArg F.map (ContinuousMap.congr_fun jX.projects x)
        _ = Y.incl (classifyingRingMap f ((elementaryToGeneral R) x)) :=
            ContinuousMap.congr_fun hF _
        _ = Y.incl ((elementaryToGeneral S) ((elementaryClassifyingMap f) x)) :=
            congrArg Y.incl (ContinuousMap.congr_fun hs x)
    · change L.map (jX.map.map (bgPoint (P R))) =
        jY.map.map ((elementaryClassifyingMap f) (bgPoint (P R)))
      rw [jX.map.point, L.point]
      have hpoint : (elementaryClassifyingMap f) (bgPoint (P R)) = bgPoint (P S) :=
        classifyingMap_vertex (groupFunctor (elementaryMap f)) (groupObject (P R))
      exact ((congrArg jY.map.map hpoint).trans jY.map.point).symm
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun c : C(BG (P R), Y.universalPlus.space) => H₂.map (TopCat.ofHom c)) hj

end CoverComparison

section DegreeTwo

variable {R S : Type u} [Ring R] [Ring S]

private def commutativeOpposite (A : Type u) [CommGroup A] : A ≃* Aᵐᵒᵖ where
  toEquiv := MulOpposite.opEquiv
  map_mul' a b := congrArg MulOpposite.op (mul_comm a b)

private def plusCoverPiIso (X : PlusPair R) :
    PiSucc 1 X.universalPlus.point ≃* plusK X 1 :=
  (MulEquiv.ofBijective (piSuccMap 1 X.universalPlus.projection)
    (KTheoryFoundations.Topology.higherCovering X.universalPlus.projection
      ((P202.Topology.coveringBridge _ _ _).mp X.universalPlus.regular.1).1 0)).trans
    (commutativeOpposite _)

private lemma plusCoverPiIso_apply (X : PlusPair R) (a : PiSucc 1 X.universalPlus.point) :
    plusCoverPiIso X a = higherInduced 1 X.universalPlus.projection (MulOpposite.op a) := rfl

private abbrev liftH₂Iso {X : PlusPair R} (j : ElementaryLift X) :
    H₂.obj (BG (P R)) ≅ H₂.obj X.universalPlus.space :=
  letI := j.homologyIso
  asIso (H₂.map (TopCat.ofHom j.map.map))

private def multiplicativeHomologyIso {A B : ModuleCat.{u} ℤ} (i : A ≅ B) :
    Multiplicative A ≃* Multiplicative B where
  toEquiv := i.toLinearEquiv.toEquiv
  map_mul' := i.hom.hom.map_add

private def plusBarIso (X : PlusPair R) (j : ElementaryLift X)
    (c : PiSucc 1 X.universalPlus.point ≃* Multiplicative (H₂.obj X.universalPlus.space))
    (b : H₂.obj (BG (P R)) ≅ integralRestriction.obj (elementaryGroupHomology R)) :
    plusK X 1 ≃* Multiplicative (elementaryGroupHomology R) :=
  (plusCoverPiIso X).symm.trans (c.trans (multiplicativeHomologyIso ((liftH₂Iso j).symm ≪≫ b)))

private lemma plusCoverPiIso_symm_natural (X : PlusPair R) (Y : PlusPair S)
    (F : BasedMap X.point Y.point) (L : BasedMap X.universalPlus.point Y.universalPlus.point)
    (hL : Y.universalPlus.projection.comp L = F.comp X.universalPlus.projection)
    (a : plusK X 1) :
    (plusCoverPiIso Y).symm (higherInduced 1 F a) =
      piSuccMap 1 L ((plusCoverPiIso X).symm a) := by
  let x := (plusCoverPiIso X).symm a
  apply (plusCoverPiIso Y).injective
  rw [MulEquiv.apply_symm_apply, plusCoverPiIso_apply]
  change higherInduced 1 F a =
    higherInduced 1 Y.universalPlus.projection (higherInduced 1 L (MulOpposite.op x))
  rw [← MonoidHom.comp_apply, ← P202.Topology.higherInduced_comp, hL,
    P202.Topology.higherInduced_comp, MonoidHom.comp_apply]
  have hx := (plusCoverPiIso_apply X x).symm.trans ((plusCoverPiIso X).apply_symm_apply a)
  exact congrArg (fun z : plusK X 1 => higherInduced 1 F z) hx.symm

set_option maxHeartbeats 550000 in
private lemma plusBarIso_natural (X : PlusPair R) (Y : PlusPair S)
    (jX : ElementaryLift X) (jY : ElementaryLift Y)
    (cX : PiSucc 1 X.universalPlus.point ≃* Multiplicative (H₂.obj X.universalPlus.space))
    (cY : PiSucc 1 Y.universalPlus.point ≃* Multiplicative (H₂.obj Y.universalPlus.space))
    (b : ∀ G : GrpCat.{u}, H₂.obj (realization.obj (groupNerve G)) ≅
      integralRestriction.obj (ALG02GroupTheory.IntegralBar.homology G 2))
    (hb : ∀ {G H : GrpCat.{u}} (f : G ⟶ H),
      H₂.map (realization.map (groupNerveMap f)) ≫ (b H).hom =
        (b G).hom ≫ integralRestriction.map (homologyMap f.hom 2))
    (f : R →+* S) (F : BasedMap X.point Y.point)
    (hF : F.map.comp X.incl = Y.incl.comp (classifyingRingMap f))
    (L : BasedMap X.universalPlus.point Y.universalPlus.point)
    (hL : Y.universalPlus.projection.comp L = F.comp X.universalPlus.projection)
    (hc : ∀ x : PiSucc 1 X.universalPlus.point, cY (piSuccMap 1 L x) =
      Multiplicative.ofAdd (H₂.map (TopCat.ofHom L.map) (cX x).toAdd))
    (a : plusK X 1) :
    plusBarIso Y jY cY (groupBarIso b (GrpCat.of (P S))) (higherInduced 1 F a) =
      Multiplicative.ofAdd (homologyMap (elementaryMap f) 2
        (plusBarIso X jX cX (groupBarIso b (GrpCat.of (P R))) a).toAdd) := by
  let x := (plusCoverPiIso X).symm a
  have hπ := plusCoverPiIso_symm_natural X Y F L hL a
  have hj := elementaryLift_natural X Y jX jY f F hF L hL
  let A := H₂.map (elementaryClassifyingMap f)
  let B := H₂.map (TopCat.ofHom L.map)
  let iX := liftH₂Iso jX
  let iY := liftH₂Iso jY
  change iX.hom ≫ B = A ≫ iY.hom at hj
  have hInv : B ≫ iY.inv = iX.inv ≫ A := by
    apply (cancel_mono iY.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← hj, Iso.inv_hom_id_assoc]
  let bX := groupBarIso b (GrpCat.of (P R))
  let bY := groupBarIso b (GrpCat.of (P S))
  let fE : GrpCat.of (P R) ⟶ GrpCat.of (P S) := GrpCat.ofHom (elementaryMap f)
  have hBar := groupBarIso_natural b hb fE
  change A ≫ bY.hom = bX.hom ≫ integralRestriction.map (homologyMap (elementaryMap f) 2) at hBar
  apply Multiplicative.toAdd.injective
  change bY.hom (iY.inv (cY ((plusCoverPiIso Y).symm (higherInduced 1 F a))).toAdd) =
    homologyMap (elementaryMap f) 2 (bX.hom (iX.inv (cX x).toAdd))
  rw [hπ, hc]
  change (B ≫ iY.inv ≫ bY.hom) (cX x).toAdd =
    (iX.inv ≫ bX.hom ≫ integralRestriction.map (homologyMap (elementaryMap f) 2)) (cX x).toAdd
  rw [← Category.assoc B, hInv, Category.assoc, hBar]

end DegreeTwo

set_option maxHeartbeats 2400000 in
/-- The natural degree-two comparison of the ring plus model with the
stable Steinberg kernel via integral group homology. -/
theorem steinbergDegreeTwo : SteinbergDegreeTwoSpec.steinbergDegreeTwo.{u} := by
  let h := KTheoryFoundations.Plus.ringPlusModel.{u,u}
  obtain ⟨o, c, hc, hc_nat⟩ := KTheoryFoundations.RelativeHurewicz.degreeTwoHurewicz.{u}
  obtain ⟨b, hb⟩ := KTheoryFoundations.SimplicialHomology.groupRealizationComparison.{u} 2
  let k := KTheoryFoundations.K₂.homologyEquiv.{u}
  let j (R : Type u) [Ring R] (X : PlusPair R) := elementaryLift h X
  let c' (R : Type u) [Ring R] (X : PlusPair R) :=
    @c X.universalPlus.space (plusCoverCW X) X.universalPlus.simplyConnected X.universalPlus.point
  let e (R : Type u) [Ring R] (X : PlusPair R) :=
    plusBarIso X (j R X) (c' R X) (groupBarIso b (GrpCat.of (P R)))
  let s (R : Type u) [Ring R] (X : PlusPair R) := (e R X).trans (k R).symm
  refine ⟨h.1, KTheoryFoundations.Plus.ringNaturality.{u}, o, b, k,
    fun R _ X => (j R X).map, c', e, s, hb, ?_, ?_, ?_, ?_⟩
  · intro R _ g g' comm a d ha hd
    exact KTheoryFoundations.K₂.homologyEquiv_symm_commuting comm a d ha hd
  · intro R S _ _ f a
    exact KTheoryFoundations.K₂.homologyEquiv_natural f a
  · intro R _ X
    refine ⟨(j R X).comparison, pullbackLift_homologyIso h X, (j R X).homologyIso, ?_, ?_, ?_⟩
    · exact @hc X.universalPlus.space (plusCoverCW X) X.universalPlus.simplyConnected
        X.universalPlus.point
    · intro a
      rw [← plusCoverPiIso_apply]
      change _ = (multiplicativeHomologyIso ((liftH₂Iso (j R X)).symm ≪≫
        groupBarIso b (GrpCat.of (P R))) (c' R X ((plusCoverPiIso X).symm (plusCoverPiIso X a)))).toAdd
      rw [MulEquiv.symm_apply_apply]
      rfl
    · ext a
      exact (k R).apply_symm_apply (e R X a)
  · intro R S _ _ f X Y F hF a
    obtain ⟨L, hL⟩ := liftPlusMap X Y F
    have hn : e S Y (higherInduced 1 F a) =
        Multiplicative.ofAdd (homologyMap (elementaryMap f) 2 (e R X a).toAdd) :=
      plusBarIso_natural X Y (j R X) (j S Y) (c' R X) (c' S Y) b hb f F hF L hL
        (@hc_nat X.universalPlus.space Y.universalPlus.space (plusCoverCW X) (plusCoverCW Y)
          X.universalPlus.simplyConnected Y.universalPlus.simplyConnected _ _ L) a
    refine ⟨hn, (k S).injective ?_⟩
    change k S ((k S).symm (e S Y (higherInduced 1 F a))) = k S (k₂Map f ((k R).symm (e R X a)))
    rw [MulEquiv.apply_symm_apply, KTheoryFoundations.K₂.homologyEquiv_natural]
    change _ = Multiplicative.ofAdd (homologyMap (elementaryMap f) 2
      (k R ((k R).symm (e R X a))).toAdd)
    rw [MulEquiv.apply_symm_apply]
    exact hn

end KTheoryFoundations.Plus

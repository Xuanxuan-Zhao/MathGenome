import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HChangeStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HStageKernel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u v
open P202.Cellular P202Specs.Topology P202.Topology Function CategoryTheory
namespace JointTopology.Homotopy.HChangeStep
open HUniversal.Spec HTrunc.Spec HPi.Spec HStageKernel.Spec HCG.Spec C3_6.Spec HLocalData.Spec
open HCG (forgetK)
open C1_4.Spec HStageKernel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E X Y Z U V A D : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V]
  [AddCommGroup A] [AddCommGroup D] {e : E} {x : X} {y : Y} {z : Z}
  {a : U} {d : V} {r : ℕ}

lemma simplePi [SimplyConnectedSpace X] (x : X) : Subsingleton (positivePi 0 X x) :=
  (higherPiOneEquiv x).injective.subsingleton

lemma simpleOfPi [PathConnectedSpace X] (x : X) (h : Subsingleton (positivePi 0 X x)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun y γ => ?_⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined x y
  obtain ⟨w,_⟩ := (C1_3.existence.1 X x y p 0).1
  have s : Subsingleton (Pi1 X y) := ((higherPiOneEquiv y).surjective.comp w.surjective).subsingleton
  exact Quotient.eq.mp (congrArg pathClass (s.elim (loopClass γ) (loopClass (Path.refl y))))

theorem start : Spec.start.{u,v} := by
  intro X _ _ _ x hx
  obtain ⟨P,q,h⟩ := HTrunc.tower X x hx 1 (.inr ⟨rfl,simplePi x⟩)
  refine ⟨P,q,h,?_⟩
  intro B _ n
  change IsIso ((Chains.singularHomologyFunctor_value B B n).map (𝟙 (TopCat.of (P 1).space)))
  infer_instance

lemma weakBij (p : PointedMap X Y x y) (h : weakEquivalence p.map) (i : ℕ) :
    Bijective (induced i p) := by
  rcases p with ⟨p,rfl⟩
  exact h.2 i x

def down (k : PointedMap X U x a) : PointedMap _ _ (origin k) x :=
  ⟨HFiberWeak.src k.map a,rfl⟩

def incLoop (k : PointedMap X U x a) : PointedMap _ _ (zeroLoop k) (origin k) :=
  ⟨⟨fun t => (forgetK t).val,continuous_subtype_val.comp HCGMaps.forgetContinuous⟩,rfl⟩

lemma groups [Generated X] [Generated U] [PathConnectedSpace X]
    (k : PointedMap X U x a) (hi : Truncated x (r+1))
    (van : ∀ i, i ≠ r+2 → Subsingleton (positivePi i U a)) :
    PathConnectedSpace (Total k) ∧ Truncated (origin k) (r+2) ∧
    (∀ i, i < r+1 → Bijective (induced i (down k))) ∧
    Bijective (induced (r+1) (incLoop k)) := by
  let p := (down k).map
  let b := origin k
  let t := C1_8.Spec.pt p b
  obtain ⟨L,_,_,_,_,_,hd,hi',hk,hl,hm,hn⟩ :=
    C1_8.sequence p (HKClass.serre (sourceLifts k)) b
  obtain ⟨hu,wu⟩ := HCGMaps.weak (C1_8.Spec.F p b)
  let u : PointedMap _ _ (zeroLoop k) t := ⟨⟨forgetK,hu⟩,rfl⟩
  have pc := connectedLoops k (van 0 (by omega))
  let : PathConnectedSpace (HCG.K ↥(C1_8.Spec.F p b)) := pc
  have pc' : Subsingleton (ZerothHomotopy (C1_8.Spec.F p b)) := wu.1.surjective.subsingleton
  have small (i) (h : i ≠ r+1) : Subsingleton (positivePi i (C1_8.Spec.F p b) t) := by
    obtain ⟨w,_⟩ := shift a i
    have := van (i+1) (by omega)
    have : Subsingleton (positivePi i (Loops k) (zeroLoop k)) :=
      (w.symm.injective.comp (readBij k i).injective).subsingleton
    exact (weakBij u wu i).surjective.subsingleton
  have inj (i) (h : i ≠ r+1) : Injective (induced i (down k)) := by
    apply (injective_iff_map_eq_one _).mpr
    intro v hv
    obtain ⟨w,rfl⟩ := (hi' i v).mpr hv
    rw [(small i h).elim w 1,map_one]
  refine ⟨pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk b⟩,?_⟩,?_,?_,?_⟩
  · have all (v : ZerothHomotopy (Total k)) : v = ZerothHomotopy.mk b := by
      obtain ⟨w,rfl⟩ := (hn v).mpr (Subsingleton.elim _ _)
      rw [pc'.elim w (ZerothHomotopy.mk t)]
      rfl
    exact ⟨fun v w => (all v).trans (all w).symm⟩
  · intro i h
    have := hi i (by omega)
    exact (inj i (by omega)).subsingleton
  · intro i h
    refine ⟨inj i (by omega),?_⟩
    cases i with
    | zero => exact fun v => (hl v).mpr (pc'.elim _ _)
    | succ i =>
      intro v
      exact (hk i v).mpr ((small i (by omega)).elim _ _)
  · change Bijective (higherInduced (r+1) ((incl t).comp u))
    rw [higherInduced_comp,MonoidHom.coe_comp]
    refine Bijective.comp ⟨?_,fun v => (hi' _ v).mpr ((hi _ (by omega)).elim _ _)⟩
      (weakBij u wu _)
    apply (injective_iff_map_eq_one _).mpr
    intro v hv
    obtain ⟨w,rfl⟩ := (hd _ v).mpr hv
    exact (hk _ w).mp ⟨1,(hi (r+2) (by omega)).elim _ _⟩

open private C2_2.vertices C2_2.start from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
open private preserves from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill

lemma approximation [Generated X] [PathConnectedSpace X] (x : X) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CWStructure W)
      (w : W) (p : PointedMap W X w x), w ∈ skeleton W 0 ∧
      PathConnectedSpace W ∧ weakEquivalence p.map := by
  let T := PUnit.{u+1}
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨cw,sk⟩ := C2_2.vertices T
  let a : T := PUnit.unit
  let f := ContinuousMap.const T x
  have bij : Bijective (fun t => ZerothHomotopy.mk (f t)) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨a,Subsingleton.elim _ _⟩⟩
  obtain ⟨W,t,c,i,g,sub,_,ext,w⟩ := C2_2.relative T X f 1 le_rfl
    (C2_2.start f bij 1 (.inl rfl))
  refine ⟨W,t,c,i a,⟨g,DFunLike.congr_fun ext a⟩,?_,
    pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk (i a)⟩,w.1.injective.subsingleton⟩,w⟩
  have ha : a ∈ skeletonLT T 1 := by
    rw [← skeletonIndexing 0]
    exact sk.ge (Set.mem_univ a)
  have hv := preserves sub 1 ha
  rwa [← skeletonIndexing 0] at hv

lemma liftBased [CWStructure E] (he : e ∈ skeleton E 0)
    (p : PointedMap Z X z x) (hp : weakEquivalence p.map) (t : PointedMap E X e x) :
    ∃ F : PointedMap E Z e z, (p.comp F).map.HomotopicRel t.map {e} := by
  obtain ⟨S,hS⟩ := CellularApproximation.exists_vertexSubcomplex _ he
  have pt (b : S) : b.val = e := hS.le b.property
  obtain ⟨v,hv,H⟩ := HWeakLift.lift p.map hp E S t.map
    (ContinuousMap.const S z) (fun b => p.point.trans
      (t.point.symm.trans (congrArg t.map (pt b).symm)))
  rw [hS] at H
  exact ⟨⟨v,hv ⟨e,by rw [hS]; exact Set.mem_singleton _⟩⟩,H.symm⟩

lemma liftHomology (B : Type v) [CommRing B] [Generated E] [Generated X]
    [Generated Y] [Generated Z] (i : PointedMap E X e x) (wi : weakEquivalence i.map)
    (t : PointedMap X Y x y) (ht : HWeakStage.Spec.equivalence B (TopCat.ofHom t.map))
    (p : PointedMap Z Y z y) (wp : weakEquivalence p.map) (F : PointedMap E Z e z)
    (H : (p.comp F).map.HomotopicRel (t.comp i).map {e}) :
    HWeakStage.Spec.equivalence B (TopCat.ofHom F.map) := by
  obtain ⟨H⟩ := H
  intro n
  let G := P202Specs.SingularChains.homologyFunctor B B n
  have a : IsIso (G.map (TopCat.ofHom i.map)) := weakIso B i.map wi n
  have b : IsIso (G.map (TopCat.ofHom p.map)) := weakIso B p.map wp n
  have c : IsIso (G.map (TopCat.ofHom t.map)) := ht n
  have h : TopCat.Homotopy (TopCat.ofHom F.map ≫ TopCat.ofHom p.map)
      (TopCat.ofHom i.map ≫ TopCat.ofHom t.map) := H.toHomotopy
  have eq := (P202.PrismHomotopy.homology B B h n).1
  change G.map _ = G.map _ at eq
  rw [Functor.map_comp,Functor.map_comp] at eq
  have : IsIso (G.map (TopCat.ofHom F.map) ≫ G.map (TopCat.ofHom p.map)) := by
    rw [eq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (G.map (TopCat.ofHom p.map))

/-- Changing the source label absorbs the automorphism between the
chosen identification and the one obtained by path adjunction. -/
def relabel (φ : A →+ D) (s : Multiplicative A ≃* Multiplicative A) : A →+ D where
  toFun a := φ (s (Multiplicative.ofAdd a)).toAdd
  map_zero' := by simp
  map_add' := by simp

lemma emRelabel (B : Type v) [CommRing B] (φ : A →+ D)
    (hem : HStageData.Spec.emComparison B r φ)
    (s : Multiplicative A ≃* Multiplicative A) :
    HStageData.Spec.emComparison B r (relabel φ s) := by
  intro U V _ _ _ _ M N f hf
  exact hem { M with label := M.label.trans s } N f hf

lemma presentation [CWStructure E] [CWStructure X] [SimplyConnectedSpace E]
    [SimplyConnectedSpace X] (q : C(E,X)) (e : E) (he : e ∈ skeleton E 0)
    (hc : Cellular q) (top : Truncated e (r+2)) (hi : Truncated (q e) (r+1))
    (lo : ∀ i, i < r+1 → Bijective (induced i (⟨q,rfl⟩ : PointedMap _ _ e (q e))))
    (L : positivePi (r+1) E e ≃* Multiplicative A) :
    ∃ (U : Type u) (_ : TopologicalSpace U) (_ : CWStructure U)
      (M : Model A (r+2) U) (h : Hure.{u}) (c : cohom A (r+2) M.point)
      (k : PointedMap X U (q e) M.point) (i : PointedMap E _ e (origin k)),
      normalized h ∧ realizes h M c ∧ represents c ∧ weakEquivalence i.map ∧
      ∀ z, proj k (i.map z) = q z := by
  let := C1_6.cwGenerated E
  let := C1_6.cwGenerated X
  let Q : basedMap e (q e) := ⟨q,rfl⟩
  have low := fun i (h : i+1 ≤ r+1) => lo i (by omega)
  have bij := HKClass.fiberBij q e (r+1) (hi _ (by omega)) (hi _ (by omega))
  let l := (MulEquiv.ofBijective _ bij).trans L
  have build := HKClass.build C3_6.representability q e he (hc 0 he) hc (simplePi e) low hi l
  obtain ⟨U,t,cw,M,h,c,κ,k,i,hn,hr,rep,_,overQ,compat,wi⟩ :=
    C3_12.principalOfClass q e low hi top l build
  have point : i e = origin k := by
    obtain ⟨b,_⟩ := cubeClass_surjective (1 : positivePi (r+1) _ (HKClass.Spec.o Q))
    obtain ⟨_,w,_,_,hw⟩ := compat b
    have hz : (0 : UnitCube (r+2)) ∈ CubeBoundary (r+2) := ⟨0,.inl rfl⟩
    have eq := hw 0
    rw [b.property _ hz] at eq
    apply forgetK.injective
    apply Subtype.ext
    exact eq.symm.trans (w.property.1 _ (.inl hz))
  exact ⟨U,t,cw,M,h,c,k,⟨i,point⟩,hn,hr,rep,wi,overQ⟩

lemma labelsEqual (k : PointedMap X U x a)
    (L : positivePi (r+2) U a ≃* Multiplicative A)
    {l l'} (h : labelled k L l) (h' : labelled k L l') : l = l' := by
  ext z
  obtain ⟨b,rfl⟩ := cubeClass_surjective z
  obtain ⟨c,hc,eq⟩ := h b
  exact eq.symm.trans (labelFormula k L h' b c hc)

lemma readComparison (k : PointedMap X U x a) (j : PointedMap Y V y d)
    (i : PointedMap E _ e (origin k)) (wi : weakEquivalence i.map)
    (T : PointedMap _ _ (origin k) (origin j))
    (t : PointedMap _ _ (zeroLoop k) (zeroLoop j))
    (ht : ∀ b, (forgetK (t.map b)).val = T.map (forgetK b).val)
    (p : PointedMap Z _ z (origin j)) (wp : weakEquivalence p.map)
    (F : PointedMap E Z e z) (H : (p.comp F).map.HomotopicRel (T.comp i).map {e})
    (bk : Bijective (induced (r+1) (incLoop k)))
    (bj : Bijective (induced (r+1) (incLoop j)))
    (L : positivePi (r+1) E e ≃* Multiplicative A)
    (m : positivePi (r+1) _ (zeroLoop j) ≃* Multiplicative D)
    (φ : A →+ D)
    (h : ∀ b, (m (induced (r+1) t b)).toAdd =
      φ (L ((MulEquiv.ofBijective _ (weakBij i wi (r+1))).symm (induced (r+1) (incLoop k) b))).toAdd) :
    ∃ M : positivePi (r+1) Z z ≃* Multiplicative D,
      ∀ b, (M (induced (r+1) F b)).toAdd = φ (L b).toAdd := by
  let J := MulEquiv.ofBijective _ bj
  let I := MulEquiv.ofBijective _ (weakBij i wi (r+1))
  refine ⟨((MulEquiv.ofBijective _ (weakBij p wp (r+1))).trans J.symm).trans m,fun b => ?_⟩
  obtain ⟨c,hc⟩ := bk.surjective (I b)
  have square : (incLoop j).comp t = T.comp (incLoop k) := by
    unfold PointedMap.comp
    congr 1
    exact ContinuousMap.ext ht
  have eq := C1_1.maps.{u,u,u}.2.2 (r+1) _ _ _ _ (p.comp F) (T.comp i) H
  have ee : induced (r+1) p (induced (r+1) F b) = J (induced (r+1) t c) := by
    change higherInduced (r+1) p (higherInduced (r+1) F b) = higherInduced (r+1) (incLoop j) (higherInduced (r+1) t c)
    rw [← MonoidHom.comp_apply,← MonoidHom.comp_apply (higherInduced (r+1) (incLoop j)),← higherInduced_comp,← higherInduced_comp]
    rw [eq,square,higherInduced_comp,higherInduced_comp,MonoidHom.comp_apply,MonoidHom.comp_apply]
    exact congrArg (induced (r+1) T) hc.symm
  change (m (J.symm (induced (r+1) p (induced (r+1) F b)))).toAdd = _
  rw [ee,J.symm_apply_apply,h,hc]
  change φ (L (I.symm (I b))).toAdd = _
  rw [I.symm_apply_apply]

theorem step : Spec.step.{u,v} := by
  intro B _ r A D _ _ φ hem hd E X Y _ _ _ _ _ _ _ _ _ q e y he hy hc top hi high lo L f hf
  obtain ⟨U,tu,cu,M,h,c,k,i,hn,hr,rep,wi,overQ⟩ := presentation q e he hc top hi lo L
  let := C1_6.cwGenerated E
  let := C1_6.cwGenerated X
  let := C1_6.cwGenerated Y
  let := C1_6.cwGenerated U
  obtain ⟨_,_,_,bk⟩ := groups k hi M.vanishes
  obtain ⟨l,hl⟩ := loopLabel k M.label
  let I := MulEquiv.ofBijective _ (weakBij i wi (r+1))
  let K := MulEquiv.ofBijective _ bk
  let s := ((l.symm.trans K).trans I.symm).trans L
  obtain ⟨_,_,_,V,tv,cv,N,_,_,j,_,_,_,_,_,T,t,l',m,hT,_,_,ht,hl',_,map,_,_,iso⟩ :=
    stageKernel B r (relabel φ s) (emRelabel B φ hem s) hd (hc 0 he) hy f hf M h c hn hr rep k
  have label : ∀ b, (m (induced (r+1) t b)).toAdd =
      φ (L (I.symm (induced (r+1) (incLoop k) b))).toAdd := by
    intro b
    rw [map,← labelsEqual k M.label hl hl']
    change φ (L (I.symm (K (l.symm (l b))))).toAdd = _
    rw [l.symm_apply_apply]
    rfl
  let := C1_6.cwGenerated V
  obtain ⟨pc,tr,low,bj⟩ := groups j high N.vanishes
  obtain ⟨Z,tz,cz,z,p,hz,paths,wp⟩ := approximation (origin j)
  let := C1_6.cwGenerated Z
  obtain ⟨F,H⟩ := liftBased he p wp (T.comp i)
  obtain ⟨R,hR⟩ := readComparison k j i wi T t ht p wp F H bk bj L m φ label
  let g := (down j).comp p
  have bg (n) (hn : n < r+1) : Bijective (induced n g) := by
    change Bijective (higherInduced n ((down j).comp p))
    rw [higherInduced_comp,MonoidHom.coe_comp]
    exact (low n hn).comp (weakBij p wp n)
  have sy := simplePi y
  refine ⟨V,tv,cv,N,j,Z,tz,cz,z,p,g,F,R,hz,
    simpleOfPi z (bg 0 (by omega)).injective.subsingleton,?_,wp,fun _ => rfl,bg,
    liftHomology B i wi T iso p wp F H,?_,hR⟩
  · intro n hn
    have := tr n hn
    exact (weakBij p wp n).injective.subsingleton
  · have eq : (down j).map.comp (T.comp i).map = f.map.comp q := by
      apply ContinuousMap.ext
      intro b
      exact (hT (i.map b)).trans (congrArg f.map (overQ b))
    rw [← eq]
    exact H.comp_continuousMap (down j).map

end JointTopology.Homotopy.HChangeStep

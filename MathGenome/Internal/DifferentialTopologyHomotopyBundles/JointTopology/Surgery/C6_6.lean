import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SHandleBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBeltCount
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.Incidence
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple
open private JointTopology.LayerRetract.compactCut from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract
open P202Specs.SingularChains

open private gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
lemma zgen {V : Type} [AddCommGroup V] [Module ℤ V] {v : V} (hv : IsGenerator ℤ v) :
    Function.Bijective (fun r : ℤ => r • v) := by
  unfold IsGenerator at hv
  have he (R : Type) [CommRing R] [Module R V] :
      (fun r : ℤ => (r : R) • v) = (fun r : ℤ => r • v) :=
    funext fun r => Int.cast_smul_eq_zsmul R r v
  rw [← he ℤ]
  simpa only [Int.cast_id] using hv


lemma signedOfGenerator {k : ℕ} {X : Type} [TopologicalSpace X] [T1Space X]
    {x : X} (a : Chart k x) {v : LocalGroup ℤ X x k} (hv : IsGenerator ℤ v) :
    ∃ s, Signed ℤ a s v := by
  obtain ⟨u,⟨⟨z,hz,ez⟩,hu⟩,_⟩ := LocalDegree.generator ℤ k X x a 1
  obtain ⟨r,hr⟩ := (zgen hu).2 v
  obtain ⟨t,ht⟩ := (zgen hv).2 u
  change r • u = v at hr
  change t • v = u at ht
  have rt : t*r = 1 := (zgen hu).1 (by
    change (t*r) • u = (1 : ℤ) • u
    rw [mul_smul,hr,ht,one_smul])
  let s : ℤˣ := ⟨r,t,(mul_comm _ _).trans rt,rt⟩
  refine ⟨s,r • z,?_,?_⟩
  · rw [map_zsmul,DLinearSign.oriented_eq ℤ _ _ hz,Units.val_one,one_smul]
    exact DLinearSign.oriented ℤ _ s
  · rw [map_zsmul,ez]
    exact hr

lemma pushAbsolute {X : Type} [TopologicalSpace X] {Q : Pair.{0}}
    (c : supportedPair X univ ⟶ Q) (k : ℕ) (v : homology ℤ ℤ (TopCat.of X) k) :
    pushH k c (absoluteToSupported ℤ X k v) =
      homologyMap (HandleBoundary.K.map c.map ≫ projection HandleBoundary.K Q) k v := by
  change homologyMap (relativeMap HandleBoundary.K c) _
    (homologyMap (projection HandleBoundary.K _) _ v) = _
  rw [← ModuleCat.comp_apply,← homologyMap_comp,projection_map]

lemma boundaryGenerator {k : ℕ} (hk : 1 ≤ k)
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w)
    (x : Surface k) :
    IsGenerator ℤ (restrictPoint ℤ (mem_univ x) k
      (absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w))) := by
  let P := diskPair (k+1)
  letI : Nonempty P.space := ⟨⟨0,by simp⟩⟩
  letI : ContractibleSpace P.space := Singular.diskContractible _
  have hz (n : ℕ) (hn : 0 < n) : Limits.IsZero (homology ℤ ℤ P.space n) :=
    (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ P.space n hn).isZero_iff.mp
      (P202.PrismHomotopy.contractible ℤ ℤ P.space n)
  let δ := connecting e (↑(k+1 : ℕ)) k (by simp)
  haveI : IsIso δ := (shortExact_of_degreewise_shortExact _ e).isIso_δ
    (↑(k+1 : ℕ)) k (by simp) (hz _ (by omega)) (hz _ hk)
  let Q := localPair (Surface k) x
  let a := P202.SpheresDisks.diskBoundaryHomeomorph (k+1)
  let b : Q.sub ≃ₜ E k :=
    (a.subtype (fun y => (show y ≠ x ↔ a y ≠ a x from a.injective.ne_iff.symm))).trans
      (P202.AlexanderDuality.spherePuncturedHomeomorph k (a x))
  letI : Nonempty Q.sub := b.toEquiv.nonempty
  letI : ContractibleSpace Q.sub := b.contractibleSpace
  haveI := P202.AlexanderDuality.contractibleSubspace_projection_isIso ℤ Q k hk
  let c := pointMap (mem_univ x)
  change IsGenerator ℤ (pushH k c (absoluteToSupported ℤ (Surface k) k (δ w)))
  rw [pushAbsolute,show c.map = 𝟙 _ from rfl,HandleBoundary.K.map_id,Category.id_comp]
  exact (gen_iff ℤ _ _).mpr ((gen_iff ℤ δ w).mpr hw)

lemma extract {I G M N : Type} [Group G] [AddCommGroup M] [AddCommGroup N]
    [Module (MonoidAlgebra ℤ G) M] (b : Module.Basis I (MonoidAlgebra ℤ G) M)
    (r : M →+ N) (i : I) (g : G) (o : N)
    (h : ∀ j a, ( (j,a) = (i,g) → r (MonoidAlgebra.single a (1 : ℤ) • b j) = o) ∧
      ((j,a) ≠ (i,g) → r (MonoidAlgebra.single a (1 : ℤ) • b j) = 0))
    (x : M) : r x = (b.repr x i).coeff g • o := by
  classical
  suffices ∀ y, r (b.repr.symm y) = (y i).coeff g • o by
    simpa using this (b.repr x)
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add,map_add,hy,hz,Finsupp.add_apply,MonoidAlgebra.coeff_add,
      Finsupp.add_apply,add_smul]
  | single j v =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz =>
      rw [Finsupp.single_add,map_add,map_add,hy,hz,Finsupp.add_apply,
        MonoidAlgebra.coeff_add,Finsupp.add_apply,add_smul]
    | single a n =>
      have he : MonoidAlgebra.single a n = n • MonoidAlgebra.single a (1 : ℤ) := by
        rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
      rw [he,← Finsupp.smul_single,map_zsmul,map_zsmul,
        Module.Basis.repr_symm_apply, Finsupp.linearCombination_single]
      by_cases hj : j = i
      · subst j
        by_cases ha : a = g
        · subst a
          rw [(h i g).1 rfl]
          simp [MonoidAlgebra.coeff_smul]
        · rw [(h i a).2 (by simp [ha])]
          simp [MonoidAlgebra.coeff_smul,ha]
      · rw [(h j a).2 (by simp [hj])]
        simp [hj]

variable {B D : Type} [TopologicalSpace D] {p : D → B} {V A J : Set B} {k : ℕ}

def retract (p : D → B) (ha : A ⊆ J)
    {K : unitInterval × fullLift p V → fullLift p V}
    (hk : CoreData.Strong {x | p x.val ∈ J} K) :
    liftedPair p V A ⟶ liftedPair p J A :=
  ⟨TopCat.ofHom ⟨fun x => ⟨(K (1,x)).val,hk.2.2.1 x⟩,
    (continuous_subtype_val.comp (hk.1.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
    fun x hx => by
      change p (K (1,x)).val ∈ A
      rw [hk.2.2.2 1 x (ha hx)]
      exact hx⟩

def sphereMap (A : Set B) (u : diskPair (k+1) ⟶ liftedPair p (range id) V) :
    supportedPair (Surface k) univ ⟶ liftedPair p V A :=
  ⟨TopCat.ofHom ⟨fun x => ⟨(u.map x.val).val,u.mapsTo x.property⟩,
    (continuous_subtype_val.comp (u.map.hom.continuous.comp continuous_subtype_val)).subtype_mk _⟩,
   fun x hx => False.elim (hx (mem_univ x))⟩

lemma connectingDisk (sub : A ⊆ V)
    (h : DegreewiseShortExact (liftedSequence p (range id) sub))
    (u : diskPair (k+1) ⟶ liftedPair p (range id) V)
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) :
    ∃ e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))),
      (connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A V))
        (pushH (↑(k+1 : ℕ)) u w) =
      pushH k (sphereMap A u) (absoluteToSupported ℤ (Surface k) k
        (connecting e (↑(k+1 : ℕ)) k (by simp) w)) := by
  let sub' : stageSet p (range id) A ⊆ stageSet p (range id) V := fun _ hx => sub hx
  obtain ⟨e,he⟩ := HandleBoundary.attaching sub' h _ u
  refine ⟨e,?_⟩
  let i : ℤ := ↑(k+1 : ℕ)
  let f := forgetOuter p A V
  have eq := he i k (by simp [i])
  rw [pushAbsolute,ModuleCat.comp_apply]
  change pushH k f ((homologyMap (relativeMap HandleBoundary.K u) i ≫ connecting h i k _) w) = _
  rw [eq,ModuleCat.comp_apply]
  change homologyMap (relativeMap HandleBoundary.K f) _
    (homologyMap (HandleBoundary.K.map u.restrict ≫ projection HandleBoundary.K
      (subspacePair (stageSet p (range id) A) (stageSet p (range id) V))) k
      (connecting e i k (by simp [i]) w)) = _
  rw [← ModuleCat.comp_apply,← homologyMap_comp,Category.assoc,projection_map,
    ← Category.assoc,← HandleBoundary.K.map_comp]
  rfl

lemma upperBoundary {d : ℕ} {L M : Closed.{0} d} {C : Cobordism L M}
    (T : TwoLayer C k) {p : D → C.W.X} (m : {m // m ∈ blocks T.upper})
    (u : diskPair (k+1) ⟶ liftedPair p (range id) (range T.upper.old))
    (hu : ∀ x, p (u.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x)))
    (x : Surface k) :
    p (u.map x.val).val = T.upper.old (T.intermediate.outgoing.map
      (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))) := by
  have hm := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1
  rw [hu]
  symm
  apply ((hm.2.1 m.val m.property).2 _ _).mpr
  exact ⟨(⟨x.val.val,x.property⟩,⟨0,by simp⟩),rfl,rfl⟩

lemma sheetLabels [TopologicalSpace B] [T2Space B] [ConnectedSpace D]
    (hp : regularCover p) {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {q : ℕ} {j : Y → B} (hj : IsEmbedding j)
    {b : Handle k q → Y} (hb : IsEmbedding b)
    {l : Handle k q → D} (hl : Continuous l) (pl : p ∘ l = j ∘ b)
    {y : X → D} (hy : Continuous y) {a : X → Y} (py : ∀ x, p (y x) = j (a x))
    (f : X → E k) (hf : ∀ x r, a x = b r → f x = r.1.val) :
    let P := {x | a x ∈ b '' belt k q}
    ∀ α : ∀ x : P, Chart k x.val, (∀ x : P, BeltCount.transverse (α x) f) →
    P.Finite ∧ (∀ x : P, ∃! g : deckGroup p, y x.val ∈ (g.val ∘ l) '' belt k q) := by
  intro P
  have eq : P = (p ∘ y) ⁻¹' ((j ∘ b) '' belt k q) := by
    ext x
    change a x ∈ b '' belt k q ↔ p (y x) ∈ (j ∘ b) '' belt k q
    rw [py,show (j ∘ b) '' belt k q = j '' (b '' belt k q) from
      (image_image j b _).symm,hj.injective.mem_set_image]
  rw [eq]
  intro α hα
  have h := BeltCount.sheets hp (hj.comp hb) l hl pl y hy f
    (fun x r e => hf x r (hj.injective ((py x).symm.trans e))) α hα
  exact ⟨h.1,h.2.1⟩

lemma surfaceCompact (k : ℕ) : CompactSpace (Surface k) := by
  let a := P202.SpheresDisks.diskBoundaryHomeomorph (k+1)
  letI : CompactSpace (P202.Cellular.Sphere (k+1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact a.symm.compactSpace


/-- Both presentations of the bottom subspace in the triple agree. -/
lemma bottom {d : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k) :
    (T.upper.old ∘ T.lower.afterStrip) '' range T.lower.beforeStrip =
      T.upper.old '' range T.lower.old := by
  unfold HandleLayer.old
  rw [range_comp T.lower.afterStrip T.lower.beforeStrip,image_image]
  rfl

lemma pushTwice {P Q R : Pair.{0}} {n : ℤ} (f : P ⟶ Q) (g : Q ⟶ R) (x : H P n) :
    pushH n g (pushH n f x) = pushH n (f ≫ g) x := by
  unfold pushH
  rw [CategoryTheory.Functor.map_comp]
  rfl

set_option maxHeartbeats 2000000 in
theorem matrixEntries : entries := by
  classical
  intro d k L M C T hk D _ _ p hp q j V A Q I S h δ l hl o ho
  letI : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  letI := surfaceCompact k
  letI : T2Space (Surface k) := (P202.SpheresDisks.diskBoundaryHomeomorph (k+1)).symm.t2Space
  have hu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  have hc := JointTopology.LayerRetract.compactCut T.lower.handles T.initial.compact
  obtain ⟨hm,_,H0,_,hmot,_⟩ := LayerRetract.batchMotion T.lower.handles
  obtain ⟨hs,_,hs'⟩ := LayerRetract.stripMotion T.lower.extension (.inl hc)
  obtain ⟨H1,h1⟩ := hs' _ ⟨H0,hmot⟩
  have calcL := OneLayer.calculate hp hm hs.isEmbedding hu (H0 := H1) h1
  obtain ⟨z,c,hz,hc',m,hact,b,hb,htrans⟩ := (calcL.2.2 l hl).2 o ho
  letI := m
  refine ⟨z,c,hz,hc',m,hact,b,hb,?_⟩
  intro u w hw a ha
  have sub : A ⊆ V := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨T.lower.afterStrip x,rfl⟩
  obtain ⟨e,he⟩ := connectingDisk sub h u w
  obtain ⟨hj,K,hK,top,vertical⟩ := Cocore.verticalCollar hp T.lower.extension (.inl hc) hu
  have hJ : A ⊆ range j := image_subset_range _ _
  have hk' : CoreData.Strong {x | p x.val ∈ range j} K := by
    rw [show range j = T.upper.old '' range T.lower.afterStrip from (range_comp _ _)]
    exact hK
  refine ⟨e,K,hk',?_,?_⟩
  · intro x t
    have levelOne {d : ℕ} {M : Closed.{0} d} {X Y : Body (d+1)}
        {F : Face X M} {G : Face Y M} {s} (ex : Extension F G s) (a : M.X) :
        Cocore.level ex a 1 = G.map a := by
      cases ex with
      | skip => rfl
      | strip _ _ _ top => exact top a
    have path := vertical (a x) 1 ⟨(u.map x.val).val,u.mapsTo x.property⟩
      (by rw [levelOne]; exact ha x) t
    rw [one_mul] at path
    exact path
  intro y
  have py (x : Surface k) : p (y x) = j (T.lower.outgoing.map (a x)) :=
    top (a x) _ (ha x)
  refine ⟨py,?_⟩
  intro v i S' P
  constructor
  · intro a₀ r X R hX hR emb smooth trans
    obtain ⟨f,hf,charts⟩ := BeltCount.geometric T.lower.handles i.val i.property
      X R a hX hR emb smooth trans
    choose α hα using fun x : P => charts x.val x.property
    exact ⟨f,hf,α,hα⟩
  intro f hf α hα
  let r := retract p hJ hk'
  let t := sphereMap A u ≫ r
  have cy : Continuous y := by
    change Continuous (fun x : Surface k => (t.map x).val)
    exact continuous_subtype_val.comp t.map.hom.continuous
  have hi := (hm.2.1 i.val i.property).1.isEmbedding
  obtain ⟨fin,uniq⟩ := sheetLabels hp hj hi (hl i).1 (hl i).2 cy py f hf α hα
  refine ⟨fin,uniq,?_⟩
  intro g U
  let B := g.val ∘ l i
  have down (x : Surface k) (r' : Handle k q) (eq : y x = B r') :
      T.lower.outgoing.map (a x) = i.val.2 r' :=
    hj.injective (((py x).symm.trans (congrArg p eq)).trans
      ((g.property _).trans (congrFun (hl i).2 r')))
  have inc : U ⊆ P := by
    rintro x ⟨w,hw,ew⟩
    exact ⟨w,hw,(down x w ew.symm).symm⟩
  let β := fun x : U => α ⟨x.val,inc x.property⟩
  choose s hsign using fun x : U =>
    signedOfGenerator (β x) (boundaryGenerator hk e w hw x.val)
  obtain ⟨σ,hσ⟩ := signedOfGenerator (BeltCount.standard k) (ho i)
  have emb : IsClosedEmbedding B :=
    ((LayerLift.copies hp (hj.comp hi)).2 _ (hl i).1 (hl i).2).2.1 g
  obtain ⟨op,r₀,u₀,hr,hu₀,iso,eval⟩ :=
    Cocore.readout hp hk T.lower.handles hj l hl (i,g)
  letI := iso
  let read := pushH k r₀ ≫ inv (pushH k u₀) ≫ pushH k (Cocore.normal k q)
  have faceCond (x : Surface k) (w : Handle k q) (hw : w ∈ cocore k q)
      (eq : y x = B w) : w ∈ belt k q :=
    BeltCount.face T.lower.handles _ i.property w hw ⟨a x,down x w eq⟩
  obtain ⟨fin',R,hR,eq⟩ := BeltCount.count (p := p) (V := range j) (A := A)
    B emb op r₀ u₀ hr hu₀ iso t faceCond f (fun x w h => hf x w (down x w h))
    β (fun x => hα ⟨_,inc x.property⟩) v (o i) s σ hsign hσ
  refine ⟨fin',s,σ,R,hσ,inc,fun x => ⟨hsign x,hR x⟩,?_⟩
  let readFull := pushH k r ≫ read
  have values (j' : I) (g' : deckGroup p) :
      ((j',g') = (i,g) → readFull (MonoidAlgebra.single g' (1 : ℤ) • b j') = o i) ∧
      ((j',g') ≠ (i,g) → readFull (MonoidAlgebra.single g' (1 : ℤ) • b j') = 0) := by
    let c' := c j' ≫ (pairAction p V A g').asHom
    have ec (x : disk k) : (((c' ≫ r).map x).val) =
        g'.val (l j' (axis k q (OneLayer.coord k x))) := by
      change (K (1,c'.map x)).val = _
      have ec' : (c'.map x).val = g'.val (l j' (axis k q (OneLayer.coord k x))) :=
        congrArg g'.val (hc' j' x)
      rw [hk'.2.2.2 1 _ (show p (c'.map x).val ∈ range j from by
        rw [ec',g'.property]
        exact ⟨_,(congrFun (hl j').2 _).symm⟩)]
      exact ec'
    have hv := eval (j',g') (c' ≫ r) ec (z j')
    rw [htrans]
    change ((j',g') = (i,g) → read (pushH k r (pushH k c' (z j'))) = _) ∧
      ((j',g') ≠ (i,g) → read (pushH k r (pushH k c' (z j'))) = _)
    rw [pushTwice]
    refine ⟨fun h => (hv.1 h).trans ?_,hv.2⟩
    rw [(hz j').2,show j' = i from congrArg Prod.fst h]
  apply (zgen (ho i)).1
  refine (extract b readFull.hom.toAddMonoidHom i g (o i) values _).symm.trans ?_
  change read (pushH k r (δ (pushH _ u w))) = _
  rw [show δ (pushH _ u w) = pushH k (sphereMap A u) v from he,pushTwice]
  exact eq

theorem intersectionMatrix : statement := by
  refine ⟨HandleBoundary.compute,?_,matrixEntries⟩
  intro d k L M C T D _ p m u hu x
  exact upperBoundary T m u hu x
end JointTopology.Incidence

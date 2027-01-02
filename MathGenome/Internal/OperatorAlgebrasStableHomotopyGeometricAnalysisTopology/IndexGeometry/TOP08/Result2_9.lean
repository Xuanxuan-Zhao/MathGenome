import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitCoverData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.Handles
open JointTopology CategoryTheory HomologicalComplex Topology Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation
open private JointTopology.UnitCoverData.localContractions JointTopology.UnitCoverData.semi from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SUnitCoverData
open private JointTopology.LayerRetract.compactCut from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract

theorem covers : HandleSpec.covers := by
  intro d W h x
  let := JointTopology.UnitCoverData.localContractions W
  let : PathConnectedSpace W.X := pathConnectedSpace_iff_connectedSpace.mpr h
  have hs := JointTopology.UnitCoverData.semi (X := W.X)
  exact ⟨(JointTopology.Homotopy.HCover.universalCover.{0,0} W.X hs x).2.1,
    JointTopology.Surgery.SDeckAction.universalDeck hs x⟩

theorem layers : HandleSpec.layers := by
  intro B D _ _ _ _ p hp d k q L M W Y F G P hc j hj I A Z X
  obtain ⟨hm,_,H,hH⟩ := LayerRetract.layerMotion P (.inl hc)
  obtain ⟨_,K,_,_,hk,_,he⟩ := LayerLift.motion hp hj hH
  exact ⟨⟨K,hk,fun t x y g => he g t x y⟩,OneLayer.liftedDisks hp hm hj⟩

theorem extremes : HandleSpec.extremes := by
  intro n
  constructor
  · apply Set.eq_empty_of_forall_notMem
    intro x _
    have h := x.1.property
    simp [Subsingleton.elim x.1.val 0] at h
  · apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h : ‖x.2.val‖ = 1 := hx.2
    simp [Subsingleton.elim x.2.val 0] at h

theorem orientationUnit {X : Type} [AddCommGroup X] [Module ℤ X]
    {z w : X} (hz : IsGenerator ℤ z) (hw : IsGenerator ℤ w) :
    ∃ s : ℤˣ, w = s.val • z := by
  obtain ⟨r,hr⟩ := (Incidence.zgen hz).2 w
  obtain ⟨t,ht⟩ := (Incidence.zgen hw).2 z
  change r • z = w at hr
  change t • w = z at ht
  have h : t * r = 1 := (Incidence.zgen hz).1 (by
    change (t*r) • z = (1 : ℤ) • z
    rw [mul_smul,hr,ht,one_smul])
  exact ⟨⟨r,t,(mul_comm _ _).trans h,h⟩,hr.symm⟩

theorem changeBasis : HandleSpec.change := by
  intro B D _ _ _ _ p hp k q b hb l l' cl hl cl' hl' V A c c' hc hc' z z' hz hz'
  obtain ⟨g,hg,_⟩ := ((LayerLift.copies hp hb).2 l cl hl).1 l' cl' hl'
  obtain ⟨s,hs⟩ := orientationUnit hz hz'
  refine ⟨g,s,hg,hs,?_,?_⟩
  · refine ⟨⟨_,MonoidAlgebra.single g⁻¹ (s⁻¹).val,?_,?_⟩,rfl⟩ <;>
      simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  have e : c' = c ≫ (pairAction p V A g).asHom := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact (hc' x).trans ((congrFun hg _).symm.trans (congrArg g.val (hc x).symm))
  rw [e,hs,map_zsmul]
  have hact : pushH k (c ≫ (pairAction p V A g).asHom) z =
      (rep (action p (MonoidHom.id _) V A) k g) (pushH k c z) := by
    unfold pushH
    rw [CategoryTheory.Functor.map_comp]
    rfl
  rw [hact]
  rcases Int.units_eq_one_or s with rfl|rfl
  · rw [Units.val_one,one_smul,Representation.asAlgebraHom_single_one]
  · rw [Units.val_neg,Units.val_one,neg_one_zsmul,MonoidAlgebra.single_neg,map_neg,
        Representation.asAlgebraHom_single_one]
    rfl

open JointTopology.Surgery.SDeckHomology in
/-- The two relative groups and the one differential use the same cover.
The flattening after the triple boundary commutes with the left deck action. -/
theorem stages : HandleSpec.stages := by
  intro d k L M C T D _ _ p hp j V A S
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  have hu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  have hc := JointTopology.LayerRetract.compactCut T.lower.handles T.initial.compact
  obtain ⟨hm,_,H0,_,hmot,_⟩ := LayerRetract.batchMotion T.lower.handles
  obtain ⟨hs,_,hs'⟩ := LayerRetract.stripMotion T.lower.extension (.inl hc)
  obtain ⟨H1,h1⟩ := hs' _ ⟨H0,hmot⟩
  refine ⟨OneLayer.calculate hp hm hs.isEmbedding hu (H0 := H1) h1,
    OneLayer.diskCell hp T.upper (.inl T.intermediate.compact) IsEmbedding.id,?_⟩
  have sub : A ⊆ V := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  let ρ := MonoidHom.id (deckGroup p)
  obtain ⟨h,_,_,_,_,_,δ⟩ := (deckTriple p ρ (range id) A V sub).2
  refine ⟨h,?_⟩
  have lin : actsLinearly (lowerAction p ρ (range id) A V) (action p ρ V A)
      k k (pushH k (forgetOuter p A V)) := by
    apply linear_of_commutes
    intro g
    change pushH k (forgetOuter p A V) ≫ pushH k (pairAction p V A g).asHom =
      pushH k (lowerPairAction p ρ (range id) A V g).asHom ≫ pushH k (forgetOuter p A V)
    unfold pushH
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
    rfl
  intro r x
  exact (congrArg (fun y => pushH k (forgetOuter p A V) y)
    (δ (↑(k+1 : ℕ)) k (by simp) r x)).trans (lin r _)

private theorem noBoundary (x : (diskPair 0).space) (hx : x ∈ (diskPair 0).subspace) :
    False := by
  change ‖x.val‖ = 1 at hx
  simp [Subsingleton.elim x.val 0] at hx

private theorem joinedPush {Q : Pair.{0}} (c c' : diskPair 0 ⟶ Q)
    (h : Joined (c.map ⟨0,by simp⟩) (c'.map ⟨0,by simp⟩)) :
    pushH 0 c = pushH 0 c' := by
  obtain ⟨γ⟩ := h
  let p : P202Specs.PrismHomotopy.PairHomotopy c c' :=
    ⟨⟨⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩,
      fun x => γ.source.trans (congrArg c.map (Subtype.ext (Subsingleton.elim _ _))),
      fun x => γ.target.trans (congrArg c'.map (Subtype.ext (Subsingleton.elim _ _)))⟩,
      fun _ x => (noBoundary x.val x.property).elim⟩
  exact (JointTopology.Singular.relativeHomology_conditional ℤ ℤ p 0).1

open scoped Classical in
/-- In relative degree zero a point is either killed or represents a
translated core. Off the queried orbit, even the orientation is immaterial. -/
private theorem pointCoeff {B D I : Type} [TopologicalSpace D] {p : D → B} {V A : Set B}
    (z : I → H (diskPair 0) 0) (c : I → (diskPair 0 ⟶ liftedPair p V A))
    (hz : ∀ i, IsGenerator ℤ (z i))
    [m : Module (MonoidAlgebra ℤ (deckGroup p)) (H (liftedPair p V A) 0)]
    (hm : ∀ r (x : H (liftedPair p V A) 0),
      r • x = (rep (action p (MonoidHom.id _) V A) 0).asAlgebraHom r x)
    (b : Module.Basis I (MonoidAlgebra ℤ (deckGroup p)) (H (liftedPair p V A) 0))
    (hb : ∀ i, b i = pushH 0 (c i) (z i))
    (v : diskPair 0 ⟶ liftedPair p V A) (hit : I → deckGroup p → Prop)
    (alt : (∀ i g, ¬hit i g) ∧ pushH 0 v = 0 ∨
      ∃ j h, (∀ i g, hit i g ↔ j = i ∧ h = g) ∧
        pushH 0 v = pushH 0 (c j ≫ (pairAction p V A h).asHom))
    (i : I) (g : deckGroup p) :
    (b.repr (pushH 0 v (z i)) i).coeff g = if hit i g then 1 else 0 := by
  rcases alt with ⟨no,e⟩ | ⟨j,h,yes,e⟩
  · rw [e,ite_eq_right (no i g)]
    simp
  have hv : pushH 0 v (z j) = MonoidAlgebra.single h (1 : ℤ) • b j := by
    rw [e,hm,hb,Representation.asAlgebraHom_single_one]
    unfold pushH
    rw [CategoryTheory.Functor.map_comp]
    rfl
  rw [yes]
  by_cases he : j = i
  · subst j
    rw [hv,map_smul,Module.Basis.repr_self,Finsupp.smul_apply,Finsupp.single_eq_same,
      smul_eq_mul,mul_one,MonoidAlgebra.coeff_single,Finsupp.single_apply]
    simp
  · obtain ⟨s,hs⟩ := orientationUnit (hz j) (hz i)
    rw [hs,map_zsmul,hv,map_zsmul,map_smul,Module.Basis.repr_self]
    simp [he]

def intervalBoundary : Prop :=
  ∀ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair 1)))
    (w : H (diskPair 1) 1), IsGenerator ℤ w →
    ∀ z : H (diskPair 0) 0, IsGenerator ℤ z →
    ∃ σ : Bool ≃ Surface 0,
      absoluteToSupported ℤ (Surface 0) 0 (connecting e 1 0 (by decide) w) =
        pushH 0 (HandleSpec.endpoint (σ true)) z - pushH 0 (HandleSpec.endpoint (σ false)) z

open private JointTopology.LayerLift.diskConvex from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerLift

set_option maxHeartbeats 4000000 in
theorem zeroOfBoundary (bd : intervalBoundary) : HandleSpec.zeroEntries := by
  classical
  intro d L M C T D _ _ p hp j V A Q I S h δ l hl z c hz hc m hm b hb u w hw a ha
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  have hu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding
  have cut := JointTopology.LayerRetract.compactCut T.lower.handles T.initial.compact
  have sub : A ⊆ V := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨e,he⟩ := Incidence.connectingDisk (k := 0) sub h u w
  obtain ⟨hj,K,hK,top,vertical⟩ := Cocore.verticalCollar hp T.lower.extension (.inl cut) hu
  have strong : CoreData.Strong {x | p x.val ∈ range j} K := by
    rw [show range j = T.upper.old '' range T.lower.afterStrip from range_comp _ _]
    exact hK
  refine ⟨e,K,strong,?_,?_⟩
  · intro x t
    have endLevel {n : ℕ} {N : Closed.{0} n} {X Y : Body (n+1)}
        {F : Face X N} {G : Face Y N} {s} (ex : Extension F G s) (y : N.X) :
        Cocore.level ex y 1 = G.map y := by
      cases ex with
      | skip => rfl
      | strip _ _ _ ht => exact ht y
    simpa only [one_mul] using vertical (a x) 1 ⟨(u.map x.val).val,u.mapsTo x.property⟩
      (by rw [endLevel]; exact ha x) t
  intro y i
  obtain ⟨σ,hσ⟩ := bd e w hw (z i) (hz i)
  refine ⟨σ,hσ,?_⟩
  intro g hit
  let f := Incidence.sphereMap (k := 0) A u
  have de : δ (pushH 1 u w) =
      pushH 0 f (absoluteToSupported ℤ (Surface 0) 0 (connecting e 1 0 (by decide) w)) := he
  rw [de,hσ,map_sub,map_sub,Finsupp.sub_apply,MonoidAlgebra.coeff_sub,Finsupp.sub_apply,
    Incidence.pushTwice,Incidence.pushTwice]
  suffices each : ∀ t, (b.repr (pushH 0 (HandleSpec.endpoint (σ t) ≫ f) (z i)) i).coeff g =
      if hit t then 1 else 0 by rw [each,each]
  intro t
  let x := σ t
  let v := HandleSpec.endpoint x ≫ f
  let Y : fullLift p V := K (1,v.map ⟨0,by simp⟩)
  have jy : Joined (v.map ⟨0,by simp⟩) Y :=
    ⟨⟨⟨fun s => K (s,v.map ⟨0,by simp⟩),strong.1.comp (continuous_id.prodMk continuous_const)⟩,
      strong.2.1 _,rfl⟩⟩
  have py : p Y.val = j (T.lower.outgoing.map (a x)) := top (a x) _ (ha x)
  let hit' := fun (r : I) (s : deckGroup p) => Y.val ∈ (s.val ∘ l r) '' belt 0 (d+1-0)
  refine pointCoeff z c hz hm b hb v hit' ?_ i g
  obtain ⟨mark,cover,_⟩ := LayerRetract.batchMotion T.lower.handles
  have down (r : I) (s : deckGroup p) (w' : Handle 0 (d+1-0))
      (ew : s.val (l r w') = Y.val) : r.val.2 w' = T.lower.outgoing.map (a x) :=
    hj.injective ((congrFun (hl r).2 w').symm.trans
      ((s.property _).symm.trans ((congrArg p ew).trans py)))
  rcases cover (T.lower.outgoing.map (a x)) with ⟨r,hr⟩ | ⟨r,hr,w',ew⟩
  · left
    constructor
    · rintro i' g' ⟨w',_,eq⟩
      obtain ⟨q,_,_⟩ := ((mark.2.1 i'.val i'.property).2 r w').mp
        (hr.trans (down i' g' w' eq).symm)
      have bad := q.1.property
      simp [Subsingleton.elim q.1.val 0] at bad
    · let v' : diskPair 0 ⟶ Q := ⟨TopCat.ofHom (ContinuousMap.const _ Y),
        fun u' h' => (noBoundary u' h').elim⟩
      rw [joinedPush v v' jy]
      apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
      exact fun _ => ⟨_,⟨r,hr⟩,py.symm⟩
  right
  let r' : I := ⟨r,hr⟩
  have copies := ((LayerLift.copies hp
    (hj.comp (mark.2.1 r hr).1.isEmbedding)).2 (l r') (hl r').1 (hl r').2)
  obtain ⟨s,hs,uniq⟩ := copies.2.2.1 Y.val ⟨w',(congrArg j ew).trans py.symm⟩
  obtain ⟨w₀,h₀⟩ := hs
  refine ⟨r',s,?_,?_⟩
  · intro i' g'
    constructor
    · rintro ⟨w₂,_,eq⟩
      have same : r' = i' := by
        by_contra ne
        let : Std.Symm (fun a b : Mark T.initialLevel T.lower.cut 0 (d+1-0) =>
            Disjoint (range a.2) (range b.2)) := ⟨fun _ _ hd => hd.symm⟩
        have hd := mark.2.2.forall hr i'.property (fun e' => ne (Subtype.ext e'))
        exact Set.disjoint_left.mp hd ⟨w',ew⟩ ⟨w₂,down i' g' w₂ eq⟩
      subst i'
      exact ⟨rfl,(uniq g' ⟨w₂,eq⟩).symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨w₀,BeltCount.face T.lower.handles _ hr w₀ (Subsingleton.elim _ _)
        ⟨a x,(down r' s w₀ h₀).symm⟩,h₀⟩
  · let q := d+1-0
    let embed : Handle 0 q → fullLift p V := fun w₂ =>
      ⟨s.val (l r' w₂),by
        change p _ ∈ V
        rw [s.property]; exact ⟨_,(congrFun (hl r').2 w₂).symm⟩⟩
    have ce : Continuous embed := (s.val.continuous.comp (hl r').1).subtype_mk _
    let : ContractibleSpace (Disk 0) :=
      (JointTopology.LayerLift.diskConvex 0).contractibleSpace ⟨0,by simp⟩
    let : ContractibleSpace (Disk q) :=
      (JointTopology.LayerLift.diskConvex q).contractibleSpace ⟨0,by simp⟩
    apply joinedPush
    apply jy.trans
    let w₁ := axis 0 q (OneLayer.coord 0 ⟨0,by simp⟩)
    have start : embed w₀ = Y := Subtype.ext h₀
    have finish : embed w₁ = (c r' ≫ (pairAction p V A s).asHom).map ⟨0,by simp⟩ :=
      Subtype.ext (congrArg s.val (hc r' _).symm)
    rw [← start,← finish]
    exact (PathConnectedSpace.joined w₀ w₁).map ce

open P202Specs.SingularChains

private abbrev pts := supportedPair (Surface 0) univ

/-- The two endpoint inclusions become homotopic in the interval.
Lift their difference through the exact homology sequence. -/
private theorem differenceLift (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair 1)))
    (a b : Surface 0) (z : H (diskPair 0) 0) :
    ∃ u : H (diskPair 1) 1,
      absoluteToSupported ℤ (Surface 0) 0 (connecting e 1 0 (by decide) u) =
        pushH 0 (HandleSpec.endpoint a) z - pushH 0 (HandleSpec.endpoint b) z := by
  let : IsEmpty (diskPair 0).sub := ⟨fun x => noBoundary x.val x.property⟩
  let E := P202.LocalOrientation.emptySubspaceHomologyIso ℤ (diskPair 0) 0
  let y := E.inv z
  let F := homologyFunctor ℤ ℤ (0 : ℤ)
  let i := (diskPair 1).inclusion
  let v := fun x : Surface 0 => F.map (HandleSpec.endpoint x).map y
  have eq (x : Surface 0) : absoluteToSupported ℤ (Surface 0) 0 (v x) =
      pushH 0 (HandleSpec.endpoint x) z := by
    let f := HandleSpec.endpoint x
    change homologyMap (projection HandleBoundary.K pts) 0
      (homologyMap (HandleBoundary.K.map f.map) 0 y) = _
    rw [← ModuleCat.comp_apply,← homologyMap_comp,← projection_map,homologyMap_comp,
      ModuleCat.comp_apply]
    change pushH 0 f (E.hom (E.inv z)) = _
    rw [Iso.inv_hom_id_apply]
  let : ContractibleSpace (diskPair 1).space := JointTopology.Singular.diskContractible _
  let γ := (PathConnectedSpace.joined (i a) (i b)).somePath
  let Ht : TopCat.Homotopy ((HandleSpec.endpoint a).map ≫ i) ((HandleSpec.endpoint b).map ≫ i) :=
    ⟨⟨fun x => γ x.1,γ.continuous.comp continuous_fst⟩,fun _ => γ.source,fun _ => γ.target⟩
  have ker : F.map i (v a - v b) = 0 := by
    rw [map_sub,sub_eq_zero]
    have heq : F.map ((HandleSpec.endpoint a).map ≫ i) =
        F.map ((HandleSpec.endpoint b).map ≫ i) :=
      (P202.PrismHomotopy.homology ℤ ℤ Ht 0).1
    rw [F.map_comp,F.map_comp] at heq
    exact congrArg (fun f : F.obj (diskPair 0).space ⟶ F.obj (diskPair 1).space => f y) heq
  have ex := (shortExact_of_degreewise_shortExact _ e).homology_exact₁ 1 0 (by decide)
  obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex (v a - v b) ker
  refine ⟨u,?_⟩
  change connecting e 1 0 (by decide) u = v a - v b at hu
  rw [hu,map_sub,eq,eq]

/-- Reading the local class at a gives a left inverse on the point
difference, so the difference cannot be a proper multiple. -/
private theorem pointRead [DiscreteTopology (Surface 0)] (a b : Surface 0) (hab : a ≠ b) :
    ∃ f : H pts 0 ⟶ H (diskPair 0) 0, ∀ z : H (diskPair 0) 0,
      f (pushH 0 (HandleSpec.endpoint a) z - pushH 0 (HandleSpec.endpoint b) z) = z := by
  let : Subsingleton (diskPair 0).space := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  let Q : Pair := ⟨TopCat.of (Surface 0),{x | x ≠ a}⟩
  let r : pts ⟶ Q := ⟨𝟙 _,fun x hx => (hx (mem_univ x)).elim⟩
  let u := HandleSpec.endpoint a ≫ r
  let : DiscreteTopology Q.space := inferInstanceAs (DiscreteTopology (Surface 0))
  let : IsIso (pushH 0 u) := by
    apply Cocore.neighborhoodIso u (.of_subsingleton _) _ _ (isOpen_discrete _) univ
      isOpen_univ (isOpen_discrete _)
    · intro x hx h
      exact hx ⟨⟨0,by simp⟩,mem_univ _,(show x = a from h).symm⟩
    · exact fun x => ⟨fun h => (h rfl).elim,fun h => (noBoundary x h).elim⟩
    · rw [show (diskPair 0).subspace = ∅ from eq_empty_of_forall_notMem noBoundary]
      exact isOpen_empty
  have hb : pushH 0 (HandleSpec.endpoint b ≫ r) = 0 := by
    apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    exact fun _ => hab.symm
  refine ⟨pushH 0 r ≫ inv (pushH 0 u),fun z => ?_⟩
  have aux : pushH 0 r (pushH 0 (HandleSpec.endpoint a) z -
      pushH 0 (HandleSpec.endpoint b) z) = pushH 0 u z := by
    rw [map_sub,Incidence.pushTwice,Incidence.pushTwice,hb]
    exact sub_zero _
  change inv (pushH 0 u) (pushH 0 r _) = z
  rw [aux]
  exact (asIso (pushH 0 u)).toLinearEquiv.symm_apply_apply z

theorem signedEndpoints : intervalBoundary := by
  intro e w hw z hz
  let h := P202.SpheresDisks.zeroSphereHomeomorph.trans
    (P202.SpheresDisks.diskBoundaryHomeomorph 1).symm
  let : DiscreteTopology (Surface 0) := h.symm.isEmbedding.discreteTopology
  let σ : Bool ≃ Surface 0 := finTwoEquiv.symm.trans (Equiv.ulift.symm.trans h.toEquiv)
  obtain ⟨v,hv⟩ := differenceLift e (σ true) (σ false) z
  obtain ⟨f,hf⟩ := pointRead (σ true) (σ false) (σ.injective.ne (by decide))
  obtain ⟨r,hr⟩ := (Incidence.zgen hw).2 v
  change r • w = v at hr
  let y := absoluteToSupported ℤ (Surface 0) 0 (connecting e 1 0 (by decide) w)
  obtain ⟨t,ht⟩ := (Incidence.zgen hz).2 (f y)
  change t • z = f y at ht
  rw [← hr,map_zsmul,map_zsmul] at hv
  change r • y = _ at hv
  have rt : r * t = 1 := (Incidence.zgen hz).1 (by
    change (r*t) • z = (1 : ℤ) • z
    rw [mul_smul,ht,← map_zsmul,hv,hf,one_smul])
  rcases Int.units_eq_one_or (⟨r,t,rt,(mul_comm _ _).trans rt⟩ : ℤˣ) with h|h
  · have er : r = 1 := congrArg Units.val h
    rw [er,one_smul] at hv
    exact ⟨σ,hv⟩
  · have er : r = -1 := congrArg Units.val h
    rw [er,neg_one_zsmul] at hv
    refine ⟨(Equiv.swap true false).trans σ,?_⟩
    simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact (neg_eq_iff_eq_neg.mp hv).trans (neg_sub _ _)

theorem zeroEntries : HandleSpec.zeroEntries := zeroOfBoundary signedEndpoints

/-- Transport a lifted core along a motion of its boundary in the old
stage. Homotopy extension takes place upstairs so the class does not change. -/
theorem moveCore {B D : Type} [TopologicalSpace B] [TopologicalSpace D] {p : D → B}
    (hp : regularCover p) {k : ℕ} {V : Set B}
    (u : diskPair (k+1) ⟶ liftedPair p (range id) V)
    (F : C(Surface k × unitInterval,B))
    (start : ∀ x : Surface k, p (u.map x.val).val = F (x,0))
    (mem : ∀ x t, F (x,t) ∈ V) :
    ∃ v : diskPair (k+1) ⟶ liftedPair p (range id) V,
      pushH (↑(k+1 : ℕ)) v = pushH (↑(k+1 : ℕ)) u ∧
      ∀ x : Surface k, p (v.map x.val).val = F (x,1) := by
  let l : C(Surface k,D) := ⟨fun x => (u.map x.val).val,
    continuous_subtype_val.comp (u.map.hom.continuous.comp continuous_subtype_val)⟩
  obtain ⟨L,⟨hL,h0⟩,_⟩ := JointTopology.Homotopy.HCover.homotopyLifting D B
    (Surface k) p hp.1 F l start
  let Q := liftedPair p (range id) V
  let e := P202.SpheresDisks.diskBoundaryHomeomorph (k+1)
  let side : C(P202.Cellular.Sphere (k+1) × unitInterval,Q.space) :=
    ⟨fun z => ⟨L (e.symm z.1,z.2),⟨_,rfl⟩⟩,
      (L.continuous.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  obtain ⟨G,g0,gs⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension
    (k+1) u.map.hom side (fun z => Subtype.ext (h0 (e.symm z)))
  have gb (x : Surface k) (t : unitInterval) : p (G (x.val,t)).val = F (x,t) := by
    have h : G (x.val,t) = side (e x,t) := gs (e x) t
    rw [h]
    change p (L (e.symm (e x),t)) = _
    rw [e.symm_apply_apply,hL]
  let v : diskPair (k+1) ⟶ Q := ⟨TopCat.ofHom
    ⟨fun x => G (x,1),G.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun x hx => show p (G (x,1)).val ∈ V from (gb ⟨x,hx⟩ 1).symm ▸ mem ⟨x,hx⟩ 1⟩
  let Ht : P202Specs.PrismHomotopy.PairHomotopy u v :=
    ⟨⟨⟨fun z => G (z.2,z.1),G.continuous.comp continuous_swap⟩,g0,fun _ => rfl⟩,
      fun t x => show p (G (x.val,t)).val ∈ V from (gb x t).symm ▸ mem x t⟩
  exact ⟨v,(JointTopology.Singular.relativeHomology_conditional ℤ ℤ Ht _).1.symm,
    fun x => gb x 1⟩

def generalPosition : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k),
    1 ≤ k → ∀ O : Set (T.middle.X × T.middle.X), IsOpen O → (∀ x, (x,x) ∈ O) →
    ∃ φ : ReorderData.Lower.LevelPath T.middle,
    (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧
    ∀ m : {m // m ∈ blocks T.upper},
    let a := fun x : Surface k => φ.act 1 (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))
    (∀ i : {i // i ∈ T.lower.marks},
      let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k (d+1-k)}
      ∃ f : Surface k → E k,
        (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
        ∃ α : ∀ x : P, LocalDegree.Chart k x.val, ∀ x : P, BeltCount.transverse (α x) f)

namespace Position
open JointTopology Topology Set Filter Metric MeasureTheory
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskSpec JointTopology.Incidence JointTopology.ReorderData.Lower
open scoped ContDiff NNReal
variable {k q d : ℕ}

/-- A perturbation of the identity with Lipschitz constant below one
is globally invertible. Its derivative is also invertible everywhere. -/
private theorem shear {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] (b : X → ℝ) (hb : ContDiff ℝ ∞ b)
    {K : ℝ≥0} (hl : LipschitzWith K b) (v : X) (hv : K * ‖v‖ < (1 : ℝ)) :
    ∃ e : X ≃ₜ X, (∀ x, e x = x - b x • v) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let g := fun x => b x • v
  let c := K * ‖v‖₊
  have hc : (c : ℝ) < 1 := hv
  have gl : LipschitzWith c g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hl.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at h
    rw [dist_eq_norm,dist_eq_norm]
    unfold g
    rw [← sub_smul,norm_smul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (mul_right_comm _ _ _)
  let f := fun x => x - g x
  let L := ContinuousLinearEquiv.refl ℝ X
  have approx : ApproximatesLinearOn f (L : X →L[ℝ] X) univ c := by
    intro x _ y _
    change ‖x - g x - (y - g y) - (x-y)‖ ≤ _
    rw [show x - g x - (y - g y) - (x-y) = -(g x - g y) by abel,norm_neg]
    simpa only [dist_eq_norm] using gl.dist_le_mul x y
  let e := approx.toHomeomorph f (.inr (by
    change c < ‖ContinuousLinearMap.id ℝ X‖₊⁻¹
    simpa using (show c < 1 from hc)))
  have dg : ContDiff ℝ ∞ g := hb.smul contDiff_const
  have df : ContDiff ℝ ∞ f := contDiff_id.sub dg
  refine ⟨e,fun _ => rfl,df,contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let x := e.symm y
  let A := fderiv ℝ g x
  let J := ContinuousLinearMap.id ℝ X - A
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro z hz
    have eq : z = A z := sub_eq_zero.mp hz
    by_contra nz
    have h := (A.le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ gl) z).trans_lt
      (mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr nz))
    rw [one_mul,← eq] at h
    exact lt_irrefl _ h
  let R := (LinearEquiv.ofBijective J.toLinearMap
    ⟨inj,LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := R) (mem_univ y)
    ((hasFDerivAt_id x).sub ((dg.differentiable (by simp)) x).hasFDerivAt) df.contDiffAt

def bump (k : ℕ) (x : ℝ × V k) : ℝ :=
  let t : ContDiffBump (0 : ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let r : ContDiffBump (0 : V k) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  t x.1 * x.1 * r x.2

theorem bumpData (k : ℕ) :
    ContDiff ℝ ∞ (bump k) ∧ HasCompactSupport (bump k) ∧
    (∀ x, 3 ≤ |x.1| ∨ 1/2 ≤ ‖x.2‖ → bump k x = 0) ∧
    (∀ x, bump k (0,x) = 0) ∧ ∀ x, ‖x‖ < 1/4 → bump k (1,x) = 1 := by
  let t : ContDiffBump (0 : ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let r : ContDiffBump (0 : V k) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have off (x : ℝ × V k) (h : 3 ≤ |x.1| ∨ 1/2 ≤ ‖x.2‖) : bump k x = 0 := by
    change t x.1 * x.1 * r x.2 = 0
    rcases h with h|h
    · rw [t.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact h),zero_mul,zero_mul]
    · rw [r.zero_of_le_dist (by rw [dist_zero_right]; exact h),mul_zero]
  refine ⟨((t.contDiff.comp contDiff_fst).mul contDiff_fst).mul (r.contDiff.comp contDiff_snd),
    ?_,off,fun x => by simp [bump],?_⟩
  · apply HasCompactSupport.intro ((isCompact_closedBall (0:ℝ) 3).prod
      (isCompact_closedBall (0:V k) (1/2)))
    intro x hx
    apply off
    by_contra! hn
    exact hx ⟨by simpa [Real.norm_eq_abs] using hn.1.le, by simpa using hn.2.le⟩
  intro x hx
  change t 1 * 1 * r x = 1
  rw [t.one_of_mem_closedBall (by change dist (1:ℝ) 0 ≤ 2; norm_num),
    r.one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact hx.le),one_mul,one_mul]

abbrev SmoothIso {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (e : X ≃ₜ X) :=
  ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm

def Motion (v : V k) (e : (ℝ × V k) ≃ₜ (ℝ × V k)) : Prop :=
  SmoothIso e ∧ ∀ x, e x = x - bump k x • (0,v)

theorem smallMotion (k : ℕ) : ∀ᶠ v : V k in 𝓝 0, ∃ e, Motion v e := by
  obtain ⟨hb,hc,_⟩ := bumpData k
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hb (by simp)
  have ct : Continuous (fun v : V k => (K : ℝ) * ‖((0:ℝ),v)‖) :=
    continuous_const.mul (continuous_const.prodMk continuous_id).norm
  filter_upwards [(isOpen_lt ct (continuous_const (y := (1:ℝ)))).mem_nhds
    (show (K : ℝ) * ‖((0:ℝ),(0:V k))‖ < 1 by simp)] with v hv
  obtain ⟨e,h,d,i⟩ := shear _ hb hK (0,v) hv
  exact ⟨e,⟨d,i⟩,h⟩

abbrev U (q k : ℕ) := {x : Wall q k // ‖x.2.val‖ < 1}
abbrev RU (q k : ℕ) := ℝ × U q k
def normal (x : RU q k) : ℝ × V k := (x.1,x.2.val.2.val)
def insidePlots (q k : ℕ) : Plots (RU q k) :=
  pair (ambient (id : ℝ → ℝ)) (fun s f => wallPlots q k s (Subtype.val ∘ f))

variable {v : V k} {e : (ℝ × V k) ≃ₜ (ℝ × V k)}
def FixedOff (e : (ℝ × V k) ≃ₜ (ℝ × V k)) :=
  ∀ x, 3 ≤ |x.1| ∨ 1/2 ≤ ‖x.2‖ → e x = x

theorem Motion.off (h : Motion v e) : FixedOff e := by
  intro x hx
  rw [h.2,(bumpData k).2.2.1 x hx,zero_smul,sub_zero]

theorem FixedOff.rev (h : FixedOff e) : FixedOff e.symm :=
  fun x hx => e.symm_apply_eq.mpr (h x hx).symm

def move (q : ℕ) (h : FixedOff e) (x : RU q k) : RU q k :=
  have lt : ‖(e (normal x)).2‖ < 1 := by
    by_contra! hn
    have he := h.rev _ (.inr (show 1/2 ≤ ‖(e (normal x)).2‖ by linarith))
    rw [Homeomorph.symm_apply_apply] at he
    rw [← he] at hn
    exact x.2.property.not_ge hn
  ((e (normal x)).1,⟨(x.2.val.1,⟨_,lt.le⟩),lt⟩)

theorem extRU (x y : RU q k) (h : normal x = normal y) (hs : x.2.val.1 = y.2.val.1) :
    x = y :=
  Prod.ext (congrArg (@Prod.fst ℝ (V k)) h) (Subtype.ext (Prod.ext hs (Subtype.ext (congrArg (@Prod.snd ℝ (V k)) h))))

theorem moveCont (h : FixedOff e) : Continuous (move q h) := by
  have cn : Continuous (normal (q := q) (k := k)) := by unfold normal; fun_prop
  have c := e.continuous.comp cn
  exact c.fst.prodMk ((continuous_snd.subtype_val.fst.prodMk
    (c.snd.subtype_mk _)).subtype_mk _)

def wallMotion (q : ℕ) (h : FixedOff e) : RU q k ≃ₜ RU q k where
  toFun := move q h
  invFun := move q h.rev
  left_inv x := extRU _ _ (e.symm_apply_apply (normal x)) rfl
  right_inv x := extRU _ _ (e.apply_symm_apply (normal x)) rfl
  continuous_toFun := moveCont h
  continuous_invFun := moveCont h.rev

theorem movePlots (h : FixedOff e) (he : ContDiff ℝ ∞ e)
    {n} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {f : s → RU q k} {x : s}
    (p : insidePlots q k s f x) : insidePlots q k s (move q h ∘ f) x := by
  obtain ⟨⟨A,oa,xa,t,dt,et⟩,⟨B,ob,xb,g,dg,eg⟩⟩ := p
  have d := he.comp_contDiffOn ((dt.mono (inter_subset_left (t := B))).prodMk
    (dg.snd.mono inter_subset_right))
  constructor
  · refine ⟨_,oa.inter ob,⟨xa,xb⟩,_,d.fst,?_⟩
    filter_upwards [et,eg] with z ht hg
    simp only [Function.comp_apply,ht,hg]
    rfl
  · refine ⟨_,oa.inter ob,⟨xa,xb⟩,_,(dg.fst.mono inter_subset_right).prodMk d.snd,?_⟩
    filter_upwards [et,eg] with z ht hg
    simp only [Function.comp_apply,ht,hg]
    rfl

theorem wallProduct (h : Motion v e) :
    openProduct (insidePlots q k) (insidePlots q k) (wallMotion q h.off) := by
  refine ⟨(wallMotion q h.off).isOpenEmbedding,?_⟩
  intro y n s f x _
  refine ⟨movePlots h.off h.1.1, fun p => ?_⟩
  have H := movePlots h.off.rev h.1.2 p
  change insidePlots q k s ((wallMotion q h.off).symm ∘ ((wallMotion q h.off) ∘ f)) x at H
  simpa [Function.comp_def] using H

variable {M : Closed.{0} d}
local instance diskCompact (k : ℕ) : CompactSpace (Disk k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V k) 1
local instance sphereCompact (q : ℕ) : CompactSpace (Sphere q) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere,dist_zero_right] using! isCompact_sphere (0 : V q) 1

structure Tube (M : Closed.{0} d) (q k : ℕ) where
  i : Wall q k → M.X
  emb : IsEmbedding i
  plots : ∀ w, matchesAt (wallPlots q k) (charts M.smooth) i w
  op : IsOpen (i '' {w | ‖w.2.val‖ < 1})

open private JointTopology.BeltCount.transportWall from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SBeltCount

theorem tubeExists {L : Closed.{0} d} {W Y : Body (d+1)} {F : Face W L} {G : Face Y M}
    {j ms} (batch : Batch F k q G j ms) (m : {m // m ∈ ms}) :
    ∃ T : Tube M q k, ∀ w, G.map (T.i w) = m.val.2 (free w) := by
  obtain ⟨i,hi,hs,ho⟩ := JointTopology.BeltCount.transportWall batch m.val m.property
  have cg : Continuous G.map := continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun x => (G.embedding.1 x).1)
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let : CompactSpace M.X := M.closed.1
  have eg := (cg.isClosedEmbedding (Subtype.val_injective.comp G.embedding.2.1)).isEmbedding
  have em := ((LayerRetract.batchMotion batch).1.2.1 m.val m.property).1
  have cf : Continuous (@free k q) := by unfold free wall; fun_prop
  have ci : Continuous i := eg.isInducing.continuous_iff.mpr
    (by rw [show G.map ∘ i = m.val.2 ∘ free from funext hi]; exact em.continuous.comp cf)
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  have inj : Function.Injective i := by
    intro a b h
    have eq := em.injective ((hi a).symm.trans ((congrArg G.map h).trans (hi b)))
    exact Prod.ext (Subtype.ext (congrArg (fun w : Handle k q => w.2.val) eq))
      (congrArg (@Prod.fst (Disk k) (Disk q)) eq)
  exact ⟨⟨i,(ci.isClosedEmbedding inj).isEmbedding,hs,ho⟩,hi⟩

def Tube.J (T : Tube M q k) : RU q k → ℝ × M.X := fun x => (x.1,T.i x.2.val)
def trackPlots (M : Closed.{0} d) : Plots (ℝ × M.X) :=
  pair (ambient (id : ℝ → ℝ)) (charts M.smooth)

theorem Tube.product (T : Tube M q k) : openProduct (insidePlots q k) (trackPlots M) T.J := by
  have op : IsOpenEmbedding (fun x : U q k => T.i x.val) := by
    refine ⟨T.emb.comp IsEmbedding.subtypeVal,?_⟩
    rw [show (fun x : U q k => T.i x.val) = T.i ∘ Subtype.val from rfl,range_comp,
      Subtype.range_val]
    exact T.op
  refine ⟨IsOpenEmbedding.id.prodMap op,?_⟩
  intro y n s f x hx
  exact and_congr_right fun _ => T.plots _ n s (fun z => (f z).2.val) x rfl

theorem trackGerms (M : Closed.{0} d) : GermPlots (trackPlots M) := by
  intro n s f g z h
  obtain ⟨⟨A,ha,hz,j,hj,ej⟩,h₂⟩ := h
  have ct : ContinuousAt (Prod.fst ∘ f) z :=
    ((hj.continuousOn.continuousAt (ha.mem_nhds hz)).comp continuousAt_subtype_val).congr ej
  refine ⟨ct.prodMk_nhds h₂.1,fun e => ⟨⟨A,ha,hz,j,hj,ej.trans (e.fun_comp Prod.fst)⟩,?_⟩⟩
  refine ⟨h₂.1.congr (e.fun_comp Prod.snd),?_⟩
  intro c hc hx
  obtain ⟨B,hb,hz,w,hw,ew⟩ := h₂.2 c hc (by rw [Function.comp_apply,e.eq_of_nhds]; exact hx)
  exact ⟨B,hb,hz,w,hw,ew.trans (e.fun_comp (fun p => (c p.2).val))⟩

theorem supportCompact (q k : ℕ) :
    IsCompact {x : RU q k | |x.1| ≤ 3 ∧ ‖x.2.val.2.val‖ ≤ 1/2} := by
  let j : RU q k → ℝ × Wall q k := Prod.map id Subtype.val
  have emb : IsEmbedding j := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  apply emb.isInducing.isCompact_iff.mpr
  have hc : IsCompact {w : Wall q k | ‖w.2.val‖ ≤ 1/2} :=
    (isClosed_le continuous_snd.subtype_val.norm continuous_const).isCompact
  convert (isCompact_closedBall (0:ℝ) 3).prod hc using 1
  ext ⟨t,w⟩
  constructor
  · rintro ⟨⟨t,w⟩,⟨ht,hw⟩,eq⟩
    rw [← eq]
    exact ⟨by simpa [j,Real.norm_eq_abs] using ht,hw⟩
  · rintro ⟨ht,hw⟩
    change ‖w.2.val‖ ≤ 1/2 at hw
    exact ⟨(t,⟨w,by linarith⟩),⟨by simpa [j,Real.norm_eq_abs] using ht,hw⟩,rfl⟩

def Tube.region (T : Tube M q k) := T.i '' {w | ‖w.2.val‖ < 1}

theorem Tube.single (T : Tube M q k) (h : Motion v e) :
    ∃ φ : LevelPath M,
      (∀ t (w : U q k), φ.act t (T.i w.val) = T.i (move q h.off (t,w)).2.val) ∧
      ∀ t x, x ∉ T.region → φ.act t x = x := by
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  obtain ⟨E,op,onJ,off⟩ := extendMotion (trackGerms M) T.product
    (wallMotion q h.off) (wallProduct h) (supportCompact q k) (by
      intro x hx
      refine extRU (wallMotion q h.off x) x ?_ rfl
      apply h.off
      by_cases ht : |x.1| ≤ 3
      · exact .inr (le_of_not_ge fun h' => hx ⟨ht,h'⟩)
      · exact .inl (le_of_not_ge ht))
  have out (t : ℝ) (x : M.X) (hx : x ∉ T.region) : E (t,x) = (t,x) := by
    apply off
    rintro ⟨⟨a,w⟩,eq⟩
    exact hx ⟨_,w.property,congrArg Prod.snd eq⟩
  have time (z : ℝ × M.X) : (E z).1 = z.1 := by
    by_cases hz : z ∈ range T.J
    · obtain ⟨x,rfl⟩ := hz
      rw [onJ]
      change (e (normal x)).1 = x.1
      simp [h.2,normal]
    · rw [off z hz]
  refine ⟨⟨fun t x => (E (t,x)).2,?_,E,fun z => Prod.ext (time z) rfl,op⟩,?_,?_⟩
  · funext x
    by_cases hx : x ∈ T.region
    · obtain ⟨w,hw,rfl⟩ := hx
      let z : RU q k := (0,⟨w,hw⟩)
      have eq : wallMotion q h.off z = z := by
        refine extRU (wallMotion q h.off z) z ?_ rfl
        change e (normal z) = normal z
        rw [h.2,show bump k (normal z) = 0 from (bumpData k).2.2.2.1 _,zero_smul,sub_zero]
      exact congrArg Prod.snd ((onJ z).trans (congrArg T.J eq))
    · exact congrArg Prod.snd (out 0 x hx)
  · exact fun t w => congrArg Prod.snd (onJ (t,w))
  · exact fun t x hx => congrArg Prod.snd (out t x hx)

def compose (a b : LevelPath M) : LevelPath M where
  act t x := b.act t (a.act t x)
  zero := by funext x; simp [a.zero,b.zero]
  track := a.track.trans b.track
  eval z := by simp only [Homeomorph.trans_apply, a.eval,b.eval]
  product := by
    refine ⟨(a.track.trans b.track).isOpenEmbedding,?_⟩
    intro x n s f z hz
    exact (a.product.2 x n s f z hz).trans (b.product.2 _ n s (a.track ∘ f) z rfl)

def stationary (M : Closed.{0} d) : LevelPath M :=
  ⟨fun _ => id,rfl,Homeomorph.refl _,fun _ => rfl,IsOpenEmbedding.id,
    fun _ _ _ _ _ _ => Iff.rfl⟩

theorem Tube.control (T : Tube M q k) (O : Set (M.X × M.X)) (ho : IsOpen O)
    (diag : ∀ x, (x,x) ∈ O) :
    ∀ᶠ v : V k in 𝓝 0, ∀ (t : unitInterval) (x y : Wall q k),
    x.1 = y.1 → y.2.val = x.2.val - bump k (t.val,x.2.val) • v → (T.i x,T.i y) ∈ O := by
  let A := V k × unitInterval × Wall q k × Wall q k
  let X : A → Wall q k := fun p => p.2.2.1
  let Y : A → Wall q k := fun p => p.2.2.2
  have cx : Continuous X := continuous_snd.snd.fst
  have cy : Continuous Y := continuous_snd.snd.snd
  let B := {p : A | (X p).1 = (Y p).1} ∩
    {p : A | (Y p).2.val = (X p).2.val - bump k (p.2.1.val,(X p).2.val) • p.1} ∩
    {p : A | (T.i (X p),T.i (Y p)) ∉ O}
  have cl : IsClosed B :=
    ((isClosed_eq cx.fst cy.fst).inter (isClosed_eq cy.snd.subtype_val
      (cx.snd.subtype_val.sub (((bumpData k).1.continuous.comp
        (continuous_snd.fst.subtype_val.prodMk cx.snd.subtype_val)).smul continuous_fst)))).inter
      (ho.isClosed_compl.preimage ((T.emb.continuous.comp cx).prodMk (T.emb.continuous.comp cy)))
  have hz : (0 : V k) ∉ Prod.fst '' B := by
    rintro ⟨p,⟨⟨h₁,h₂⟩,hn⟩,hp⟩
    change (Y p).2.val = (X p).2.val - bump k (p.2.1.val,(X p).2.val) • p.1 at h₂
    rw [hp,smul_zero,sub_zero] at h₂
    exact hn (show (T.i (X p),T.i (Y p)) ∈ O by
      rw [show X p = Y p from Prod.ext h₁ (Subtype.ext h₂.symm)]
      exact diag _)
  filter_upwards [(isClosedMap_fst_of_compactSpace B cl).isOpen_compl.mem_nhds hz] with v hv
  intro t x y h₁ h₂
  by_contra hn
  exact hv ⟨(v,t,x,y),⟨⟨h₁,h₂⟩,hn⟩,rfl⟩

variable {I : Type} (T : I → Tube M q k)

/-- Extend the normal translations by identity in disjoint open tubes.
At any point only one motion can contribute to the displacement. -/
theorem simultaneous [Finite I] (apart : Pairwise (fun i j => Disjoint (T i).region (T j).region))
    (O : Set (M.X × M.X)) (ho : IsOpen O) (diag : ∀ x, (x,x) ∈ O) :
    ∀ᶠ v : V k in 𝓝 0, ∃ (e : (ℝ × V k) ≃ₜ (ℝ × V k)) (h : Motion v e) (φ : LevelPath M),
      (∀ t : unitInterval, ∀ x, (x,φ.act t.val x) ∈ O) ∧
      ∀ i t (w : U q k), φ.act t ((T i).i w.val) = (T i).i (move q h.off (t,w)).2.val := by
  classical
  filter_upwards [smallMotion k,eventually_all.mpr (fun i => (T i).control O ho diag)] with v hv hc
  obtain ⟨e,h⟩ := hv
  have build (s : Set I) (hs : s.Finite) :
      ∃ φ : LevelPath M, (∀ i ∈ s, ∀ t (w : U q k),
        φ.act t ((T i).i w.val) = (T i).i (move q h.off (t,w)).2.val) ∧
      ∀ t x, (∀ i ∈ s, x ∉ (T i).region) → φ.act t x = x := by
    induction s,hs using Set.Finite.induction_on with
    | empty => exact ⟨stationary M,by simp,fun _ _ _ => rfl⟩
    | @insert a s ha _ ih =>
      obtain ⟨b,hb,fb⟩ := ih
      obtain ⟨c,hc,fc⟩ := (T a).single h
      refine ⟨compose b c,?_,?_⟩
      · intro i hi t w
        change c.act t (b.act t _) = _
        rcases hi with rfl|hi
        · rw [fb t _ (fun j hj => Set.disjoint_left.mp
            (apart (by rintro rfl; contradiction : i ≠ j)) ⟨_,w.property,rfl⟩),hc]
        · rw [hb i hi t w]
          exact fc _ _ (Set.disjoint_left.mp (apart (by rintro rfl; contradiction : i ≠ a))
            ⟨_,(move q h.off (t,w)).2.property,rfl⟩)
      · intro t x hx
        change c.act t (b.act t x) = _
        rw [fb _ _ (fun i hi => hx i (Or.inr hi)),fc _ _ (hx a (Or.inl rfl))]
  obtain ⟨φ,H,F⟩ := build univ (Set.toFinite _)
  refine ⟨e,h,φ,?_,fun i => H i (mem_univ _)⟩
  intro t x
  by_cases hx : ∀ i ∈ (univ : Set I), x ∉ (T i).region
  · rw [F _ _ hx]; exact diag _
  push Not at hx
  obtain ⟨i,hi,w,hw,rfl⟩ := hx
  rw [H i hi _ ⟨w,hw⟩]
  refine hc i t w (move q h.off (t.val,⟨w,hw⟩)).2.val rfl ?_
  exact congrArg (@Prod.snd ℝ (V k)) (h.2 (normal (q := q) (k := k) (t.val,⟨w,hw⟩)))

/-- We use Sard only in equal dimensions. Values at points where the
total coordinate function is not differentiable impose no constraint. -/
theorem regular {I : Type} [Finite I] (f : I → V k → V k) :
    ∀ᵐ v ∂(Measure.addHaar : Measure (V k)), ∀ i x,
      ContDiffAt ℝ 1 (f i) x → f i x = v → Function.Surjective (fderiv ℝ (f i) x) := by
  apply ae_all_iff.mpr
  intro i
  let S := {x | ContDiffAt ℝ 1 (f i) x ∧ (fderiv ℝ (f i) x).det = 0}
  have null : Measure.addHaar (f i '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ (f i)) _
      (fun x hx => (hx.1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => hx.2)
  filter_upwards [show ∀ᵐ v ∂(Measure.addHaar : Measure (V k)), v ∉ f i '' S from
    ae_iff.mpr (by simpa only [not_not] using! null)] with v hv
  intro x hx h
  have ne : (fderiv ℝ (f i) x).det ≠ 0 := fun e => hv ⟨x,⟨hx,e⟩,h⟩
  exact (LinearMap.equivOfDetNeZero _ ne).surjective

abbrev Coord (k : ℕ) := OpenPartialHomeomorph (Surface k) (V k)
def Good (C : Coord k) : Prop :=
  C.target = univ ∧ ContDiff ℝ ∞ (fun y => (C.symm y).val.val)

theorem chartsExist (k : ℕ) : ∃ C : Bool → Coord k, (∀ i, Good (C i)) ∧
    ∀ x, ∃ i, x ∈ (C i).source := by
  let e := P202.SpheresDisks.diskBoundaryHomeomorph (k+1)
  let : Fact (Module.finrank ℝ (V (k+1)) = k + 1) := ⟨by simp [V]⟩
  let C := fun p : P202.Cellular.Sphere (k+1) =>
    e.toOpenPartialHomeomorph.trans (stereographic' k p)
  have src (p : P202.Cellular.Sphere (k+1)) (x : Surface k) (hx : e x ≠ p) :
      x ∈ (C p).source := ⟨mem_univ _,by
        change e x ∈ (stereographic' k p).source
        rw [stereographic'_source]; exact hx⟩
  have good (p : P202.Cellular.Sphere (k+1)) : Good (C p) := by
    constructor
    · ext x
      exact ⟨fun _ => mem_univ _,fun _ => ⟨by rw [stereographic'_target]; trivial,mem_univ _⟩⟩
    · let L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k
          (ne_zero_of_mem_unit_sphere p)).repr
      exact (contDiff_stereoInvFunAux (v := p.val)).comp
        ((Submodule.subtypeL _).contDiff.comp L.symm.toContinuousLinearEquiv.contDiff)
  let p : P202.Cellular.Sphere (k+1) :=
    ⟨EuclideanSpace.single 0 1,by simp⟩
  let r : P202.Cellular.Sphere (k+1) :=
    ⟨-p.val,by simp⟩
  have ne : p ≠ r := by
    intro eq
    have h : p.val = -p.val := congrArg Subtype.val eq
    have bad := congrArg (fun z : V (k+1) => z 0) h
    norm_num [p,EuclideanSpace.single,PiLp.single_apply] at bad
  refine ⟨fun b => C (if b then p else r),fun _ => good _,fun x => ?_⟩
  by_cases hx : e x = p
  · exact ⟨false,src r x (hx ▸ ne)⟩
  · exact ⟨true,src p x hx⟩

variable {M : Closed.{0} d} {l : ℕ}
def attach (a : Framing M (k+1) l) (x : Surface k) : M.X :=
  a.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)

theorem attachCont (a : Framing M (k+1) l) : Continuous (attach a) :=
  a.emb.continuous.comp (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk
    continuous_const)

def Tube.proj (T : Tube M q k) (x : M.X) : V k := by
  classical
  exact if h : x ∈ range T.i then h.choose.2.val else 0

theorem Tube.proj_i (T : Tube M q k) (w : Wall q k) : T.proj (T.i w) = w.2.val := by
  unfold proj
  rw [dite_eq_left (mem_range_self w),T.emb.injective (mem_range_self (f := T.i) w).choose_spec]

theorem Tube.projCont (T : Tube M q k) {w : Wall q k} (hw : ‖w.2.val‖ < 1) :
    ContinuousAt T.proj (T.i w) := by
  let j := fun x : U q k => T.i x.val
  have op : IsOpenEmbedding j := by
    refine ⟨T.emb.comp IsEmbedding.subtypeVal,?_⟩
    rw [show j = T.i ∘ Subtype.val from rfl,range_comp,Subtype.range_val]
    exact T.op
  let x : U q k := ⟨w,hw⟩
  change Tendsto T.proj (𝓝 (j x)) _
  rw [← op.map_nhds_eq,tendsto_map'_iff,
    show T.proj ∘ j = fun y => y.val.2.val from funext fun y => T.proj_i y.val,
    T.proj_i]
  exact continuous_subtype_val.snd.subtype_val.continuousAt

/-- Test the attaching map as a plot in the open free face. The inverse
wall plot condition gives smoothness of its normal projection locally. -/
theorem Tube.diff (T : Tube M q k) (a : Framing M (k+1) l)
    (C : Coord k) (hC : Good C) (y : V k) (hy : attach a (C.symm y) ∈ T.region) :
    ContDiffAt ℝ 1 (T.proj ∘ attach a ∘ C.symm) y := by
  classical
  let L := EuclideanSpace.equiv (Fin k) ℝ
  let s := (univ : Set (Fin k → ℝ))
  let z : s := ⟨L y,mem_univ _⟩
  let w : s → Wall (k+1) l := fun u =>
    let x := C.symm (L.symm u.val)
    (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
  have pl : wallPlots (k+1) l s w z :=
    ⟨univ,isOpen_univ,mem_univ _,_,((hC.2.comp L.symm.contDiff).prodMk
      (contDiff_const (c := (0 : V l)))).contDiffOn,EventuallyEq.rfl⟩
  have chart := (a.smooth _ k s w z rfl).mp pl
  have mem : a.a (w z) ∈ T.region := by
    change attach a (C.symm (L.symm (L y))) ∈ _
    rw [L.symm_apply_apply]; exact hy
  let : Nonempty (Wall q k) := ⟨mem.choose⟩
  let g := Function.invFun T.i ∘ (a.a ∘ w)
  have eq : T.i ∘ g =ᶠ[𝓝 z] a.a ∘ w := by
    filter_upwards [chart.1.preimage_mem_nhds (T.op.mem_nhds mem)] with x hx
    exact Function.invFun_eq (image_subset_range _ _ hx)
  have cp : charts M.smooth s (T.i ∘ g) z := by
    refine ⟨chart.1.congr eq.symm,?_⟩
    intro c hc hx
    obtain ⟨A,oa,za,f,df,ef⟩ := chart.2 c hc (eq.eq_of_nhds ▸ hx)
    exact ⟨A,oa,za,f,df,ef.trans (eq.symm.fun_comp _)⟩
  obtain ⟨A,oa,za,f,df,ef⟩ := (T.plots _ k s g z rfl).mpr cp
  have dl : ContDiffAt ℝ 1 (Prod.snd ∘ f ∘ L) y :=
    ((df.snd.contDiffAt (oa.mem_nhds za)).comp y L.contDiff.contDiffAt).of_le (by simp)
  apply dl.congr_of_eventuallyEq
  let j : V k → s := fun v => ⟨L v,mem_univ _⟩
  have cj : Tendsto j (𝓝 y) (𝓝 z) := (L.continuous.subtype_mk _).tendsto y
  filter_upwards [cj.eventually eq,cj.eventually ef] with x he hf
  have ex : T.i (g (j x)) = attach a (C.symm x) := by
    change _ = attach a (C.symm (L.symm (L x))) at he
    rwa [L.symm_apply_apply] at he
  change T.proj (attach a (C.symm x)) = (f (j x).val).2
  rw [← ex,T.proj_i,show f (j x).val = _ from hf]
  rfl

variable {v : V k} {e : (ℝ × V k) ≃ₜ (ℝ × V k)}

theorem actInjective (φ : LevelPath M) (t : ℝ) : Function.Injective (φ.act t) := by
  intro x y h
  have he : φ.track (t,x) = φ.track (t,y) := by rw [φ.eval,φ.eval]; exact Prod.ext rfl h
  exact congrArg Prod.snd (φ.track.injective he)

theorem Tube.translation (T : Tube M q k) (h : Motion v e) (φ : LevelPath M)
    (act : ∀ t (w : U q k), φ.act t (T.i w.val) = T.i (move q h.off (t,w)).2.val)
    (P : M.X → V k) (proj : ∀ w, P (T.i w) = w.2.val)
    (x : M.X) (hx : x ∈ T.region) (small : ‖T.proj x‖ < 1/4) :
    P (φ.act 1 x) = T.proj x - v := by
  obtain ⟨w,hw,rfl⟩ := hx
  rw [T.proj_i] at small ⊢
  rw [act 1 ⟨w,hw⟩,proj]
  change (e (1,w.2.val)).2 = _
  rw [h.2,(bumpData k).2.2.2.2 _ small,one_smul]
  rfl

theorem Tube.preimage (T : Tube M q k) (h : Motion v e) (φ : LevelPath M)
    (act : ∀ t (w : U q k), φ.act t (T.i w.val) = T.i (move q h.off (t,w)).2.val)
    (hv : ‖v‖ < 1/4) (x : M.X) (w : Wall q k) (hw : w.2.val = 0)
    (hx : φ.act 1 x = T.i w) :
    x ∈ T.region ∧ T.proj x = v ∧ ContinuousAt T.proj x := by
  have lt : ‖v‖ < 1 := by linarith
  let w' : U q k := ⟨(w.1,⟨v,lt.le⟩),lt⟩
  have eq : x = T.i w'.val := by
    apply actInjective φ 1
    rw [hx,act]
    apply congrArg T.i
    refine Prod.ext rfl (Subtype.ext ?_)
    change w.2.val = (e (1,v)).2
    rw [hw,h.2,(bumpData k).2.2.2.2 _ hv,one_smul]
    simp
  rw [eq,T.proj_i]
  exact ⟨⟨_,w'.property,rfl⟩,rfl,T.projCont w'.property⟩

theorem Tube.transverse (T : Tube M q k) (h : Motion v e) (φ : LevelPath M)
    (act : ∀ t (w : U q k), φ.act t (T.i w.val) = T.i (move q h.off (t,w)).2.val)
    (P : M.X → V k) (proj : ∀ w, P (T.i w) = w.2.val)
    (a : Framing M (k+1) l) (C : Coord k) (good : Good C)
    (reg : ∀ y, let g := T.proj ∘ attach a ∘ C.symm
                ContDiffAt ℝ 1 g y → g y = v → Function.Surjective (fderiv ℝ g y))
    (hv : ‖v‖ < 1/4) (x : Surface k) (xc : x ∈ C.source)
    (w : Wall q k) (hw : w.2.val = 0)
    (hx : φ.act 1 (attach a x) = T.i w) :
    ∃ α : LocalDegree.Chart k x, BeltCount.transverse α (P ∘ φ.act 1 ∘ attach a) := by
  obtain ⟨mem,pv,ct⟩ := T.preimage h φ act hv _ w hw hx
  let y := C x
  let g := T.proj ∘ attach a ∘ C.symm
  have ex : C.symm y = x := C.left_inv xc
  have df : ContDiffAt ℝ 1 g y := T.diff a C good y (ex.symm ▸ mem)
  have gv : g y = v := by simp only [g,Function.comp_apply,ex,pv]
  have sur := reg y df gv
  let B := Homeomorph.addLeft y
  have bz : B 0 = y := add_zero _
  let A := B.toOpenPartialHomeomorph.trans C.symm
  have h0 : 0 ∈ A.source := ⟨mem_univ _,show B 0 ∈ C.target from good.1.symm ▸ mem_univ _⟩
  have ax : A 0 = x := (congrArg C.symm bz).trans ex
  have ca : ContinuousAt (attach a ∘ A) 0 :=
    (attachCont a).continuousAt.comp (A.continuousAt h0)
  have eq : (P ∘ φ.act 1 ∘ attach a) ∘ A =ᶠ[𝓝 0] fun z => g (B z) - v := by
    have cm : (attach a ∘ A) 0 ∈ T.region := by simpa only [Function.comp_apply,ax] using mem
    have cg : ContinuousAt (fun z => g (B z)) 0 :=
      (show ContinuousAt g (B 0) from bz.symm ▸ df.continuousAt).comp B.continuous.continuousAt
    filter_upwards [ca.preimage_mem_nhds (T.op.mem_nhds cm),
      (cg.norm.eventually (gt_mem_nhds (show ‖g (B 0)‖ < 1/4 by rwa [bz,gv])))] with z hz hz'
    exact T.translation h φ act P proj _ hz hz'
  have db : HasFDerivAt B (ContinuousLinearMap.id ℝ (V k)) 0 :=
    (hasFDerivAt_id (0 : V k)).const_add y
  have dg : ContDiffAt ℝ 1 g (B 0) := bz.symm ▸ df
  have dc : ContDiffAt ℝ 1 B 0 := contDiffAt_const.add contDiffAt_id
  have der := (((dg.differentiableAt one_ne_zero).hasFDerivAt.comp 0 db).sub_const v).congr_of_eventuallyEq eq
  refine ⟨⟨A,h0,ax⟩,((dg.comp 0 dc).sub contDiffAt_const).congr_of_eventuallyEq eq,?_⟩
  change Function.Surjective (fderiv ℝ ((P ∘ φ.act 1 ∘ attach a) ∘ A) 0)
  rw [der.fderiv,bz]
  exact sur
/-- Select a single regular value for all lower tubes, upper cores and
source charts. Near each new intersection the cutoff is identically one. -/
theorem general : generalPosition := by
  classical
  intro d k L M C T _ O ho diag
  let I := {i // i ∈ T.lower.marks}
  let J := {m // m ∈ blocks T.upper}
  let q := d+1-k
  let : Finite I := T.lower.marks.finite_toSet
  let : Finite J := (blocks T.upper).finite_toSet
  have mark := (LayerRetract.batchMotion T.lower.handles).1
  choose B hB using fun i : I => tubeExists T.lower.handles i
  have dis : Pairwise fun i j => Disjoint (B i).region (B j).region := by
    intro i j ne
    let : Std.Symm (fun a b : Mark T.initialLevel T.lower.cut k q =>
        Disjoint (range a.2) (range b.2)) := ⟨fun _ _ hd => hd.symm⟩
    have hd := mark.2.2.forall i.property j.property (fun e => ne (Subtype.ext e))
    apply Set.disjoint_left.mpr
    rintro y ⟨w,_,rfl⟩ ⟨w',_,eq⟩
    exact Set.disjoint_left.mp hd ⟨_,(hB i w).symm⟩
      ⟨_,(hB j w').symm.trans (congrArg T.lower.outgoing.map eq)⟩
  obtain ⟨A,good,cover⟩ := chartsExist k
  let f := fun p : I × J × Bool => (B p.1).proj ∘ attach p.2.1.val.1 ∘ (A p.2.2).symm
  have ev := (simultaneous B dis O ho diag).and
    (isOpen_lt (continuous_norm (E := V k)) (continuous_const (y := (1/4:ℝ))) |>.mem_nhds
      (show ‖(0:V k)‖ < 1/4 by norm_num))
  obtain ⟨v,⟨⟨e,h,φ,small,act⟩,hv⟩,reg⟩ :=
    (frequently_ae_mem_iff.mpr
      (Measure.measure_pos_of_mem_nhds (Measure.addHaar : Measure (V k)) ev).ne').and_eventually (regular f) |>.exists
  refine ⟨φ,small,?_⟩
  intro m a i P
  let : Nonempty (Handle k q) := ⟨(⟨0,by simp⟩,⟨0,by simp⟩)⟩
  let R := fun y : T.middle.X => (Function.invFun i.val.2 (T.lower.outgoing.map y)).1.val
  have read (y w) (eq : T.lower.outgoing.map y = i.val.2 w) : R y = w.1.val := by
    unfold R
    rw [eq,Function.leftInverse_invFun (mark.2.1 i.val i.property).1.injective w]
  refine ⟨R ∘ a,fun x => read (a x),?_⟩
  suffices each : ∀ x : P, ∃ α : LocalDegree.Chart k x.val, BeltCount.transverse α (R ∘ a) by
    choose α hα using each
    exact ⟨α,hα⟩
  intro x
  obtain ⟨w,hw,eq⟩ := x.property
  let z : Wall q k := (⟨w.2.val,hw.2⟩,w.1)
  have hit : a x.val = (B i).i z := by
    apply Subtype.val_injective.comp T.lower.outgoing.embedding.2.1
    exact eq.symm.trans (hB i z).symm
  obtain ⟨b,xb⟩ := cover x.val
  exact (B i).transverse h φ (act i) R (fun w => read _ _ (hB i w)) m.val.1
    (A b) (good b) (reg (i,m,b)) hv x.val xb z hw.1 hit

end Position

theorem perturbOfGeneralPosition (geo : generalPosition) : HandleSpec.perturb := by
  intro d k L M C T hk O ho hdiag
  obtain ⟨φ,hφ,trans⟩ := geo T hk O ho hdiag
  refine ⟨φ,hφ,?_⟩
  intro m a
  refine ⟨trans m,?_⟩
  intro D _ _ p hp Q u hu
  let coreMap : Surface k → T.middle.X := fun x =>
    m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
  have cc : Continuous coreMap := m.val.1.emb.continuous.comp
    (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)
  have ct : Continuous (fun z : Surface k × unitInterval => φ.act z.2.val (coreMap z.1)) := by
    have h := continuous_snd.comp (φ.track.continuous.comp
      ((continuous_subtype_val.comp (continuous_snd : Continuous
        (Prod.snd : Surface k × unitInterval → unitInterval))).prodMk (cc.comp continuous_fst)))
    simpa only [Function.comp_def,φ.eval] using h
  have co : Continuous T.intermediate.outgoing.map :=
    continuous_subtype_val.comp (continuous_iff_continuousAt.mpr
      fun x => (T.intermediate.outgoing.embedding.1 x).1)
  have cu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous
  let F : C(Surface k × unitInterval,C.W.X) :=
    ⟨fun z => T.upper.old (T.intermediate.outgoing.map (φ.act z.2.val (coreMap z.1))),
      cu.comp (co.comp ct)⟩
  apply moveCore hp u F
  · intro x
    change _ = T.upper.old (T.intermediate.outgoing.map (φ.act 0 (coreMap x)))
    rw [φ.zero]
    exact Incidence.intersectionMatrix.2.1 T m u hu x
  · exact fun x t => ⟨_,rfl⟩

theorem perturb : HandleSpec.perturb := perturbOfGeneralPosition Position.general

theorem incoming : HandleSpec.incoming := by
  intro d k L M C T D _ p hp A
  have he : A = T.upper.old '' range T.lower.old := Incidence.bottom T
  refine ⟨he,?_⟩
  let j := T.upper.old ∘ T.lower.old
  have hj : IsEmbedding j :=
    (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.isEmbedding.comp
      (LayerRetract.layerMotion T.lower (.inl T.initial.compact)).1.1.isEmbedding
  have ea : A = range j := he.trans (range_comp _ _).symm
  have base : j ∘ T.initial.incoming.map = C.incoming.map := by
    unfold j
    rw [Function.comp_assoc,T.lowerBase,T.upperBase]
  have eb : j '' range T.initial.incoming.map = range C.incoming.map := by
    rw [← range_comp,base]
  rw [ea]
  refine ⟨eb ▸ image_subset_range _ _,?_⟩
  let E := (Equiv.ofBijective T.cylinder.j
    ⟨T.cylinder.product.1.1.injective,T.cylinder.product.2⟩).toHomeomorphOfIsInducing
      T.cylinder.product.1.1.isInducing
  let H := fun z : unitInterval × T.initial.W.X =>
    E ((E.symm z.2).1,unitInterval.symm z.1 * (E.symm z.2).2)
  have strong : CoreData.Strong (range T.initial.incoming.map) H := by
    refine ⟨by unfold H; fun_prop,?_,?_,?_⟩
    · intro x
      simp [H]
    · intro x
      refine ⟨(E.symm x).1,?_⟩
      simpa [H] using! (T.cylinder.base (E.symm x).1).symm
    · rintro t _ ⟨x,rfl⟩
      rw [← T.cylinder.base]
      change H (t,E (x,0)) = E (x,0)
      simp [H]
  obtain ⟨_,K,_,_,hK,_,act⟩ := LayerLift.motion hp hj strong
  rw [eb] at hK
  exact ⟨K,hK,fun t x y g => act g t x y⟩

theorem positiveEntries : HandleSpec.positiveEntries := by
  intro d k L M C T hk O ho diag
  obtain ⟨φ,small,shift⟩ := perturb T hk O ho diag
  refine ⟨φ,small,?_⟩
  intro D _ _ p hp q j V A Q I S h δ l hl o ho
  obtain ⟨z,c,hz,hc,modu,hm,b,hb,entries⟩ :=
    Incidence.intersectionMatrix.2.2 T hk hp h l hl o ho
  let := modu
  refine ⟨z,c,hz,hc,modu,hm,b,hb,?_⟩
  intro m u₀ w hw hu₀ a
  obtain ⟨u,eq,hu⟩ := (shift m).2 hp u₀ hu₀
  obtain ⟨e,K,hK,vert,py,count⟩ := entries u w hw a hu
  refine ⟨u,eq,hu,e,K,hK,vert,py,?_⟩
  intro v i P
  obtain ⟨f,hf,α,hα⟩ := (shift m).1 i
  refine ⟨f,hf,α,hα,?_⟩
  rw [← eq]
  exact (count i).2 f hf α hα

theorem orientation (k : ℕ) : ∃ z : H (punctured k) k, IsGenerator ℤ z := by
  obtain ⟨z,⟨_,hz⟩,_⟩ := LocalDegree.generator ℤ k (E k) 0 (BeltCount.standard k) 1
  exact ⟨z,hz⟩

/-- TOP08-2.9. The universal cover is a specialization of the regular
cover calculation. No connectivity of an intermediate stage is needed. -/
theorem incidence : HandleSpec.result :=
  ⟨covers,incoming,layers,stages,orientation,JointTopology.Surgery.SDeckHomology.rowCoordinates,
    OneLayer.diskCell,Incidence.intersectionMatrix,perturb,positiveEntries,
    zeroEntries,extremes,changeBasis⟩

end IndexGeometry.TOP08.Handles

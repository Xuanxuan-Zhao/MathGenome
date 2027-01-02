import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MarkedStabilization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.UpperFootClearance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalizedPairInsertion

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MarkedStabilization
open IndexGeometry.TOP08.Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set KTheoryFoundations
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open P202Specs.RelativeFundamentalClass.CollarLocalization

section
variable {X E : Type} [TopologicalSpace E] (p : E → X) {V A V' A' : Set X}

structure Lift where
  downstairs : X → X
  upstairs : C(E,E)
  projects : ∀ y, p (upstairs y) = downstairs (p y)
  equivariant : ∀ (g : deckGroup p) y, g.val (upstairs y) = upstairs (g.val y)

variable (F : Lift p)

theorem Lift.maps {U W : Set X} (h : MapsTo F.downstairs U W) :
    MapsTo F.upstairs (fullLift p U) (fullLift p W) := by
  intro y hy
  change p (F.upstairs y) ∈ W
  rw [F.projects]
  exact h hy

theorem Lift.all : MapsTo F.downstairs (range id) (range id) :=
  fun _ _ => ⟨_,rfl⟩

def transport (v : MapsTo F.downstairs V V') (a : MapsTo F.downstairs A A') : liftedPair p V A ⟶ liftedPair p V' A' :=
  ⟨TopCat.ofHom ⟨fun x => ⟨F.upstairs x.val,F.maps p v x.property⟩,
    (F.upstairs.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ h => F.maps p a h⟩

theorem linearTransport (v : MapsTo F.downstairs V V') (a : MapsTo F.downstairs A A') :
    actsLinearly (action p (MonoidHom.id _) V A) (action p (MonoidHom.id _) V' A')
      2 2 (pushH 2 (transport p F v a)) := by
  apply JointTopology.Surgery.SDeckHomology.linear_of_commutes
  intro g
  change pushH 2 (transport p F v a) ≫ pushH 2 (pairAction p V' A' g).asHom =
    pushH 2 (pairAction p V A g).asHom ≫ pushH 2 (transport p F v a)
  simp only [pushH, ← Functor.map_comp]
  congr 1
  apply PairMap.ext
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact F.equivariant g x.val

abbrev delta {p : E → X} {s : A ⊆ V}
    (h : DegreewiseShortExact (liftedSequence p (range id) s)) :=
  connecting h 3 2 (by decide) ≫ pushH 2 (forgetOuter p A V)

theorem natural {s : A ⊆ V} {s' : A' ⊆ V'}
    (h : DegreewiseShortExact (liftedSequence p (range id) s))
    (h' : DegreewiseShortExact (liftedSequence p (range id) s'))
    (v : MapsTo F.downstairs V V') (a : MapsTo F.downstairs A A') :
    delta h ≫ pushH 2 (transport p F v a) =
      pushH 3 (transport p F (F.all p) v) ≫ delta h' := by
  let f : C(fullLift p (range id),fullLift p (range id)) :=
    ⟨fun y => ⟨F.upstairs y.val,_,rfl⟩,(F.upstairs.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have fa : MapsTo f (stageSet p (range id) A) (stageSet p (range id) A') := fun _ hx => F.maps p a hx
  have fv : MapsTo f (stageSet p (range id) V) (stageSet p (range id) V') := fun _ hx => F.maps p v hx
  have e := (P202.ChainLES.naturality (tripleSequenceMap HandleBoundary.K f
    (fun _ hx => s hx) (fun _ hx => s' hx) fa fv) h h').2.2 3 2 (by decide)
  have comm : pushH 2 (forgetOuter p A V) ≫ pushH 2 (transport p F v a) =
      pushH 2 (subspacePairMap f fa fv) ≫ pushH 2 (forgetOuter p A' V') := by
    simp only [pushH, ← Functor.map_comp]
    rfl
  unfold delta
  rw [Category.assoc, comm, ← Category.assoc]
  exact congrArg (fun t => t ≫ pushH 2 (forgetOuter p A' V')) e |>.trans
    (Category.assoc _ _ _)
end

theorem paddedRows {n : ℕ} {R S M : Type} [Ring R] [Ring S] [AddCommGroup M]
    (A : FiniteGL R n) (φ : R →+* S) (ρ : S → M → M) (h0 : ∀ x, ρ 0 x = 0) (h1 : ∀ x, ρ 1 x = x)
    (c u : Fin (n+1) → M)
    (old : ∀ i : Fin n, u i.castSucc =
      ∑ j : Fin n, ρ (φ (A.val i j)) (c j.castSucc))
    (fresh : u (Fin.last n) = c (Fin.last n)) :
    ∀ i, u i = ∑ j, ρ (φ ((blockGL (Nat.le_succ n) A).val i j)) (c j) := by
  intro i
  rw [Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [blockGL_apply, h0, h1, fresh]
  · simp [blockGL_apply, h0, old]

variable {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {E : Type} [TopologicalSpace E]

abbrev base (T : TwoLayer C 2) :=
  (T.upper.old ∘ T.lower.afterStrip) '' range T.lower.beforeStrip

theorem inside (T : TwoLayer C 2) : base T ⊆ range T.upper.old := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨_,rfl⟩

abbrev boundaryPoint (T : TwoLayer C 2) (m : {m // m ∈ blocks T.upper})
    (x : Surface 2) :=
  T.upper.old (T.intermediate.outgoing.map (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))

def tracks (T T' : TwoLayer C 2) (f : C.W.X → C.W.X)
    (m : {m // m ∈ blocks T.upper}) (m' : {m // m ∈ blocks T'.upper}) : Prop :=
  ∃ g : C(Surface 2 × unitInterval,C.W.X), (∀ y, g y ∈ range T'.upper.old) ∧
    (∀ x, g (x,0) = f (boundaryPoint T m x)) ∧
    ∀ x, g (x,1) = boundaryPoint T' m' x

/-- Data for an insertion transporting the old characteristic disks equivariantly. -/
structure Insertion (T T' : TwoLayer C 2) (p : E → C.W.X)
    (i : Fin n ≃ {m // m ∈ T.lower.marks})
    (k : Fin n ≃ {m // m ∈ blocks T.upper}) where
  F : Lift p
  v : MapsTo F.downstairs (range T.upper.old) (range T'.upper.old)
  a : MapsTo F.downstairs (base T) (base T')
  lo : Fin (n+1) ≃ {m // m ∈ T'.lower.marks}
  hi : Fin (n+1) ≃ {m // m ∈ blocks T'.upper}
  sameLo : ∀ j x, F.downstairs ((T.upper.old ∘ T.lower.afterStrip)
      ((i j).val.2 (axis 2 (d+1-2) (OneLayer.coord 2 x)))) =
    (T'.upper.old ∘ T'.lower.afterStrip)
      ((lo j.castSucc).val.2 (axis 2 (d+1-2) (OneLayer.coord 2 x)))
  sameHi : ∀ j : Fin n, tracks T T' F.downstairs (k j) (hi j.castSucc)
  c : diskPair 2 ⟶ liftedPair p (range T'.upper.old) (base T')
  u : diskPair 3 ⟶ liftedPair p (range id) (range T'.upper.old)
  z : H (diskPair 2) 2
  w : H (diskPair 3) 3
  generators : IsGenerator ℤ z ∧ IsGenerator ℤ w
  lower : ∀ x, p (c.map x).val = (T'.upper.old ∘ T'.lower.afterStrip)
    ((lo (Fin.last n)).val.2 (axis 2 (d+1-2) (OneLayer.coord 2 x)))
  upper : ∀ x, p (u.map x).val =
    (hi (Fin.last n)).val.2 (axis 3 (d-2) (OneLayer.coord 3 x))
  h : DegreewiseShortExact (liftedSequence p (range id) (inside T'))
  localBoundary : delta h (pushH 3 u w) = pushH 2 c z

/-- Data for an insertion transporting the old characteristic disks equivariantly. -/
structure Linked (T T' : TwoLayer C 2)
    (i : Fin n ≃ {m // m ∈ T.lower.marks})
    (k : Fin n ≃ {m // m ∈ blocks T.upper}) where
  motion : C(C.W.X × unitInterval,C.W.X)
  start : ∀ y, motion (y,0) = y
  f : C.W.X → C.W.X
  finish : ∀ y, motion (y,1) = f y
  v : MapsTo f (range T.upper.old) (range T'.upper.old)
  a : MapsTo f (base T) (base T')
  lo : Fin (n+1) ≃ {m // m ∈ T'.lower.marks}
  hi : Fin (n+1) ≃ {m // m ∈ blocks T'.upper}
  sameLo : ∀ j x, f ((T.upper.old ∘ T.lower.afterStrip)
      ((i j).val.2 (axis 2 (d+1-2) (OneLayer.coord 2 x)))) =
    (T'.upper.old ∘ T'.lower.afterStrip)
      ((lo j.castSucc).val.2 (axis 2 (d+1-2) (OneLayer.coord 2 x)))
  sameHi : ∀ j : Fin n, tracks T T' f (k j) (hi j.castSucc)
  J : MatrixPairedTrace.Link.Double 2
  r : HandleData.Disk (d+1-2)
  t : C(Surface 2,T'.middle.X)
  rounding : C(Surface 2 × unitInterval,T'.middle.X)
  raw : ∀ x, rounding (x,0) = t x
  att : ∀ x : Surface 2, rounding (x,1) =
    (hi (Fin.last n)).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
  outside : ∀ x, T'.lower.outgoing.map (t (J.outside x)) ∈ range T'.lower.beforeStrip
  free : ∀ x, T'.lower.outgoing.map (t (J.inside x)) =
    (lo (Fin.last n)).val.2 (OneLayer.coord 2 x,r)

open MatrixPairedTrace JointTopology.Homotopy

theorem liftMotion {X : Type} [TopologicalSpace X] {p : E → X} (hp : regularCover p)
    (motion : C(X × unitInterval,X)) (start : ∀ y, motion (y,0) = y)
    (f : X → X) (finish : ∀ y, motion (y,1) = f y) :
    ∃ F : Lift p, F.downstairs = f := by
  have cov := P202.Topology.covering_to_library hp.1
  let m : C(E × unitInterval,X) :=
    ⟨fun z => motion (p z.1,z.2),
     motion.continuous.comp ((cov.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨l,⟨hl,h0⟩,_⟩ := HCover.homotopyLifting E X E p hp.1 m (ContinuousMap.id E)
    (fun y => (start (p y)).symm)
  refine ⟨⟨f,⟨fun y => l (y,1),l.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun y => (hl (y,1)).trans (finish (p y)),?_⟩,rfl⟩
  intro g y
  let a := fun t : unitInterval => g.val (l (y,t))
  let b := fun t : unitInterval => l (g.val y,t)
  have ca : Continuous a := g.val.continuous.comp
    (l.continuous.comp (continuous_const.prodMk continuous_id))
  have cb : Continuous b := l.continuous.comp (continuous_const.prodMk continuous_id)
  have e : p ∘ a = p ∘ b := by
    funext t
    change p (g.val (l (y,t))) = p (l (g.val y,t))
    rw [g.property,hl,hl]
    change motion (p y,t) = motion (p (g.val y),t)
    rw [g.property]
  exact congrFun (cov.eq_of_comp_eq ca cb e 0
    ((congrArg g.val (h0 y)).trans (h0 (g.val y)).symm)) 1


/-- Lift the lower core, then use the linking sphere to select the upper
sheet and the compatible sign of the lower generator. -/
theorem ofLink [ConnectedSpace E] {p : E → C.W.X} (hp : regularCover p)
    {T T' : TwoLayer C 2} {i : Fin n ≃ {m // m ∈ T.lower.marks}}
    {k : Fin n ≃ {m // m ∈ blocks T.upper}} (B : Linked T T' i k) :
    Nonempty (Insertion T T' p i k) := by
  obtain ⟨low,_,h,_⟩ := Handles.stages T' hp
  obtain ⟨l,hl⟩ := low.2.1
  obtain ⟨o,ho⟩ := Handles.orientation 2
  obtain ⟨_,c,_,hc,_⟩ := (low.2.2 l hl).2 (fun _ => o) (fun _ => ho)
  let m := B.lo (Fin.last n)
  have pc (x) : p ((c m).map x).val = T'.upper.old (T'.lower.afterStrip
      (m.val.2 (axis 2 (d+1-2) (OneLayer.coord 2 x)))) := by
    rw [hc]
    exact congrFun (hl m).2 _
  obtain ⟨a,pa,gen⟩ := B.J.linkingGenerator (by decide) T'.lower m B.r B.t
    B.outside B.free hp T'.upper.old (upperInclusion T').continuous (c m) pc
  have co : Continuous T'.intermediate.outgoing.map :=
    continuous_subtype_val.comp (continuous_iff_continuousAt.mpr
      fun x => (T'.intermediate.outgoing.embedding.1 x).1)
  let g : C(Surface 2 × unitInterval,C.W.X) :=
    ⟨fun z => T'.upper.old (T'.intermediate.outgoing.map (B.rounding z)),
      (upperInclusion T').continuous.comp (co.comp B.rounding.continuous)⟩
  obtain ⟨a',pa',eq'⟩ := Link.Double.transport hp (Link.Double.param 2 ≫ a) g
    (fun z => ⟨_,rfl⟩) (fun x => (pa x).trans
      (congrArg (T'.upper.old ∘ T'.intermediate.outgoing.map) (B.raw x).symm))
  let b := Link.Double.param 2 ≫ a'
  have : ConnectedSpace (Surface 2) := surfaceConnected (by decide)
  obtain ⟨u,pu,bu⟩ := upperLift hp T' (B.hi (Fin.last n))
    (fun x => (b.map x).val) (continuous_subtype_val.comp b.map.hom.continuous)
    (by intro x; rw [← B.att]; exact pa' x)
  obtain ⟨w,hw⟩ := PairedCrossSigns.diskGenerator 2
  obtain ⟨e,eq⟩ := connectingDisk (inside T') h u w
  obtain ⟨z,hz,hz'⟩ := gen e w hw
  obtain ⟨F,hF⟩ := liftMotion hp B.motion B.start B.f B.finish
  refine ⟨F,by rw [hF]; exact B.v,by rw [hF]; exact B.a,B.lo,B.hi,
    by rw [hF]; exact B.sameLo,by rw [hF]; exact B.sameHi,c m,u,z,w,⟨hz,hw⟩,pc,pu,h,?_⟩
  have eb : sphereMap (base T') u = b := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact fun x => Subtype.ext (bu x)
  rw [eb] at eq
  rw [pushTwice] at hz'
  simp_rw [pushTwice] at eq'
  exact eq.trans ((eq' _).trans hz')

/-- The old lifted boundary can be moved in the enlarged intermediate
stage. Only its terminal sphere needs to be the new attaching map. -/
theorem moveUpper [ConnectedSpace E] {p : E → C.W.X} (hp : regularCover p)
    {T T' : TwoLayer C 2} (F : Lift p)
    (v : MapsTo F.downstairs (range T.upper.old) (range T'.upper.old))
    {m : {m // m ∈ blocks T.upper}} {m' : {m // m ∈ blocks T'.upper}}
    (track : tracks T T' F.downstairs m m')
    (h : DegreewiseShortExact (liftedSequence p (range id) (inside T')))
    (u : diskPair 3 ⟶ liftedPair p (range id) (range T.upper.old))
    (pu : ∀ x, p (u.map x).val = m.val.2 (axis 3 (d-2) (OneLayer.coord 3 x))) :
    ∃ u' : diskPair 3 ⟶ liftedPair p (range id) (range T'.upper.old),
      (∀ x, p (u'.map x).val = m'.val.2 (axis 3 (d-2) (OneLayer.coord 3 x))) ∧
      ∀ w : H (diskPair 3) 3, delta h (pushH 3 u' w) =
        delta h (pushH 3 (u ≫ transport p F (F.all p) v) w) := by
  obtain ⟨g,sub,start,finish⟩ := track
  let dsk := u ≫ transport p F (F.all p) v
  let a := sphereMap (k := 2) (base T') dsk
  have pa (x : Surface 2) : p (a.map x).val = g (x,0) := by
    rw [start]
    exact (F.projects _).trans (congrArg F.downstairs
      (Incidence.intersectionMatrix.2.1 T m u pu x))
  obtain ⟨b,pb,hb⟩ := Link.Double.transport hp a g sub pa
  let t := Link.Double.param 2 ≫ b
  have : ConnectedSpace (Surface 2) := surfaceConnected (by decide)
  obtain ⟨u',pu',eq⟩ := upperLift hp T' m' (fun x => (t.map x).val)
    (continuous_subtype_val.comp t.map.hom.continuous) (fun x => (pb x).trans (finish x))
  refine ⟨u',pu',fun w => ?_⟩
  have ht : sphereMap (k := 2) (base T') u' = t := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact fun x => Subtype.ext (eq x)
  obtain ⟨e,h₀⟩ := connectingDisk (k := 2) (inside T') h dsk w
  obtain ⟨e',h₁⟩ := connectingDisk (k := 2) (inside T') h u' w
  rw [ht] at h₁
  simp_rw [pushTwice] at hb
  exact h₁.trans ((hb _).trans h₀.symm)

theorem incidenceOfInsertion [ConnectedSpace E] {R : Type} [Ring R] (T : TwoLayer C 2) (p : E → C.W.X)
    (hp : regularCover p) (A : FiniteGL R n) (φ : R →+* RingOf (deckGroup p))
    (hA : MatrixRealizeSpec.incidence T p (A.val.map φ))
    (build : ∀ (i : Fin n ≃ {m // m ∈ T.lower.marks})
      (k : Fin n ≃ {m // m ∈ blocks T.upper}), ∃ T', Nonempty (Insertion T T' p i k)) :
    ∃ T' : TwoLayer C 2, MatrixRealizeSpec.incidence T' p
      ((blockGL (Nat.le_succ n) A).val.map φ) := by
  obtain ⟨i,k,h,c,u,z,w,hg,hc,hu,rows⟩ := hA
  obtain ⟨T',⟨J⟩⟩ := build i k
  let l := transport p J.F J.v J.a
  let r := transport p J.F (J.F.all p) J.v
  choose moved pm hm using fun j => moveUpper hp J.F J.v (J.sameHi j) J.h (u j) (hu j)
  let c' := Fin.snoc (α := fun _ => diskPair 2 ⟶ liftedPair p (range T'.upper.old) (base T'))
    (fun j => c j ≫ l) J.c
  let u' := Fin.snoc (α := fun _ => diskPair 3 ⟶ liftedPair p (range id) (range T'.upper.old))
    moved J.u
  let z' := Fin.snoc (α := fun _ => H (diskPair 2) 2) z J.z
  let w' := Fin.snoc (α := fun _ => H (diskPair 3) 3) w J.w
  refine ⟨T',J.lo,J.hi,J.h,c',u',z',w',?_,?_,?_,?_⟩
  · intro j
    cases j using Fin.lastCases <;> simp [z',w',hg,J.generators.1,J.generators.2]
  · intro j x
    cases j using Fin.lastCases with
    | last => simpa [c'] using J.lower x
    | cast j =>
      simp only [c', Fin.snoc_castSucc]
      exact (J.F.projects _).trans <| (congrArg J.F.downstairs (hc j x)).trans (J.sameLo j x)
  · intro j x
    cases j using Fin.lastCases with
    | last => simpa [u'] using J.upper x
    | cast j =>
      simp only [u', Fin.snoc_castSucc]
      exact pm j x
  · refine paddedRows A φ
      (fun a x => (rep (action p (MonoidHom.id _) (range T'.upper.old) (base T')) 2).asAlgebraHom a x)
      (by simp) (by simp)
      (fun j => pushH 2 (c' j) (z' j)) (fun j => delta J.h (pushH 3 (u' j) (w' j))) ?_ ?_
    · intro j
      simp only [u',w',c',z',Fin.snoc_castSucc]
      have nat := natural p J.F h J.h J.v J.a
      have eq : delta J.h (pushH 3 (u j ≫ r) (w j)) =
          pushH 2 l (delta h (pushH 3 (u j) (w j))) := by
        rw [show pushH 3 (u j ≫ r) = pushH 3 (u j) ≫ pushH 3 r from Functor.map_comp _ _ _]
        exact congrArg (fun t => t (pushH 3 (u j) (w j))) nat.symm
      rw [hm j, eq, show delta h (pushH 3 (u j) (w j)) = _ from rows j, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show pushH 2 (c b ≫ l) = pushH 2 (c b) ≫ pushH 2 l from Functor.map_comp _ _ _]
      exact linearTransport p J.F J.v J.a _ _
    · simpa [c',u',z',w'] using J.localBoundary

open TwoLevelSpec JointTopology.Homotopy
def detected {d : ℕ} {L N : HandleData.Closed.{0} d} (C : Cobordism L N) : Prop :=
  ∀ f : C(C.W.X,C.W.X), (∀ y, f (C.incoming.map y) = C.incoming.map y) →
    (ContinuousMap.id C.W.X).Homotopic f

theorem markedDetection (B : IncomingManifold) (D : HCobordism B)
    {L N : HandleData.Closed.{0} B.M.dim} {C : Cobordism L N}
    {a : B.M → L.X} {g : D.val.W → C.W.X}
    (hg : IsDiffeomorphism D.val.W.presentation C.W.smooth g)
    (base : g ∘ D.val.incoming.incl = C.incoming.map ∘ a) : detected C := by
  intro f fix
  obtain ⟨e,he⟩ := D.property.1
  obtain ⟨sg,r,sr,_,ir⟩ := hg
  let u : C(D.val.W,C.W.X) := ⟨g,continuous_iff_continuousAt.mpr (fun x => (sg x).1)⟩
  let v : C(C.W.X,D.val.W) := ⟨r,continuous_iff_continuousAt.mpr (fun x => (sr x).1)⟩
  let p := u.comp ((e.toFun.comp e.invFun).comp v)
  have hom : p.Homotopic (ContinuousMap.id C.W.X) := by
    have h := (ContinuousMap.Homotopic.refl u).comp
      (e.right_inv.comp (ContinuousMap.Homotopic.refl v))
    have eq : u.comp ((ContinuousMap.id D.val.W).comp v) = ContinuousMap.id C.W.X :=
      ContinuousMap.ext ir
    rw [eq] at h
    exact h
  have eq : f.comp p = p := by
    ext x
    change f (g (e.toFun _)) = g (e.toFun _)
    rw [he]
    have b (y) : g (D.val.incoming.incl y) = C.incoming.map (a y) := congrFun base _
    rw [b,fix]
  have h := (ContinuousMap.Homotopic.refl f).comp hom
  rw [eq] at h
  exact hom.symm.trans h

theorem birthAt (B : IncomingManifold) (D : HCobordism B)
    (x : B.M) (n : ℕ) (A : FiniteGL (RingOf (Pi1 B.M x)) n)
    (h : exhibits D x ⟨n,A⟩ false)
    (build : ∀ {L N : HandleData.Closed.{0} B.M.dim} {C : Cobordism L N}
      (T : TwoLayer C 2), Nonempty L.X → detected C →
      ∀ (i : Fin n ≃ {m // m ∈ T.lower.marks}) (k : Fin n ≃ {m // m ∈ blocks T.upper}),
        ∃ T', Nonempty (Linked T T' i k)) :
    exhibits D x ⟨n+1,blockGL (Nat.le_succ n) A⟩ false := by
  obtain ⟨L,N,C,T,a,b,f,sa,sb,sf,left,right,_,sc,hp,i,e,ei,bi,he,inc⟩ := h
  let p : HCover.Spec.Total (f (D.val.incoming.incl x)) → C.W.X := SubgroupCover.endpoint ⊥
  let φ := MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced)
  obtain ⟨T',res⟩ := incidenceOfInsertion T p hp A φ inc (by
    intro j k
    obtain ⟨T',⟨link⟩⟩ := build T ⟨a x⟩ (markedDetection B D (C := C) sf left) j k
    exact ⟨T',ofLink hp link⟩)
  exact ⟨L,N,C,T',a,b,f,sa,sb,sf,left,right,by simp,sc,hp,i,e,ei,bi,he,res⟩

end IndexGeometry.TOP08.MarkedStabilization

namespace IndexGeometry.TOP08.MarkedStabilization
open JointTopology HandleData SurgeryData Set Topology Filter SmoothManifolds
open JointTopology.ReorderData.Upper PairedLowerLinks PairedLowerSpec
open P202Specs.SpheresDisks
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
variable {d k q n : ℕ} {L M N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y M}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

open LowerFramedMeridians LowerFramedMeridians.Thick
open ReorderData.Lower (oneStep)
open JointTopology.Incidence
open LayerData

/-- A map of the intermediate stage extends over the body as soon as
its restriction to each attaching sphere extends over a disk. -/
theorem fillCells {A : HandleData.Closed.{0} d} {I : Cobordism A L}
    {C : Cobordism A M} (P : HandleLayer I.outgoing C.outgoing k q)
    (h : C(I.W.X,C.W.X))
    (fill : ∀ m : {m // m ∈ blocks P}, ∃ g : C(disk k,C.W.X),
      ∀ x : P202.Cellular.Sphere k, g (P202.Cellular.boundaryInclusion k x) =
        h (I.outgoing.map (m.val.1.a (⟨x.val,mem_sphere_zero_iff_norm.mp x.property⟩,⟨0,by simp⟩)))) :
    ∃ H : C(C.W.X,C.W.X), ∀ x, H (P.old x) = h x := by
  classical
  let ms := blocks P
  let J := {m // m ∈ ms}
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ : Finite J := ms.finite_toSet
  let _ := I.compact
  let _ : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let _ : CompactSpace (disk k) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨mark,_,K,ck,k0,k1,kfix⟩ := LayerRetract.layerMotion P (.inl I.compact)
  let A₀ := cells (W := I.W) P.old ms
  let incl : I.W.X → A₀ := fun x => ⟨P.old x,Or.inl (mem_range_self x)⟩
  let j : J → disk k → A₀ := fun m x =>
    ⟨m.val.2 (axis k q (OneLayer.coord k x)),Or.inr ⟨m.val,m.property,_,rfl,rfl⟩⟩
  have cj (m : J) : Continuous (j m) :=
    (((LayerRetract.cellTopology mark).1 _ m.property).1.continuous.comp
      (continuous_subtype_val.subtype_mk (fun x : disk k => (OneLayer.coord k x).property))).subtype_mk _
  let π := Sum.elim incl (fun v : J × disk k => j v.1 v.2)
  have cπ : Continuous π := by
    exact continuous_sum_dom.mpr ⟨mark.1.continuous.subtype_mk _,
      continuous_prod_of_discrete_left.mpr cj⟩
  have sur : Function.Surjective π := by
    rintro ⟨y,⟨x,rfl⟩ | ⟨m,hm,⟨v,w⟩,hw,rfl⟩⟩
    · exact ⟨.inl x,rfl⟩
    · let x : disk k := ⟨v.val,by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property⟩
      exact ⟨.inr (⟨m,hm⟩,x),Subtype.ext (congrArg m.2
        (Prod.ext rfl (Subtype.ext (show w.val = 0 from hw).symm)))⟩
  have quot := cπ.isClosedMap.isQuotientMap cπ sur
  choose g gb using fill
  let data := Sum.elim h (fun v : J × disk k => g v.1 v.2)
  have cd : Continuous data := continuous_sum_dom.mpr ⟨h.continuous,
    continuous_prod_of_discrete_left.mpr (fun m => (g m).continuous)⟩
  have cross (x) (m : J) (y : disk k) (e : incl x = j m y) :
      h x = g m y := by
    obtain ⟨hy,rfl⟩ := (((LayerRetract.cellTopology mark).1 _ m.property).2 x
      (OneLayer.coord k y)).mp (congrArg Subtype.val e)
    let z : P202.Cellular.Sphere k := ⟨y.val,mem_sphere_zero_iff_norm.mpr hy⟩
    exact (gb m z).symm
  have fac : Function.FactorsThrough data π := by
    rintro (x|⟨m,x⟩) (y|⟨l,y⟩) e
    · rw [show x = y from mark.1.injective (congrArg Subtype.val e)]
    · exact cross x l y e
    · exact (cross y m x e.symm).symm
    · have eq : m.val.2 (axis k q (OneLayer.coord k x)) =
          l.val.2 (axis k q (OneLayer.coord k y)) := congrArg Subtype.val e
      have same : m = l := by
        by_contra ne
        let rel := fun a b : Mark L C.W k q => Disjoint (range a.2) (range b.2)
        let : Std.Symm rel := ⟨fun _ _ hh => hh.symm⟩
        have pairs : ms.Pairwise rel := mark.2.2
        exact Set.disjoint_left.mp (pairs.forall m.property l.property
          (fun he => ne (Subtype.ext he))) ⟨_,eq⟩ (mem_range_self _)
      subst l
      have he := (mark.2.1 _ m.property).1.injective eq
      rw [show x = y from Subtype.ext (congrArg (fun u : Handle k q => u.1.val) he)]
  let π' : C(I.W.X ⊕ (J × disk k),A₀) := ⟨π,cπ⟩
  let D : C(I.W.X ⊕ (J × disk k),C.W.X) := ⟨data,cd⟩
  have qπ : IsQuotientMap π' := quot
  let H := qπ.lift D fac
  have he (x) : H (π x) = data x := DFunLike.congr_fun (qπ.lift_comp D fac) x
  let r : C(C.W.X,A₀) := ⟨fun y => ⟨K (1,y),k1 y⟩,
    (ck.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨H.comp r,fun x => ?_⟩
  have eq : r (P.old x) = π (.inl x) := Subtype.ext (kfix 1 _ (Or.inl (mem_range_self x)))
  exact (congrArg H eq).trans (he (.inl x))

/-- Collapse the product strip to its original face, retaining the
actual pointwise parameter on both sides. -/
theorem projectStrip {G : Face Y L} (ex : Extension F G f) (cp : CompactSpace W.X) :
    ∃ r : C(Y.X,W.X), (∀ x, r (f x) = x) ∧ (∀ x, r (G.map x) = F.map x) ∧
      ∃ h : C(unitInterval × Y.X,Y.X), (∀ x, h (0,x) = x) ∧ ∀ x, h (1,x) = f (r x) := by
  obtain ⟨emb,⟨K,cK,k0,k1,_⟩,_⟩ := LayerRetract.stripMotion ex (.inl cp)
  have ret : ∃ r : C(Y.X,W.X), (∀ x, r (f x) = x) ∧ ∀ x, r (G.map x) = F.map x := by
    cases ex with
    | skip => exact ⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩
    | strip G s bot top =>
      let _ := L.closed.1
      let _ := Y.smooth.topologicalManifold.hausdorff
      let g : C(W.X ⊕ (L.X × unitInterval),Y.X) :=
        ⟨Sum.elim s.old s.strip,emb.continuous.sumElim s.stripEmb.continuous⟩
      have hg : IsQuotientMap g := by
        apply g.continuous.isClosedMap.isQuotientMap g.continuous
        intro y
        have e : y ∈ range s.strip ∪ range s.old := by rw [s.cover]; trivial
        rcases e with ⟨p,rfl⟩ | ⟨p,rfl⟩
        · exact ⟨.inr p,rfl⟩
        · exact ⟨.inl p,rfl⟩
      let a : C(W.X ⊕ (L.X × unitInterval),W.X) := ⟨Sum.elim id (F.map ∘ Prod.fst),
        continuous_id.sumElim ((LowerFramedMeridians.faceEmbedding F).continuous.comp continuous_fst)⟩
      have cross (x y) (e : s.old x = s.strip y) : x = F.map y.1 := by
        rcases y with ⟨y,t⟩
        obtain rfl : t = 0 := (s.meet _).mp ⟨x,e⟩
        exact emb.injective (e.trans ((s.bottom y).trans (congrArg s.old (bot y))))
      have fac : Function.FactorsThrough a g := by
        rintro (x|x) (y|y) e
        · exact emb.injective e
        · exact cross x y e
        · exact (cross y x e.symm).symm
        · exact congrArg (F.map ∘ Prod.fst) (s.stripEmb.injective e)
      refine ⟨hg.lift a fac,fun x => DFunLike.congr_fun (hg.lift_comp a fac) (.inl x),?_⟩
      intro x
      rw [← top]
      exact DFunLike.congr_fun (hg.lift_comp a fac) (.inr (x,1))
  obtain ⟨r,rf,rg⟩ := ret
  let a : C(Y.X,Y.X) := ⟨fun y => K (1,y),cK.comp (continuous_const.prodMk continuous_id)⟩
  let b : C(Y.X,Y.X) := ⟨f ∘ r,emb.continuous.comp r.continuous⟩
  let h : (ContinuousMap.id Y.X).Homotopy a := ⟨⟨K,cK⟩,k0,fun _ => rfl⟩
  have eq : b.comp a = a := by
    ext x
    change f (r (K (1,x))) = K (1,x)
    obtain ⟨z,hz⟩ := k1 x
    rw [← hz,rf]
  let h' : a.Homotopy b := ((ContinuousMap.Homotopy.refl b).comp h.symm).cast eq rfl
  exact ⟨r,rf,rg,(h.trans h').toContinuousMap,(h.trans h').apply_zero,(h.trans h').apply_one⟩

open ReorderData.Lower (cylinderCollar carryCollar regularLayer)

/-- Choose a new representative for the incoming collar germ after
concatenating the two layers. -/
theorem present {A B : HandleData.Closed.{0} d} {I : Cobordism L A}
    {D : Cobordism L B} {C : Cobordism L N} (c : Cylinder I)
    (P : HandleLayer I.outgoing D.outgoing 2 (d+1-2))
    (U : HandleLayer D.outgoing C.outgoing 3 (d-2))
    (hp : P.old ∘ I.incoming.map = D.incoming.map)
    (hu : U.old ∘ D.incoming.map = C.incoming.map) :
    ∃ l : Collared C, ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < l.left.width ∧
      ∀ x (t : unitInterval) (s : Ico (0:ℝ) l.left.width), t.val ≤ δ →
        s.val = r * t.val → U.old (P.old (c.j (x,t))) = l.left.j (x,s) := by
  obtain ⟨b,bw,be⟩ := cylinderCollar c
  obtain ⟨l,lw,le⟩ := carryCollar (C := I) (D := D) b P.old hp (regularLayer P)
  obtain ⟨a,aw,ae⟩ := carryCollar (C := D) (D := C) l U.old hu (regularLayer U)
  obtain ⟨r,_,_⟩ := DCollar.disjoint C.outgoing C.incoming C.separate.symm
  refine ⟨⟨a,r⟩,1,a.width/2,one_pos,half_pos a.pos,?_,?_,?_⟩
  · exact (half_lt_self a.pos).le.trans (aw.trans (lw.trans bw.le))
  · rw [one_mul]; exact half_lt_self a.pos
  · intro x t s _ h
    let y : Ico (0:ℝ) l.width := ⟨s.val,s.property.1,s.property.2.trans_le aw⟩
    let z : Ico (0:ℝ) b.width := ⟨s.val,s.property.1,y.property.2.trans_le lw⟩
    rw [← be x z t (h.trans (one_mul _)),le x z y rfl]
    exact ae x y s rfl

variable {C : Cobordism L N} {T : TwoLayer C 2} {i : Fin n ≃ {m // m ∈ T.lower.marks}}

def LocalPair.lower (P : LocalPair T i) :
    HandleLayer T.initial.outgoing P.D.outgoing 2 (d+1-2) :=
  ⟨T.lower.dim,P.D.W,P.D.outgoing,_,P.marks,P.batch,id,.skip⟩

theorem LocalPair.lowerBase (P : LocalPair T i) :
    P.lower.old ∘ T.initial.incoming.map = P.D.incoming.map := by
  rw [← P.base,P.bottomMap]
  rfl

/-- Data needed after the pair is inserted. The old spheres may move
through the intermediate body and the old cut may move in the final
body. No agreement on the parametrizations of old upper disks is needed. -/
structure Reattached (P : LocalPair T i) (k : Fin n ≃ {m // m ∈ blocks T.upper}) where
  H : HandleLayer P.D.outgoing C.outgoing 3 (d-2)
  bottom : H.old ∘ P.D.incoming.map = C.incoming.map
  labels : Fin (n+1) ≃ {m // m ∈ blocks H}
  last : (labels (Fin.last n)).val.1 = P.link.b
  sphere : Fin n → C(Surface 2 × unitInterval,P.D.W.X)
  oldSphere : ∀ j (x : Surface 2), sphere j (x,0) =
    P.S.glue.old (T.lower.outgoing.map ((k j).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))
  newSphere : ∀ j (x : Surface 2), sphere j (x,1) =
    P.D.outgoing.map ((labels j.castSucc).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))

theorem Reattached.motion {P : LocalPair T i} {k : Fin n ≃ {m // m ∈ blocks T.upper}}
    (R : Reattached P k) (det : detected C) :
    ∃ h : C(C.W.X × unitInterval,C.W.X), (∀ y, h (y,0) = y) ∧
      (∀ y, h (T.upper.old y,1) ∈ range R.H.old) ∧
      (∀ y, h (T.upper.old (T.lower.afterStrip y),1) = R.H.old (P.S.glue.old y)) ∧
      ∀ x, h (T.upper.old (T.intermediate.outgoing.map x),1) =
        R.H.old (P.S.glue.old (T.lower.outgoing.map x)) := by
  obtain ⟨r,rf,rt,_⟩ := projectStrip T.lower.extension P.compact
  have mark := (LayerRetract.layerMotion R.H (.inl P.D.compact)).1
  let j : C(P.D.W.X,C.W.X) := ⟨R.H.old,mark.1.continuous⟩
  let f : C(T.intermediate.W.X,C.W.X) :=
    j.comp ((⟨P.S.glue.old,P.S.glue.oldEmb.continuous⟩ : C(T.lower.cut.X,P.D.W.X)).comp r)
  let z : C(P202.Cellular.Sphere 3,Surface 2) :=
    ⟨fun x => ⟨P202.Cellular.boundaryInclusion 3 x,mem_sphere_zero_iff_norm.mp x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  obtain ⟨u,hu⟩ := fillCells (I := T.intermediate) (C := C) T.upper f (by
    intro m
    obtain ⟨l,rfl⟩ := k.surjective m
    let b := R.labels l.castSucc
    have bc := (LayerRetract.cellTopology mark).1 _ b.property
    let v : C(disk 3,C.W.X) := ⟨fun x => b.val.2 (axis 3 (d-2) (OneLayer.coord 3 x)),
      bc.1.continuous.comp (continuous_subtype_val.subtype_mk
        (fun x : disk 3 => (OneLayer.coord 3 x).property))⟩
    let w : C(P202.Cellular.Sphere 3 × unitInterval,C.W.X) :=
      j.comp ((R.sphere l).comp ⟨fun p => (z p.1,unitInterval.symm p.2),by fun_prop⟩)
    have init (x : P202.Cellular.Sphere 3) : w (x,0) = v (P202.Cellular.boundaryInclusion 3 x) := by
      change R.H.old (R.sphere l (z x,unitInterval.symm 0)) = _
      rw [unitInterval.symm_zero,R.newSphere]
      exact (bc.2 _ (OneLayer.coord 3 (P202.Cellular.boundaryInclusion 3 x))).mpr
        ⟨(z x).property,rfl⟩
    obtain ⟨a,_,ab⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension 3 v w init
    refine ⟨⟨fun x => a (x,1),a.continuous.comp (continuous_id.prodMk continuous_const)⟩,?_⟩
    intro x
    refine (ab x 1).trans ?_
    change R.H.old (R.sphere l (z x,unitInterval.symm 1)) =
      R.H.old (P.S.glue.old (r (T.intermediate.outgoing.map _)))
    rw [unitInterval.symm_one,R.oldSphere,rt]
    rfl)
  have eq (y) : u (T.upper.old y) = R.H.old (P.S.glue.old (r y)) := hu y
  have fix (x) : u (C.incoming.map x) = C.incoming.map x := by
    have bh : T.upper.old (T.lower.afterStrip (P.bottom.map x)) = C.incoming.map x := by
      rw [P.bottomMap]
      exact (congrArg T.upper.old (congrFun T.lowerBase x)).trans (congrFun T.upperBase x)
    rw [← bh,eq,rf,bh]
    exact (congrArg R.H.old (congrFun P.base x)).trans (congrFun R.bottom x)
  obtain ⟨h⟩ := det u fix
  refine ⟨⟨fun p => h p.swap,h.continuous_toFun.comp continuous_swap⟩,h.apply_zero,?_,?_,?_⟩
  · exact fun y => ⟨_,((h.apply_one _).trans (eq y)).symm⟩
  · intro y
    exact (h.apply_one _).trans (by rw [eq,rf])
  · intro x
    exact (h.apply_one _).trans (by rw [eq,rt])

theorem Reattached.linked {P : LocalPair T i} {k : Fin n ≃ {m // m ∈ blocks T.upper}}
    (R : Reattached P k) (det : detected C) : ∃ T', Nonempty (Linked T T' i k) := by
  obtain ⟨l,hl⟩ := present T.cylinder P.lower R.H P.lowerBase R.bottom
  let T' : TwoLayer C 2 := ⟨l,T.initialLevel,P.middle,T.initial,T.cylinder,P.D,
    P.lower,R.H,P.lowerBase,R.bottom,hl⟩
  obtain ⟨h,h0,hv,hc,ht⟩ := R.motion det
  refine ⟨T',⟨h,h0,(fun x => h (x,1)),fun _ => rfl,?_,?_,P.j,R.labels,?_,?_,
    P.link.J,SHemisphere.edge P.r,P.link.t,P.link.motion,P.link.start,?_,?_,?_⟩⟩
  · rintro _ ⟨y,rfl⟩
    exact hv y
  · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,mem_range_self y,(hc _).symm⟩
  · intro j x
    let z := axis 2 (d+1-2) (OneLayer.coord 2 x)
    exact (hc ((i j).val.2 z)).trans
      (congrArg (fun m : Mark T.initialLevel P.D.W 2 (d+1-2) => R.H.old (m.2 z)) (P.previous j).symm)
  · intro j
    let g := (MatrixPairedTrace.upperInclusion T').comp (R.sphere j)
    refine ⟨g,fun y => ⟨_,rfl⟩,fun x => ?_,fun x => ?_⟩
    · exact (congrArg R.H.old (R.oldSphere j x)).trans (ht _).symm
    · exact congrArg R.H.old (R.newSphere j x)
  · intro x
    rw [R.last]
    exact P.link.finish x
  · intro x
    obtain ⟨y,hy⟩ := P.disk x
    exact ⟨y,(congrArg P.S.glue.old hy).trans (P.link.outerDisk x).symm⟩
  · intro x
    exact (P.link.innerDisk x).trans (congrFun P.fresh.symm _)

/-- It suffices to reattach after one of the constructed local pairs. -/
def reattachment : Prop :=
  ∀ {d : ℕ}, 5 ≤ d → ∀ {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C 2), Nonempty L.X →
    ∀ (n : ℕ) (i : Fin n ≃ {m // m ∈ T.lower.marks})
      (k : Fin n ≃ {m // m ∈ blocks T.upper}),
    ∃ P : LocalPair T i, Nonempty (Reattached P k)

theorem birthOfReattachment (build : reattachment) : MarkedStabilizationSpec.birthType := by
  intro B D hd x n A h
  apply birthAt B D x n A h
  intro L N C T ne det i k
  obtain ⟨_,⟨R⟩⟩ := build hd T ne n i k
  exact R.linked det

open private JointTopology.Surgery.outIff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
open ReorderData.Lower (diffeoProduct)

theorem carryStart {A B : HandleData.Closed.{0} d} {D : Cobordism A B}
    {a : Framing L k q} (S : Step F D.outgoing a)
    {g : D.W.X → Y.X} (hg : IsDiffeomorphism D.W.smooth Y.smooth g)
    (ran : range G.map = range (g ∘ D.outgoing.map)) :
    ∃ U : Step F G a, U.glue.old = g ∘ S.glue.old := by
  obtain ⟨op,sur⟩ := diffeoProduct (Y := D.W) (Z := Y) hg
  have bd (x) : g x ∈ boundary Y.smooth ↔ x ∈ boundary D.W.smooth :=
    ReorderData.Lower.regularBoundary
      (ReorderData.Lower.regularDiffeo (W := D.W) (Y := Y) hg x)
  obtain ⟨J,hJ,sep,cov⟩ := completeFace G (A := A) (g ∘ D.incoming.map)
    (op.1.isEmbedding.comp (faceEmbedding D.incoming))
    (fun x => (bd _).mpr (D.incoming.incl x).property)
    (fun x n s p z hz => (CollarMotion.facePlots D.incoming x n s p z hz).trans
      (op.2 _ n s (D.incoming.map ∘ p) z rfl)) (by
      intro x
      rw [ran,range_comp,Function.comp_apply,op.1.injective.mem_set_image]
      exact ReorderData.Lower.separateEnds D x) (by
      intro y hy hn
      obtain ⟨x,rfl⟩ := sur y
      rw [ran,range_comp,op.1.injective.mem_set_image] at hn
      rw [range_comp,op.1.injective.mem_set_image]
      by_contra h
      exact hn ((JointTopology.Surgery.outIff D x).mpr ⟨(bd _).mp hy,h⟩))
  let := D.compact
  let E : Cobordism A M :=
    ⟨Y,⟨sur.range_eq ▸ isCompact_range op.1.continuous⟩,J,G,sep,cov⟩
  exact carryLast (C := E) (D := D) S hg hJ.symm

/-- Prepend an upper step to a batch when its feet lift to disjoint
feet on the preceding level. -/
theorem prependBatch {A B : HandleData.Closed.{0} d} {D : Cobordism A B}
    [CompactSpace W.X] {a : Framing L k q} (S : Step F D.outgoing a)
    (loc : Localize.{0} d k q)
    {g : D.W.X → Y.X} {ls : List (Mark B Y k q)}
    (b : Batch D.outgoing k q G g ls) (φ : Framing B k q → Framing L k q)
    (lift : ∀ m ∈ ls, D.outgoing.map ∘ m.1.a = S.glue.old ∘ F.map ∘ (φ m.1).a ∧
      Disjoint (range (φ m.1).a) (range a.a)) :
    Realized F G (g ∘ S.glue.old) (ls.map (φ ∘ Prod.fst) ++ [a]) := by
  induction b with
  | start J g hg ran =>
    obtain ⟨U,old⟩ := carryStart (D := D) (G := J) S hg ran
    rw [← old]
    exact realizedBatch (oneStep U).handles
  | @add X N H g ls prev Y M G x y T tr ap loc' ih =>
    have first := lift _ List.mem_cons_self
    have prevLift (m) (hm : m ∈ ls) :
        D.outgoing.map ∘ m.1.a = S.glue.old ∘ F.map ∘ (φ m.1).a ∧
          Disjoint (range (φ m.1).a) (range a.a) :=
      lift _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
    have sep : separate (φ x) (ls.map (φ ∘ Prod.fst) ++ [a]) := by
      intro c hc
      rcases List.mem_append.mp hc with h|h
      · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
        apply Set.disjoint_left.mpr
        rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
        have eq : D.outgoing.map (m.1.a w) = D.outgoing.map (x.a z) :=
          (congrFun (prevLift m hm).1 w).trans
            ((congrArg (S.glue.old ∘ F.map) hw).trans (congrFun first.1 z).symm)
        exact Set.disjoint_left.mp (ap m hm) (mem_range_self z)
          ⟨w,(faceEmbedding D.outgoing).injective eq⟩
      · obtain rfl := List.mem_singleton.mp h
        exact first.2
    have trans : H.map ∘ y.a = (g ∘ S.glue.old) ∘ F.map ∘ (φ x).a :=
      tr.trans (congrArg (g ∘ ·) first.1)
    simpa only [List.map_cons,List.map_map,List.cons_append,Function.comp_def] using
      (ih prevLift).attach loc sep T trans


theorem footInj (w : Wall k q) (h : marked F f ms) :
    Function.Injective (fun m : {m // m ∈ ms} => m.val.1) := by
  intro x y he
  by_contra ne
  let rel := fun a b : Mark L Y k q => Disjoint (range a.2) (range b.2)
  let : Std.Symm rel := ⟨fun _ _ hh => hh.symm⟩
  have pairs : ms.Pairwise rel := h.2.2
  have mem (m : {m // m ∈ ms}) : f (F.map (m.val.1.a w)) ∈ range m.val.2 :=
    ⟨wall w,((h.2.1 _ m.property).2 _ _).mpr ⟨w,rfl,rfl⟩ |>.symm⟩
  have hx := mem x
  change x.val.1 = y.val.1 at he
  rw [he] at hx
  exact Set.disjoint_left.mp (pairs.forall x.property y.property
    (fun e => ne (Subtype.ext e))) hx (mem y)

theorem assignLabels {X Y Z : Type} {s : List X} {t : List Y} (r : X → Z) (p : Y → Z)
    (e : Fin n ≃ {x // x ∈ s}) (a : Z) (eq : t.map p = s.map r ++ [a])
    (hi : Function.Injective (fun j : Fin n => r (e j).val))
    (fresh : ∀ j, r (e j).val ≠ a)
    (unique : Function.Injective (fun y : {y // y ∈ t} => p y.val)) :
    ∃ l : Fin (n+1) ≃ {y // y ∈ t}, p (l (Fin.last n)).val = a ∧
      ∀ j : Fin n, p (l j.castSucc).val = r (e j).val := by
  let u := fun j : Fin n => r (e j).val
  let v : Fin (n+1) → Z := Fin.snoc u a
  have hv : Function.Injective v := Fin.snoc_injective_iff.mpr
    ⟨hi,by rintro ⟨j,hj⟩; exact fresh j hj⟩
  have last : v (Fin.last n) = a := by simp [v]
  have prev (j : Fin n) : v j.castSucc = r (e j).val := by simp [v,u]
  have ran (z) : z ∈ t.map p ↔ z ∈ range v := by
    rw [eq,List.mem_append,List.mem_singleton]
    constructor
    · rintro (h | rfl)
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
        exact ⟨_,(prev j).trans (congrArg (fun m => r m.val) hj)⟩
      exact ⟨_,last⟩
    · rintro ⟨j,rfl⟩
      cases j using Fin.lastCases with
      | last => exact Or.inr last
      | cast j => rw [prev]; exact Or.inl (List.mem_map_of_mem (e j).property)
  have get (j) : ∃ y : {y // y ∈ t}, p y.val = v j := by
    obtain ⟨y,hy,hp⟩ := List.mem_map.mp ((ran _).mpr (mem_range_self j))
    exact ⟨⟨y,hy⟩,hp⟩
  choose l hl using get
  refine ⟨Equiv.ofBijective l ⟨?_,?_⟩,(hl _).trans last,fun j => (hl _).trans (prev j)⟩
  · intro i j h
    apply hv
    rw [← hl,← hl,h]
  · intro y
    obtain ⟨j,hj⟩ := (ran _).mp (List.mem_map_of_mem y.property)
    exact ⟨j,unique ((hl j).trans hj)⟩

private theorem framingEq {a b : Framing L k q} (h : a.a = b.a) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem LiftedFeet.reattach (hd : 5 ≤ d) {P : LocalPair T i} (R : LiftedFeet P)
    (k : Fin n ≃ {m // m ∈ blocks T.upper}) : Nonempty (Reattached P k) := by
  let := P.D.compact
  obtain ⟨g,l,⟨batch⟩,feet,eq⟩ := prependBatch (D := T.intermediate) R.U
    (localizeOfSqueeze (squeeze (by decide) (by omega))) T.upper.handles R.φ R.lift
  let H : HandleLayer P.D.outgoing C.outgoing 3 (d-2) :=
    ⟨T.upper.dim,T.upper.cut,T.upper.outgoing,g,l,batch,T.upper.afterStrip,T.upper.extension⟩
  have bottom : H.old ∘ P.D.incoming.map = C.incoming.map := by
    funext x
    have hx : P.D.incoming.map x ∈ unused P.D.outgoing
        (T.upper.marks.map (R.φ ∘ Prod.fst) ++ [P.link.b]) :=
      ⟨(P.D.incoming.incl x).property,fun _ _ h => ReorderData.Lower.separateEnds P.D x
        (range_comp_subset_range _ _ h)⟩
    change T.upper.afterStrip (g _) = _
    rw [eq hx]
    exact (congrArg T.upper.old (congrFun R.base x)).trans (congrFun T.upperBase x)
  have mLift (m : {m // m ∈ blocks T.upper}) :
      T.intermediate.outgoing.map ∘ m.val.1.a =
        R.U.glue.old ∘ P.D.outgoing.map ∘ (R.φ m.val.1).a ∧
      Disjoint (range (R.φ m.val.1).a) (range P.link.b.a) := by
    obtain ⟨a,ha,h⟩ := List.mem_map.mp m.property
    rw [← h]
    exact R.lift a ha
  obtain ⟨s⟩ := Cancellation.StepCompare.RimAlignment.rimPoint (k := 3)
  let w : Wall 3 (d-2) := (s,⟨0,by simp⟩)
  have inj := footInj w (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1
  have uniq := footInj w (LayerRetract.layerMotion H (.inl P.D.compact)).1
  have listEq : (blocks H).map Prod.fst =
      (blocks T.upper).map (R.φ ∘ Prod.fst) ++ [P.link.b] := by
    simpa only [blocks,H,List.map_map,Function.comp_def] using feet
  obtain ⟨labels,last,prev⟩ := assignLabels (R.φ ∘ Prod.fst) Prod.fst k P.link.b listEq
    (by
      intro x y h
      apply k.injective
      apply inj
      change R.φ (k x).val.1 = R.φ (k y).val.1 at h
      have he := (mLift (k x)).1
      rw [h,← (mLift (k y)).1] at he
      exact framingEq (funext fun z => (faceEmbedding T.intermediate.outgoing).injective
        (congrFun he z)))
    (by
      intro x h
      have dis := (mLift (k x)).2
      change R.φ (k x).val.1 = P.link.b at h
      rw [h] at dis
      exact Set.disjoint_left.mp dis (mem_range_self w) (mem_range_self w)) uniq
  have motions (j : Fin n) : ∃ h : C(Surface 2 × unitInterval,P.D.W.X),
      (∀ x, h (x,0) = P.S.glue.old (T.lower.outgoing.map
        ((k j).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))) ∧
      ∀ x, h (x,1) = P.D.outgoing.map
        ((labels j.castSucc).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)) := by
    obtain ⟨a,ha,h⟩ := List.mem_map.mp (k j).property
    rw [prev,← h]
    exact R.motion a ha
  choose u u0 u1 using motions
  exact ⟨⟨H,bottom,labels,last,u,u0,u1⟩⟩


/-- Concatenate two tracks with the convention that time is the second
coordinate. Only the endpoint maps must agree. -/
private theorem joinTracks {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h g : C(X × unitInterval,Y)) (e : ∀ x, h (x,1) = g (x,0)) :
    ∃ u : C(X × unitInterval,Y), (∀ x, u (x,0) = h (x,0)) ∧ ∀ x, u (x,1) = g (x,1) := by
  let a : C(X,Y) := ⟨fun x => h (x,0),h.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let b : C(X,Y) := ⟨fun x => h (x,1),h.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let c : C(X,Y) := ⟨fun x => g (x,1),g.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let f : a.Homotopy b := ⟨⟨fun p => h p.swap,h.continuous.comp continuous_swap⟩,
    fun _ => rfl,fun _ => rfl⟩
  let v : b.Homotopy c := ⟨⟨fun p => g p.swap,g.continuous.comp continuous_swap⟩,
    fun x => (e x).symm,fun _ => rfl⟩
  let u := f.trans v
  exact ⟨⟨fun p => u p.swap,u.continuous_toFun.comp continuous_swap⟩,u.apply_zero,u.apply_one⟩

/-- Choose the patch above the exterior of the lower batch, clear it
at the upper level, and return the reattachment with the original labels. -/
theorem reattach : reattachment := by
  intro d hd L N C T hl n i k
  have ne : Nonempty T.initialLevel.X := by
    have ht : T.cylinder.j (hl.some,1) ∈ range T.initial.outgoing.map := by
      rw [← T.cylinder.top]
      exact mem_range_self hl.some
    exact ⟨ht.choose⟩
  obtain ⟨_,_,_,_,chart,_,_,above⟩ := roundInBatch hd T.lower.dim T.lower.handles ne
  obtain ⟨V,op,nv,sub,H,bot,miss,k',track⟩ := UpperFootClearance.clear hd T n k
    (range chart.chart) chart.product.1.isOpen_range (range_nonempty _)
  obtain ⟨l,hg⟩ := present T.cylinder T.lower H T.lowerBase bot
  let T₀ : TwoLayer C 2 := ⟨l,T.initialLevel,T.middle,T.initial,T.cylinder,T.intermediate,
    T.lower,H,T.lowerBase,bot,hg⟩
  obtain ⟨P,⟨feet⟩⟩ := LocalizedPairInsertion.insert hd T₀ hl i V op nv
    (fun m hm => (miss m hm).symm) (by
      intro y hy
      obtain ⟨z,hz⟩ := sub hy
      rw [← hz]
      exact above z)
  obtain ⟨R⟩ := feet.reattach hd k'
  -- T₀ retains all the data at and below the cut.
  let Q : LocalPair T i :=
    ⟨P.bottom,P.compact,P.bottomMap,P.sep,P.cov,P.middle,P.D,P.foot,P.S,P.base,
      P.marks,P.batch,P.j,P.fresh,P.previous,P.e,P.r,P.roundFoot,P.link,P.disk,
      P.disjoint,P.topLevel,P.top,P.U,P.upperBase⟩
  let f : C(T.middle.X,P.D.W.X) := ⟨P.S.glue.old ∘ T.lower.outgoing.map,
    P.S.glue.oldEmb.continuous.comp (faceEmbedding T.lower.outgoing).continuous⟩
  choose h h0 h1 using track
  have seam (j) (x : Surface 2) : (f.comp (h j)) (x,1) = R.sphere j (x,0) :=
    (congrArg f (h1 j x)).trans (R.oldSphere j x).symm
  choose u u0 u1 using fun j => joinTracks (f.comp (h j)) (R.sphere j) (seam j)
  exact ⟨Q,⟨R.H,R.bottom,R.labels,R.last,u,
    fun j x => (u0 j x).trans (congrArg f (h0 j x)),
    fun j x => (u1 j x).trans (R.newSphere j x)⟩⟩

/-- Geometric stabilization of the marked two-layer presentation by
one cancelling pair, including the case of an empty presentation. -/
theorem birth : MarkedStabilizationSpec.birthType :=
  birthOfReattachment reattach

end IndexGeometry.TOP08.MarkedStabilization

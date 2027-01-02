import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LowerBatchPair
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SMixedLowerSwap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SReorderUpper
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip

/-!
# Simultaneous attachments and reversal

The relative construction follows the gluing method of SUnitUpperGlue.
Here the right operand may already contain handles. Pull the incoming
collar back through its last step, shrink the rounding using smallMixed,
and lift the step through the gluing. This keeps the entire replacement.

In the forward direction this construction appends a handle after
absorbing an intervening cylinder. In reverse it inserts a dual handle
before all the old ones. The relation in Run tracks the coordinates on
which later feet depend, even when shrinking changes the interior maps.
Run.realize enforces the rounding locality of every Batch.add.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.LowerBatchPair
open Geometry JointTopology Set PairedLowerSpec
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks

variable {d k q n : ℕ} {L N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N}

open C3_1 C3_1.Time JointTopology.Surgery.TraceCharts SmoothManifolds
open JointTopology.ReorderData.Lower

/-- A cylinder whose two parametrizations agree pointwise with the
chosen copies of the level. -/
theorem initial (L : HandleData.Closed.{0} d) :
    ∃ (I : Cobordism L L) (c : Cylinder I), ∀ x, c.j (x,1) = I.outgoing.map x := by
  obtain ⟨B,hf,hg⟩ := exists_boundaryless_euclidean_smoothManifold L.smooth L.closed.2
  obtain ⟨S,hc⟩ := covers_exists B
  have hd : IsDiffeomorphism L.smooth B id := ⟨hf,id,hg,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨E,de,_⟩ := OrientationProducts.identity_differential_equiv L.smooth B hf hg
  have hp : Param L.smooth B id := ⟨hf,Function.injective_id,fun x =>
    (MapClasses.smooth_tangent_invariants L.smooth B id hf x _ (de x)).2.1.mpr (E x).injective⟩
  obtain ⟨F,G,ef,eg,dis,cov⟩ := makeEnds (A := L) (B := L) (bulkBody S)
    (Time.slice 0) (Time.slice 1) (hp.comp (slice_param hc 0)) (hp.comp (slice_param hc 1))
    (fun _ _ e => zero_ne_one (congrArg Prod.snd e)) (Time.boundary_eq hc)
  let prod : ProductCylinder L := ⟨S,cylPlots hc hd,Time.boundary_eq hc,G,eg⟩
  let := L.closed.1
  let I : Cobordism L L := ⟨bulkBody S,inferInstanceAs (CompactSpace (L.X × unitInterval)),F,G,dis,cov⟩
  exact ⟨I,⟨id,prod.initial,fun x => (congrFun ef x).symm,congrArg range eg.symm⟩,
    fun x => (congrFun eg x).symm⟩

/-- Replacing a trace's internal cylinder with an independently marked
one preserves its cut, block and rounding support. -/
theorem onInitial {I : Cobordism L L} (c : Cylinder I)
    (top : ∀ x, c.j (x,1) = I.outgoing.map x)
    {a : Framing L k q} {C : Cobordism L N} (T : Trace a C) :
    ∃ S : Step I.outgoing C.outgoing a,
      S.glue.old ∘ I.incoming.map = C.incoming.map ∧
      S.glue.block = T.step.glue.block ∧ S.glue.rounding.zone = T.step.glue.rounding.zone ∧
      S.endMap = T.step.endMap := by
  let := I.compact
  obtain ⟨g,hg,he⟩ := productIdentification (W := I.W) (Y := T.cylinder)
    c.product.1 c.product.2 T.product.1 T.product.2
  have tg : g ∘ I.outgoing.map = T.top.map := by
    funext x
    rw [Function.comp_apply,← top,he,T.level]
  obtain ⟨S,e,rest⟩ := changeSource T.step g hg tg
  refine ⟨S,?_,rest⟩
  funext x
  rw [e,Function.comp_apply,Function.comp_apply,← c.base,he,T.bottom]

theorem paired (a : Framing L k q) :
    ∃ (N : HandleData.Closed.{0} d) (C : Cobordism L N) (_ : Collared C)
      (I : Cobordism L L) (J : Cobordism N N) (c : Cylinder I) (u : Cylinder J)
      (S : Step I.outgoing C.outgoing a)
      (R : Step J.outgoing C.incoming (QuadraticTransport.exchanged S.endMap)),
      (∀ x, c.j (x,1) = I.outgoing.map x) ∧ (∀ x, u.j (x,1) = J.outgoing.map x) ∧
      (oneStep S).old ∘ I.incoming.map = C.incoming.map ∧
      (oneStep R).old ∘ J.incoming.map = C.outgoing.map ∧
      Disjoint (range C.incoming.map) S.glue.rounding.zone ∧ DualData.Restores S.endMap R.endMap := by
  obtain ⟨N,C,T,away,_⟩ := JointTopology.Surgery.trace a
  obtain ⟨I,c,tc⟩ := initial L
  obtain ⟨J,u,tu⟩ := initial N
  obtain ⟨S,es,_,zone,hs⟩ := onInitial c tc T
  refine ⟨N,C,T.collars,I,J,c,u,S,?_⟩
  rw [hs]
  obtain ⟨U,rest⟩ := JointTopology.Surgery.dualTrace T
  obtain ⟨R,er,_,_,hr⟩ := onInitial u tu U
  exact ⟨R,tc,tu,es,er,zone.symm ▸ away,hr.symm ▸ rest⟩

open QuadraticTransport DualData

/-- Labels specify the whole wall on each end, in the same index set. -/
structure Presented (C : Cobordism L N) (a : Fin n → Framing L k q)
    (b : Fin n → Framing N q k) where
  I : Cobordism L L
  c : Cylinder I
  top : ∀ x, c.j (x,1) = I.outgoing.map x
  j : I.W.X → C.W.X
  ms : List (Mark L C.W k q)
  batch : Batch I.outgoing k q C.outgoing j ms
  base : j ∘ I.incoming.map = C.incoming.map
  labels : Fin n ≃ {m // m ∈ ms}
  foot : ∀ i, (labels i).val.1 = a i
  freeEq : ∀ i z, C.outgoing.map ((b i).a z) = (labels i).val.2 (free z)

variable {M : HandleData.Closed.{0} d} {C : Cobordism L N}
  {a : Fin n → Framing L k q} {b : Fin n → Framing N q k}

theorem Presented.apart (P : Presented C a b) (x : Framing L k q)
    (h : ∀ i, Disjoint (range x.a) (range (a i).a)) :
    ∀ m ∈ P.ms, Disjoint (range x.a) (range m.1.a) := by
  intro m hm
  obtain ⟨i,hi⟩ := P.labels.surjective ⟨m,hm⟩
  have eq := P.foot i
  rw [hi] at eq
  change m.1 = a i at eq
  rw [eq]
  exact h i

theorem Presented.transport (P : Presented C a b) (x : Framing L k q)
    (h : ∀ i, Disjoint (range x.a) (range (a i).a)) :
    ∃ y : Framing N k q, C.outgoing.map ∘ y.a = P.j ∘ P.I.outgoing.map ∘ x.a ∧
      ∀ i, Disjoint (range y.a) (range (b i).a) := by
  obtain ⟨y,hy⟩ := liftFoot P.batch x (P.apart x h)
  refine ⟨y,hy,fun i => Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
  exact blockMissesFoot P.batch _ (P.labels i).property x
    (P.apart x h _ (P.labels i).property) z (free w)
    ((congrFun hy z).symm.trans ((congrArg C.outgoing.map hw.symm).trans (P.freeEq i w)))

/-- Shrink the support of the new rounding away from the entire earlier
blocks, preserving the replacement and the bottom marking. -/
theorem Presented.localize (P : Presented C a b) (x : Framing L k q)
    (h : ∀ i, Disjoint (range x.a) (range (a i).a))
    {y : Framing N k q} (hy : C.outgoing.map ∘ y.a = P.j ∘ P.I.outgoing.map ∘ x.a)
    {D : Cobordism L M} (S : Step C.outgoing D.outgoing y) :
    ∃ T : Step C.outgoing D.outgoing y, T.endMap = S.endMap ∧
      T.glue.old ∘ C.incoming.map = S.glue.old ∘ C.incoming.map ∧
      ∀ m ∈ P.ms, Disjoint (range (T.glue.old ∘ m.2)) T.glue.rounding.zone := by
  let := C.compact
  have diskCp (r : ℕ) : CompactSpace (HandleData.Disk r) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : HandleData.V r) 1
  let := diskCp k
  let := diskCp q
  let A := ⋃ i, range (P.labels i).val.2
  have cp : IsCompact A := isCompact_iUnion fun i =>
    isCompact_range (batchMark P.batch _ (P.labels i).property).1.continuous
  have miss : Disjoint A (range (C.outgoing.map ∘ y.a)) := by
    rw [hy]
    apply Set.disjoint_left.mpr
    intro v hv
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hv
    rintro ⟨z,hz⟩
    exact blockMissesFoot P.batch _ (P.labels i).property x
      (P.apart x h _ (P.labels i).property) z t hz
  obtain ⟨T,J,eq,_,_,chart,dis,fix,_⟩ := ReorderData.Mixed.smallMixed S A cp miss
  refine ⟨T,eq,funext fun v => fix _ (C.incoming.incl v).property (separateEnds C v),?_⟩
  intro m hm
  obtain ⟨i,hi⟩ := P.labels.surjective ⟨m,hm⟩
  apply dis.mono
  · rintro _ ⟨t,rfl⟩
    refine ⟨_,mem_iUnion.mpr ⟨i,?_⟩,rfl⟩
    rw [hi]
    exact mem_range_self t
  · rintro _ ⟨p,_,rfl⟩
    exact chart (mem_range_self p)

private theorem consLabels {X Y : Type} {ms : List X}
    (l : Fin n ≃ {m // m ∈ ms}) (u : Y) (f : X → Y)
    (inj : Function.Injective f) (ne : ∀ m ∈ ms, u ≠ f m) :
    ∃ e : Fin (n+1) ≃ {m // m ∈ u :: ms.map f},
      (e 0).val = u ∧ ∀ i, (e i.succ).val = f (l i).val := by
  let g : Fin (n+1) → {m // m ∈ u :: ms.map f} :=
    Fin.cons ⟨u,List.mem_cons_self⟩ fun i =>
      ⟨f (l i).val,List.mem_cons_of_mem _ (List.mem_map_of_mem (l i).property)⟩
  have zero : (g 0).val = u := by simp [g]
  have succ (i : Fin n) : (g i.succ).val = f (l i).val := by simp [g]
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩,zero,succ⟩
  · intro i j e
    have eq := congrArg Subtype.val e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rw [zero,succ] at eq
      exact (ne _ (l _).property eq).elim
    · rw [succ,zero] at eq
      exact (ne _ (l _).property eq.symm).elim
    · rw [succ,succ] at eq
      exact congrArg Fin.succ (l.injective (Subtype.ext (inj eq)))
  · rintro ⟨y,hy⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨0,Subtype.ext zero⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,hi⟩ := l.surjective ⟨x,hx⟩
    exact ⟨i.succ,Subtype.ext ((succ i).trans (congrArg (fun t => f t.val) hi))⟩

/-- Put an earlier free wall through the new replacement. -/
def carry {y : Framing N k q} (R : Replacement y M) (v : Framing N q k)
    (h : Disjoint (range y.a) (range v.a)) : Framing M q k :=
  pushFraming v (oldOpen R).smooth (fun _ hv => Set.disjoint_right.mp h hv)

theorem carry_eq {y : Framing N k q} {D : Cobordism L M}
    (S : Step C.outgoing D.outgoing y) (v : Framing N q k)
    (h : Disjoint (range y.a) (range v.a)) (z : Wall q k) :
    D.outgoing.map ((carry S.endMap v h).a z) = S.glue.old (C.outgoing.map (v.a z)) :=
  oldCoords S ⟨_,Set.disjoint_right.mp h (mem_range_self z)⟩

def nextRel (r : L.X → N.X → Prop) {y : Framing N k q} (R : Replacement y M)
    (u : L.X) (v : M.X) : Prop :=
  ∃ z : SurgeryData.complement y, r u z.val ∧ R.keep z = v

def Agrees (P : Presented C a b) (r : L.X → N.X → Prop) :=
  ∀ u v, r u v → C.outgoing.map v = P.j (P.I.outgoing.map u)

theorem Presented.append (P : Presented C a b) (x : Framing L k q) (w : Wall k q)
    (h : ∀ i, Disjoint (range x.a) (range (a i).a))
    {y : Framing N k q} (hy : C.outgoing.map ∘ y.a = P.j ∘ P.I.outgoing.map ∘ x.a)
    (hb : ∀ i, Disjoint (range y.a) (range (b i).a))
    {D : Cobordism L M} (S : Step C.outgoing D.outgoing y)
    (base : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ Q : Presented D (Fin.cons x a)
      (Fin.cons (exchanged S.endMap) (fun i => carry S.endMap (b i) (hb i))),
      ∀ r, Agrees P r → Agrees Q (nextRel r S.endMap) := by
  obtain ⟨T,eq,fix,loc⟩ := P.localize x h hy S
  let f : Mark L C.W k q → Mark L D.W k q := fun m => (m.1,T.glue.old ∘ m.2)
  have inj : Function.Injective f := by
    intro m m' e
    have first := congrArg Prod.fst e
    exact Prod.ext first
      (funext fun z => T.glue.oldEmb.injective (congrFun (congrArg Prod.snd e) z))
  have ne (m) (hm : m ∈ P.ms) : (x,T.glue.block) ≠ f m := by
    intro he
    have e : x = m.1 := congrArg Prod.fst he
    exact Set.disjoint_left.mp (P.apart x h m hm) (mem_range_self w) ⟨w,by rw [e]⟩
  obtain ⟨l,l0,ls⟩ := consLabels P.labels _ f inj ne
  refine ⟨⟨P.I,P.c,P.top,_,_,.add P.batch x y T hy (P.apart x h) loc,?_,l,?_,?_⟩,?_⟩
  · rw [Function.comp_assoc,P.base,fix,base]
  · intro i
    cases i using Fin.cases with
    | zero => rw [l0,Fin.cons_zero]
    | succ i => rw [ls,Fin.cons_succ]; exact P.foot i
  · intro i z
    cases i using Fin.cases with
    | zero =>
      rw [l0,Fin.cons_zero,← eq]
      exact T.newEnd z
    | succ i =>
      rw [ls,Fin.cons_succ,← eq,carry_eq T,P.freeEq]
      rfl

  · rintro r hr u _ ⟨z,hz,rfl⟩
    change D.outgoing.map (S.endMap.keep z) = T.glue.old (P.j (P.I.outgoing.map u))
    rw [← eq,T.oldEnd,hr _ _ hz]

theorem Presented.extend (P : Presented C a b) {r : L.X → N.X → Prop} (hr : Agrees P r)
    (x : Framing L k q) (w : Wall k q) (h : ∀ i, Disjoint (range x.a) (range (a i).a))
    {y : Framing N k q} (hy : ∀ z, r (x.a z) (y.a z))
    {D : Cobordism L M} (S : Step C.outgoing D.outgoing y)
    (base : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ (v : Fin (n+1) → Framing M q k) (Q : Presented D (Fin.cons x a) v),
      Agrees Q (nextRel r S.endMap) := by
  have tr : C.outgoing.map ∘ y.a = P.j ∘ P.I.outgoing.map ∘ x.a :=
    funext fun z => hr _ _ (hy z)
  obtain ⟨v,hv,hb⟩ := P.transport x h
  have ev : v = y := by
    have he : v.a = y.a := funext fun z => faceInj C.outgoing (congrFun (hv.trans tr.symm) z)
    cases v; cases y; congr
  subst v
  obtain ⟨Q,agree⟩ := P.append x w h tr hb S base
  exact ⟨_,Q,agree r hr⟩

/-- A sequence of actual relative steps. The relation records exactly
the level coordinates propagated through the kept parts. -/
inductive Run {d k q : ℕ} {L : HandleData.Closed.{0} d} :
    {n : ℕ} → {N : HandleData.Closed.{0} d} → Cobordism L N →
    (Fin n → Framing L k q) → (L.X → N.X → Prop) → Prop
  | start {I : Cobordism L L} (c : Cylinder I) (top : ∀ x, c.j (x,1) = I.outgoing.map x)
      (a : Fin 0 → Framing L k q) : Run I a Eq
  | step {n N C a r} (prev : @Run d k q L n N C a r)
      (x : Framing L k q) (h : ∀ i, Disjoint (range x.a) (range (a i).a))
      {y : Framing N k q} (hy : ∀ z, r (x.a z) (y.a z))
      {M : HandleData.Closed.{0} d} {D : Cobordism L M} (S : Step C.outgoing D.outgoing y)
      (base : S.glue.old ∘ C.incoming.map = D.incoming.map) :
      Run D (Fin.cons x a) (nextRel r S.endMap)
  | reorder {n N C a r} (prev : @Run d k q L n N C a r) (e : Equiv.Perm (Fin n)) :
      Run C (a ∘ e) r

theorem Run.realize {r : L.X → N.X → Prop} (p : Run C a r) (w : Wall k q) :
    ∃ (b : Fin n → Framing N q k) (P : Presented C a b), Agrees P r := by
  induction p with
  | @start I c top a =>
    let l : Fin 0 ≃ {m // m ∈ ([] : List (Mark L I.W k q))} :=
      ⟨Fin.elim0,fun m => False.elim (by simpa using m.property),fun i => i.elim0,
        fun m => False.elim (by simpa using m.property)⟩
    refine ⟨Fin.elim0,⟨I,c,top,id,[],.start I.outgoing id (identityDiffeo _) rfl,
      rfl,l,fun i => i.elim0,fun i => i.elim0⟩,?_⟩
    rintro x _ rfl
    rfl
  | step prev x h hy S base ih =>
    obtain ⟨_,P,hp⟩ := ih
    exact P.extend hp x w h hy S base
  | reorder prev e ih =>
    obtain ⟨b,P,hp⟩ := ih
    exact ⟨b ∘ e,⟨P.I,P.c,P.top,P.j,P.ms,P.batch,P.base,e.trans P.labels,
      fun i => P.foot (e i),fun i => P.freeEq (e i)⟩,hp⟩

open Topology
open private negPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

variable {A B : HandleData.Closed.{0} d}

/-- Relative gluing with smooth coordinates across the identified face. -/
structure Join (U : Cobordism A L) (V : Cobordism L N) (Z : Cobordism A N) where
  i : U.W.X → Z.W.X
  j : V.W.X → Z.W.X
  left : IsSmoothEmbedding U.W.smooth Z.W.smooth i
  right : IsSmoothEmbedding V.W.smooth Z.W.smooth j
  ip : ∀ x, matchesAt (charts U.W.smooth) (charts Z.W.smooth) i x
  jp : ∀ x, matchesAt (charts V.W.smooth) (charts Z.W.smooth) j x
  bot : Z.incoming.map = i ∘ U.incoming.map
  top : Z.outgoing.map = j ∘ V.outgoing.map
  meet : ∀ x y, i x = j y ↔ ∃ z, U.outgoing.map z = x ∧ V.incoming.map z = y
  sur : Function.Surjective (Sum.elim i j)
  l : Collar L.smooth U.W U.outgoing.map
  r : Collar L.smooth V.W V.incoming.map
  seam : L.X × Ioo (-l.width) r.width → Z.W.X
  prod : openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts Z.W.smooth) seam
  neg : ∀ p (h : p.2.val ≤ 0), seam p =
    i (l.j (p.1,⟨-p.2.val,neg_nonneg.mpr h,by simpa using neg_lt_neg p.2.property.1⟩))
  pos : ∀ p (h : 0 ≤ p.2.val), seam p = j (r.j (p.1,⟨p.2.val,h,p.2.property.2⟩))

variable {U : Cobordism A L} {V : Cobordism L N} {Z : Cobordism A N}

theorem joinAt (U : Cobordism A L) (V : Cobordism L N)
    (l : Collar L.smooth U.W U.outgoing.map) (r : Collar L.smooth V.W V.incoming.map) :
    ∃ (Z : Cobordism A N) (J : Join U V Z), J.l = l ∧ J.r = r := by
  let H : GlueData.Input d := ⟨U.W,V.W,U.compact,V.compact,L,L,U.outgoing,V.incoming,
    l,r,id,identityDiffeo L.toBody⟩
  obtain ⟨Q⟩ := DGlue.topology H
  obtain ⟨S,_,bd,left,right,patch⟩ := DGlue.gluedAtlas Q
  have le := DGlue.embeddingOfMatches Q.left (DGlue.smoothOfMatches Q.left.continuous left) left
  have re := DGlue.embeddingOfMatches Q.right (DGlue.smoothOfMatches Q.right.continuous right) right
  let T : Body (d+1) := ⟨Q.Y,.halfSpace,S⟩
  have cov : JointTopology.boundary S =
      range (Q.i ∘ U.incoming.map) ∪ range (Q.j ∘ V.outgoing.map) := by
    rw [bd,range_comp,range_comp]
    exact congrArg₂ (· ∪ ·) (congrArg (Q.i '' ·) (C3_1.unused U))
      (congrArg (Q.j '' ·) (C3_1.unused (C3_1.swap V)))
  have dis (x y) : Q.i (U.incoming.map x) ≠ Q.j (V.outgoing.map y) := by
    intro h
    obtain ⟨z,hz,_⟩ := (Q.meet _ _).mp h
    exact separateEnds U x ⟨z,hz⟩
  obtain ⟨F,G,hF,hG,sep,all⟩ := C3_1.makeEnds T _ _
    ((faceParam U.incoming).comp (paramEmb le)) ((faceParam V.outgoing).comp (paramEmb re)) dis cov
  exact ⟨⟨T,Q.compact,F,G,sep,all⟩,
    ⟨Q.i,Q.j,le,re,left,right,hF,hG,Q.meet,Q.quotient.surjective,l,r,Q.seam,patch,Q.minus,Q.plus⟩,
    rfl,rfl⟩

def flipBand (l r : ℝ) : Ioo (-r) l ≃ₜ Ioo (-l) r where
  toFun t := ⟨-t.val,neg_lt_neg t.property.2,by simpa using neg_lt_neg t.property.1⟩
  invFun t := ⟨-t.val,neg_lt_neg t.property.2,by simpa using neg_lt_neg t.property.1⟩
  left_inv t := Subtype.ext (neg_neg _)
  right_inv t := Subtype.ext (neg_neg _)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

def Join.reverse (J : Join U V Z) : Join (turn V) (turn U) (turn Z) := by
  let e := (Homeomorph.refl L.X).prodCongr (flipBand J.l.width J.r.width)
  refine ⟨J.j,J.i,J.right,J.left,J.jp,J.ip,J.top,J.bot,?_,?_,J.r,J.l,J.seam ∘ e,?_,?_,?_⟩
  · intro x y
    rw [eq_comm,J.meet]
    exact exists_congr fun _ => and_comm
  · intro z
    obtain ⟨x,rfl⟩ := J.sur z
    cases x with
    | inl x => exact ⟨.inr x,rfl⟩
    | inr x => exact ⟨.inl x,rfl⟩
  · refine ⟨J.prod.1.comp e.isOpenEmbedding,?_⟩
    intro z n s g t ht
    refine Iff.trans ?_ (J.prod.2 _ n s (e ∘ g) t (congrArg e ht))
    exact and_congr Iff.rfl (negPlot Subtype.val (Prod.snd ∘ g) t)
  · intro p h
    exact J.pos (e p) (neg_nonneg.mpr h)
  · intro p h
    refine (J.neg (e p) (neg_nonpos.mpr h)).trans ?_
    exact congrArg (J.i ∘ J.l.j) (Prod.ext rfl (Subtype.ext (neg_neg _)))

theorem Join.emb (J : Join U V Z) : IsEmbedding J.j := by
  obtain ⟨e,he⟩ := J.right.2.2.2
  rw [show J.j = Subtype.val ∘ e from (funext he).symm]
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

theorem Join.absorb {I : Cobordism L L} {X : Cobordism A L} (J : Join U I X)
    (c : Cylinder I) (top : ∀ u, c.j (u,1) = I.outgoing.map u) :
    ∃ f, IsDiffeomorphism U.W.smooth X.W.smooth f ∧ f ∘ U.outgoing.map = X.outgoing.map ∧
      f ∘ U.incoming.map = X.incoming.map := by
  let := U.compact
  let := L.closed.1
  have endEq (z) : (J.j ∘ c.j) (z,1) = X.outgoing.map z := by
    rw [Function.comp_apply,top,J.top]; rfl
  have base (z) : (J.j ∘ c.j) (z,0) = J.i (U.outgoing.map z) :=
    ((J.meet _ _).mpr ⟨z,rfl,(c.base z).symm⟩).symm
  have meet (p : L.X × unitInterval) : (J.j ∘ c.j) p ∈ range J.i ↔ p.2 = 0 := by
    rcases p with ⟨z,t⟩
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨u,_,hu⟩ := (J.meet _ _).mp h
      exact congrArg Prod.snd (c.product.1.1.injective (hu.symm.trans (c.base u).symm))
    · rintro rfl
      exact ⟨_,(base z).symm⟩
  have cover : range (J.j ∘ c.j) ∪ range J.i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨p,rfl⟩ := J.sur x
    cases p with
    | inl y => exact Or.inr ⟨y,rfl⟩
    | inr y =>
      obtain ⟨v,rfl⟩ := c.product.2 y
      exact Or.inl ⟨v,rfl⟩
  have bd (p : L.X × unitInterval) :
      (J.j ∘ c.j) p ∈ JointTopology.boundary X.W.smooth ↔ p.2 = 1 := by
    rcases p with ⟨z,t⟩
    constructor
    · intro h
      let x : JointTopology.boundary X.W.smooth := ⟨_,h⟩
      have m : x ∈ range X.incoming.incl ∪ range X.outgoing.incl := X.cover.symm ▸ mem_univ _
      rcases m with ⟨u,e⟩|⟨u,e⟩
      · have he : X.incoming.map u = J.j (c.j (z,t)) := congrArg Subtype.val e
        rw [J.bot] at he
        obtain ⟨v,hv,_⟩ := (J.meet _ _).mp he
        exact (separateEnds U u ⟨v,hv⟩).elim
      · have he : X.outgoing.map u = J.j (c.j (z,t)) := congrArg Subtype.val e
        rw [J.top] at he
        exact congrArg Prod.snd (c.product.1.1.injective
          ((J.right.2.1 he).symm.trans (top u).symm))
    · rintro rfl
      rw [endEq]
      exact (X.outgoing.incl z).property
  let s : Layer U.W X.W L := ⟨J.i,U.outgoing.incl,U.outgoing.components,
    (faceParam U.outgoing).embedding,J.left,J.j ∘ c.j,J.emb.comp c.product.1.1.isEmbedding,
    fun _ n s f x _ => (c.product.1.2 _ n s f x rfl).trans
      (J.jp _ n s (c.j ∘ f) x rfl),base,meet,cover,bd⟩
  obtain ⟨g,hg,eg,h⟩ := JointTopology.Surgery.Strip.absorb JointTopology.Surgery.Strip.signedExistence
    (F := U.outgoing) (J := X.outgoing) (.strip _ s (fun _ => rfl) endEq)
  refine ⟨g,hg,eg,funext fun x => (h _ ?_).trans (congrFun J.bot x).symm⟩
  change (J.i ∘ U.incoming.map) x ∈ _
  rw [← J.bot]
  exact (X.incoming.incl x).property

open Filter

theorem Join.quot (J : Join U V Z) : IsQuotientMap (Sum.elim J.i J.j) := by
  let := U.compact
  let := V.compact
  let := Z.W.smooth.topologicalManifold.hausdorff
  exact IsQuotientMap.of_surjective_continuous J.sur
    (J.reverse.emb.continuous.sumElim J.emb.continuous)

theorem Join.near (J : Join U V Z) (x) (h : x ∉ range V.incoming.map) :
    range J.j ∈ 𝓝 (J.j x) := by
  let := U.compact
  let := Z.W.smooth.topologicalManifold.hausdorff
  have hx : J.j x ∉ range J.i := by
    rintro ⟨y,hy⟩
    obtain ⟨z,_,e⟩ := (J.meet _ _).mp hy
    exact h ⟨z,e⟩
  have c : IsClosed (range J.i) := (isCompact_range (show Continuous J.i from J.reverse.emb.continuous)).isClosed
  filter_upwards [c.isOpen_compl.mem_nhds hx] with y hy
  obtain ⟨p,rfl⟩ := J.sur y
  cases p with
  | inl t => exact (hy (mem_range_self t)).elim
  | inr t => exact mem_range_self t

theorem Join.post {T : Type} [TopologicalSpace T] (J : Join U V Z)
    {p : Plots T} {f : T → V.W.X} (hf : openProduct p (charts V.W.smooth) f)
    (off : ∀ t, f t ∉ range V.incoming.map) :
    openProduct p (charts Z.W.smooth) (J.j ∘ f) := by
  refine ⟨⟨J.emb.comp hf.1.isEmbedding,?_⟩,fun z n s g x hx =>
    (hf.2 z n s g x hx).trans (J.jp _ n s (f ∘ g) x rfl)⟩
  rw [range_comp,isOpen_iff_mem_nhds]
  rintro _ ⟨x,⟨t,rfl⟩,rfl⟩
  rw [← J.emb.map_nhds_of_mem _ (J.near _ (off t))]
  exact image_mem_map (hf.1.isOpen_range.mem_nhds (mem_range_self t))

section Lift
variable {X : Cobordism A M} {D : Cobordism L M} {y : Framing N k q}
    (S : Step V.outgoing D.outgoing y) (J : Join U V Z) (Q : Join U D X)

structure Square where
  P : Pushout Z.W X.W (Z.outgoing.map ∘ y.a)
  left : ∀ x, P.old (J.i x) = Q.i x
  right : ∀ x, P.old (J.j x) = Q.j (S.glue.old x)
  block : P.block = Q.j ∘ S.glue.block

theorem squareExists (base : S.glue.old ∘ V.incoming.map = D.incoming.map) :
    Nonempty (Square S J Q) := by
  let f := Sum.elim Q.i (Q.j ∘ S.glue.old)
  let g := Sum.elim J.i J.j
  have cross (x t) : Q.i x = Q.j (S.glue.old t) ↔ J.i x = J.j t := by
    rw [Q.meet,J.meet,← base]
    simp only [Function.comp_apply,S.glue.oldEmb.injective.eq_iff]
  have kernel (v w) : f v = f w ↔ g v = g w := by
    cases v <;> cases w
    · exact Q.left.2.1.eq_iff.trans J.left.2.1.eq_iff.symm
    · exact cross _ _
    · exact eq_comm.trans ((cross _ _).trans eq_comm)
    · exact (Q.right.2.1.comp S.glue.oldEmb.injective).eq_iff.trans J.right.2.1.eq_iff.symm
  choose s hs using J.sur
  let i := f ∘ s
  have ei : i ∘ g = f := funext fun v => (kernel _ _).mpr (hs _)
  have hi (x) : i (J.i x) = Q.i x := congrFun ei (.inl x)
  have hj (x) : i (J.j x) = Q.j (S.glue.old x) := congrFun ei (.inr x)
  let := Z.compact
  let := X.W.smooth.topologicalManifold.hausdorff
  have cont : Continuous i := J.quot.continuous_iff.mpr (ei.symm ▸
    (show Continuous f from Q.reverse.emb.continuous.sumElim
      (Q.emb.continuous.comp S.glue.oldEmb.continuous)))
  have emb := (cont.isClosedEmbedding (show Function.Injective i from fun x t h =>
    (hs x).symm.trans (((kernel _ _).mp h).trans (hs t)))).isEmbedding
  have be := Q.emb.comp S.glue.blockEmb
  refine ⟨⟨⟨i,_,emb,be,?_,?_⟩,hi,hj,rfl⟩⟩
  · intro x p
    constructor
    · intro h
      obtain ⟨v,rfl⟩ := J.sur x
      cases v with
      | inl t =>
        obtain ⟨u,_,hu⟩ := (Q.meet _ _).mp ((hi t).symm.trans h)
        obtain ⟨z,hz,_⟩ := (S.glue.meet _ _).mp ((congrFun base u).trans hu)
        exact (separateEnds V u ⟨_,hz⟩).elim
      | inr t =>
        obtain ⟨z,hz,e⟩ := (S.glue.meet _ _).mp (Q.right.2.1 ((hj t).symm.trans h))
        exact ⟨z,(congrFun J.top _).trans (congrArg J.j hz),e⟩
    · rintro ⟨z,rfl,rfl⟩
      rw [Function.comp_apply,J.top,Function.comp_apply,hj]
      exact congrArg Q.j ((S.glue.meet _ _).mpr ⟨z,rfl,rfl⟩)
  · have cp (r : ℕ) : CompactSpace (HandleData.Disk r) :=
      isCompact_iff_compactSpace.mp (by
        simpa [Metric.closedBall] using! isCompact_closedBall (0 : HandleData.V r) 1)
    let := cp k
    let := cp q
    apply IsQuotientMap.of_surjective_continuous _ (cont.sumElim be.continuous)
    intro t
    obtain ⟨v,rfl⟩ := Q.sur t
    cases v with
    | inl x => exact ⟨.inl (J.i x),hi x⟩
    | inr x =>
      obtain ⟨u,rfl⟩ := S.glue.quotientMap.surjective x
      cases u with
      | inl v => exact ⟨.inl (J.j v),hj v⟩
      | inr p => exact ⟨.inr p,rfl⟩

theorem Join.boundary_iff (x) (hx : x ∉ range V.incoming.map) :
    J.j x ∈ JointTopology.boundary Z.W.smooth ↔ x ∈ JointTopology.boundary V.W.smooth := by
  have a : J.j x ∉ range Z.incoming.map := by
    rw [J.bot]
    rintro ⟨u,hu⟩
    obtain ⟨z,hz,_⟩ := (J.meet _ _).mp hu
    exact separateEnds U u ⟨z,hz⟩
  have e := Set.ext_iff.mp (C3_1.unused (C3_1.swap Z)) (J.j x)
  have h := Set.ext_iff.mp (C3_1.unused (C3_1.swap V)) x
  change J.j x ∈ JointTopology.boundary Z.W.smooth \ range Z.incoming.map ↔
    J.j x ∈ range Z.outgoing.map at e
  change x ∈ JointTopology.boundary V.W.smooth \ range V.incoming.map ↔
    x ∈ range V.outgoing.map at h
  rw [J.top,range_comp,J.right.2.1.mem_set_image] at e
  simpa only [Set.mem_sdiff,a,hx,not_false_eq_true,and_true] using e.trans h.symm

variable {S J Q} (H : Square S J Q)
    (base : S.glue.old ∘ V.incoming.map = D.incoming.map)
    (away : ∀ p, S.glue.rounding.chart p ∉ range D.incoming.map)

include base away in
theorem leftAway (p) : S.glue.rounding.left p ∉ range V.incoming.map := by
  rintro ⟨u,hu⟩
  have e := S.glue.rounding.oldChart p
  exact away _ ⟨u,(congrFun base u).symm.trans ((congrArg S.glue.old hu).trans e)⟩

def Square.rounding (base : S.glue.old ∘ V.incoming.map = D.incoming.map)
    (away : ∀ p, S.glue.rounding.chart p ∉ range D.incoming.map) : Rounding H.P where
  radius := S.glue.rounding.radius
  support := S.glue.rounding.support
  pos := S.glue.rounding.pos
  small := S.glue.rounding.small
  graph := S.glue.rounding.graph
  smooth := S.glue.rounding.smooth
  domain := S.glue.rounding.domain
  shape := S.glue.rounding.shape
  change := S.glue.rounding.change
  fixed := S.glue.rounding.fixed
  chart := Q.j ∘ S.glue.rounding.chart
  product := Q.post S.glue.rounding.product away
  left := J.j ∘ S.glue.rounding.left
  right := S.glue.rounding.right
  leftProduct := J.post S.glue.rounding.leftProduct (leftAway base away)
  rightProduct := S.glue.rounding.rightProduct
  leftFace p := (J.boundary_iff _ (leftAway base away p)).trans (S.glue.rounding.leftFace p)
  rightWall := S.glue.rounding.rightWall
  rightFree := S.glue.rounding.rightFree
  center := S.glue.rounding.center
  oldChart p := (H.right _).trans (congrArg Q.j (S.glue.rounding.oldChart p))
  blockChart p := (congrFun H.block _).trans (congrArg Q.j (S.glue.rounding.blockChart p))

theorem Square.zone (t) (ht : t ∈ S.glue.rounding.zone) :
    Q.j t ∈ (H.rounding base away).zone := by
  obtain ⟨p,hp,rfl⟩ := ht
  exact ⟨p,hp,rfl⟩

theorem Square.patch (z) (hz : H.P.old ((Z.outgoing.map ∘ y.a) z) ∉
    (H.rounding base away).zone) : signedPatch H.P z := by
  rw [Function.comp_apply,congrFun J.top (y.a z),Function.comp_apply,H.right] at hz
  have no := separateEnds (turn V) (y.a z)
  have no' : S.glue.old (V.outgoing.map (y.a z)) ∉ range D.incoming.map := by
    rw [← base,range_comp,S.glue.oldEmb.injective.mem_set_image]
    exact no
  have closed {E : HandleData.Closed.{0} d} (B : Cobordism L E) :
      IsClosed (range B.incoming.map) := by
    let := L.closed.1
    let := B.W.smooth.topologicalManifold.hausdorff
    exact (isCompact_range (faceEmbedding B.incoming).continuous).isClosed
  obtain ⟨O,r,op,mem,hr,sub,j,l,g,hj,hl,hg,lo,jo,center,sides⟩ :=
    ReorderData.Upper.shrinkSigned _ z (S.glue.glue z (fun h => hz (H.zone base away _ h)))
      ((closed V).isOpen_compl.mem_nhds no) ((closed D).isOpen_compl.mem_nhds no')
  refine ⟨O,r,op,mem,hr,sub,Q.j ∘ j,J.j ∘ l,g,Q.post hj jo,J.post hl lo,hg,?_,?_⟩
  · intro p t
    rw [J.top]
    exact ⟨congrArg J.j (center p t).1,(center p t).2⟩
  · intro p t ht
    obtain ⟨e,b⟩ := sides p t ht
    exact ⟨(congrArg Q.j e).trans (H.right _).symm,
      fun s hs => (congrArg Q.j (b s hs)).trans (congrFun H.block _).symm⟩

private theorem testChart {T : Type} {p : T → W.X} {f : W.X → Y.X}
    (hf : IsEmbedding f) (t : T) (near : range p ∈ 𝓝 (p t))
    (test : ∀ n (s : Set (ModelData.Euclidean n)) (u : s → T) (z : s), p (u z) = p t →
      (charts W.smooth s (p ∘ u) z ↔ charts Y.smooth s (f ∘ p ∘ u) z)) :
    matchesAt (charts W.smooth) (charts Y.smooth) f (p t) := by
  classical
  intro n s v z hv
  let : Nonempty T := ⟨t⟩
  let u := Function.invFun p ∘ v
  have iff (cv : ContinuousAt v z) :
      charts W.smooth s v z ↔ charts Y.smooth s (f ∘ v) z := by
    have h : p ∘ u =ᶠ[𝓝 z] v := by
      filter_upwards [cv.eventually (show range p ∈ 𝓝 (v z) by rw [hv]; exact near)] with x hx
      exact Function.invFun_eq hx
    exact (DGlue.chartsCongr _ h).symm.trans ((test _ s u z (h.eq_of_nhds.trans hv)).trans
      (DGlue.chartsCongr _ (h.fun_comp f)))
  exact ⟨fun h => (iff h.1).mp h,fun h => (iff (hf.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

theorem Square.seamMatches (el : J.l = Q.l) (le : J.r.width ≤ Q.r.width)
    (same : ∀ u (s : Ico (0:ℝ) J.r.width) (t : Ico (0:ℝ) Q.r.width),
      s.val = t.val → S.glue.old (J.r.j (u,s)) = Q.r.j (u,t)) (u : L.X) :
    matchesAt (charts Z.W.smooth) (charts X.W.smooth) H.P.old (J.i (U.outgoing.map u)) := by
  let inc : L.X × Ioo (-J.l.width) J.r.width → L.X × Ioo (-Q.l.width) Q.r.width :=
    fun p => (p.1,⟨p.2.val,by rw [← el]; exact p.2.property.1,p.2.property.2.trans_le le⟩)
  have e : H.P.old ∘ J.seam = Q.seam ∘ inc := by
    funext p
    rcases le_total p.2.val 0 with h|h
    · rw [Function.comp_apply,Function.comp_apply,J.neg p h,Q.neg (inc p) h,H.left]
      apply congrArg Q.i
      have coincide (c b : Collar L.smooth U.W U.outgoing.map) (e : c = b)
          (s : Ico (0:ℝ) c.width) (t : Ico (0:ℝ) b.width) (h : s.val = t.val) :
          c.j (p.1,s) = b.j (p.1,t) := by subst b; rw [Subtype.ext h]
      exact coincide _ _ el _ _ rfl
    · rw [Function.comp_apply,Function.comp_apply,J.pos p h,Q.pos (inc p) h,H.right]
      exact congrArg Q.j (same _ _ _ rfl)
  let t : L.X × Ioo (-J.l.width) J.r.width := (u,⟨0,neg_lt_zero.mpr J.l.pos,J.r.pos⟩)
  have at0 : J.seam t = J.i (U.outgoing.map u) := by
    rw [J.neg t le_rfl]
    apply congrArg J.i
    refine Eq.trans ?_ (J.l.base u)
    exact congrArg J.l.j (Prod.ext rfl (Subtype.ext (neg_zero : -(0:ℝ) = 0)))
  rw [← at0]
  apply testChart (W := Z.W) (Y := X.W) (p := J.seam) H.P.oldEmb t
    (J.prod.1.isOpen_range.mem_nhds (mem_range_self _))
  intro n s v z _
  rw [← Function.comp_assoc,e]
  exact (J.prod.2 _ n s v z rfl).symm.trans (Q.prod.2 _ n s (inc ∘ v) z rfl)

theorem Square.original
    (seam : ∀ u, matchesAt (charts Z.W.smooth) (charts X.W.smooth) H.P.old (J.i (U.outgoing.map u)))
    (x : Z.W.X) (hx : H.P.old x ∉ (H.rounding base away).zone)
    (ha : x ∉ range (Z.outgoing.map ∘ y.a)) :
    matchesAt (charts Z.W.smooth) (charts X.W.smooth) H.P.old x := by
  obtain ⟨v,rfl⟩ := J.sur x
  cases v with
  | inl t =>
    by_cases ht : t ∈ range U.outgoing.map
    · obtain ⟨z,rfl⟩ := ht
      exact seam z
    apply testChart (W := Z.W) (Y := X.W) (p := J.i) H.P.oldEmb t (J.reverse.near _ ht)
    intro n s v z _
    rw [← Function.comp_assoc,show H.P.old ∘ J.i = Q.i from funext H.left]
    exact (J.ip _ n s v z rfl).symm.trans (Q.ip _ n s v z rfl)
  | inr t =>
    change matchesAt _ _ _ (J.j t)
    by_cases ht : t ∈ range V.incoming.map
    · obtain ⟨z,rfl⟩ := ht
      rw [← (J.meet _ _).mpr ⟨z,rfl,rfl⟩]
      exact seam z
    have off : t ∉ range (V.outgoing.map ∘ y.a) := by
      rintro ⟨w,rfl⟩
      exact ha ⟨w,congrFun J.top _⟩
    have clean : S.glue.old t ∉ S.glue.rounding.zone := by
      intro h
      exact hx ((H.right t).symm ▸ H.zone base away _ h)
    apply testChart (W := Z.W) (Y := X.W) (p := J.j) H.P.oldEmb t (J.near t ht)
    intro n s v z e
    rw [← Function.comp_assoc,show H.P.old ∘ J.j = Q.j ∘ S.glue.old from funext H.right]
    exact (J.jp _ n s v z rfl).symm.trans
      ((S.glue.original t clean off n s v z (J.right.2.1 e)).trans
        (Q.jp _ n s (S.glue.old ∘ v) z rfl))

theorem Square.lift
    (seam : ∀ u, matchesAt (charts Z.W.smooth) (charts X.W.smooth) H.P.old (J.i (U.outgoing.map u)))
    (base : S.glue.old ∘ V.incoming.map = D.incoming.map)
    (away : ∀ p, S.glue.rounding.chart p ∉ range D.incoming.map) :
    ∃ T : Step Z.outgoing X.outgoing y, T.endMap = S.endMap ∧
      T.glue.old ∘ Z.incoming.map = X.incoming.map := by
  have foot : framed Z.W (Z.outgoing.map ∘ y.a) := by
    refine ⟨y.dim,?_,(faceEmbedding Z.outgoing).comp y.emb,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (Z.outgoing.incl _).property
    · intro z n s v t ht
      exact (y.smooth z n s v t ht).trans (facePlots Z.outgoing _ n s _ t (congrArg y.a ht))
  have added (p) (hp : H.P.block p ∉ (H.rounding base away).zone) (off : p ∉ range wall) :
      matchesAt (handlePlots k q) (charts X.W.smooth) H.P.block p := by
    rw [H.block] at hp ⊢
    intro n s v t ht
    exact (S.glue.added p (fun h => hp (H.zone base away _ h)) off n s v t ht).trans
      (Q.jp _ n s (S.glue.block ∘ v) t rfl)
  let T : Attachment Z.W X.W (Z.outgoing.map ∘ y.a) :=
    ⟨H.P,foot,H.rounding base away,H.original base away seam,added,H.patch base away⟩
  refine ⟨⟨T,S.endMap,?_,?_⟩,rfl,?_⟩
  · intro x
    exact (congrFun Q.top _).trans ((congrArg Q.j (S.oldEnd x)).trans
      ((H.right _).symm.trans (congrArg H.P.old (congrFun J.top _).symm)))
  · intro x
    exact (congrFun Q.top _).trans ((congrArg Q.j (S.newEnd x)).trans (congrFun H.block _).symm)
  · funext x
    exact (congrArg H.P.old (congrFun J.bot x)).trans
      ((H.left _).trans (congrFun Q.bot x).symm)

/-- Remove the last relative step on the right of a glued cobordism,
then exhibit the original glued body as the result of that same surgery. -/
theorem Join.peel (Q : Join U D X) (S : Step V.outgoing D.outgoing y)
    (base : S.glue.old ∘ V.incoming.map = D.incoming.map) :
    ∃ (Z : Cobordism A N) (_ : Join U V Z) (T : Step Z.outgoing X.outgoing y),
      T.endMap = S.endMap ∧ T.glue.old ∘ Z.incoming.map = X.incoming.map := by
  let := V.compact
  let := L.closed.1
  have miss : Disjoint (range V.incoming.map) (range (V.outgoing.map ∘ y.a)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨z,hz⟩
    exact separateEnds V x ⟨_,hz⟩
  obtain ⟨R,K,eq,_,_,chart,dis,fix,_⟩ := ReorderData.Mixed.smallMixed S _
    (isCompact_range (faceEmbedding V.incoming).continuous) miss
  have bot : R.glue.old ∘ V.incoming.map = D.incoming.map := funext fun x =>
    (fix _ (V.incoming.incl x).property (separateEnds V x)).trans (congrFun base x)
  have clean (p) : R.glue.rounding.chart p ∉ range D.incoming.map := by
    rw [← bot,range_comp]
    exact Set.disjoint_right.mp dis (chart (mem_range_self p))
  obtain ⟨b,le,agree⟩ := pullCollar (C := V) (D := D) Q.r R.glue.old bot (fun x =>
    (regularStep R (V.incoming.incl x).property (separateEnds V x)).1)
  obtain ⟨Z,J,el,er⟩ := joinAt U V Q.l b
  subst b
  obtain ⟨H⟩ := squareExists R J Q bot
  obtain ⟨T,e,t⟩ := H.lift (H.seamMatches el le agree) bot clean
  exact ⟨Z,J,T,e.trans eq,t⟩

end Lift

private def fixZero (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cons 0 (fun i => (e i).succ)
  invFun := Fin.cons 0 (fun i => (e.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

theorem Run.swap {r : L.X → N.X → Prop} {x y : Framing L k q}
    (p : Run C (Fin.cons x (Fin.cons y a)) r) :
    Run C (Fin.cons y (Fin.cons x a)) r := by
  let e := Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)
  have he : (Fin.cons x (Fin.cons y a) : Fin (n+2) → Framing L k q) ∘ e =
      Fin.cons y (Fin.cons x a) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [e]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [e]
      | succ i =>
        have h : i.succ.succ ≠ 1 := fun h => i.succ_ne_zero (Fin.succ_injective _ h)
        simp [e,Equiv.swap_apply_def,h]
  rw [← he]
  exact p.reorder e

variable {v : Framing A k q} {I : Cobordism A A}

theorem moveTarget (S : Step I.outgoing U.outgoing v) {D : Cobordism A L}
    {g} (hg : IsDiffeomorphism U.W.smooth D.W.smooth g)
    (top : g ∘ U.outgoing.map = D.outgoing.map) :
    ∃ T : Step I.outgoing D.outgoing v, T.endMap = S.endMap ∧ T.glue.old = g ∘ S.glue.old := by
  obtain ⟨B,eo,eb,_⟩ := retargetStep (J := D.outgoing) S hg top
  refine ⟨⟨B.glue,S.endMap,?_,?_⟩,rfl,eo⟩
  · intro x
    rw [← top,Function.comp_apply,S.oldEnd,eo]; rfl
  · intro x
    rw [← top,Function.comp_apply,S.newEnd,eb]; rfl

def Through (R : Replacement v L) (x : A.X) (t : L.X) : Prop :=
  ∃ z : SurgeryData.complement v, z.val = x ∧ R.keep z = t

/-- Given a single step on the left, replay the right-hand steps
after it. The lifted feet must pass through its unchanged complement. -/
theorem Run.prepend {r : L.X → N.X → Prop} (p : Run V a r)
    (c : Cylinder I) (top : ∀ t, c.j (t,1) = I.outgoing.map t)
    (S : Step I.outgoing U.outgoing v)
    (base : S.glue.old ∘ I.incoming.map = U.incoming.map)
    (J : Join U V Z) (b : Fin n → Framing A k q)
    (h : ∀ i, Disjoint (range v.a) (range (b i).a))
    (move : ∀ i z, Through S.endMap ((b i).a z) ((a i).a z)) :
    ∃ s, Run Z (Fin.cons v b) s ∧
      ∀ x t u, Through S.endMap x t → r t u → s x u := by
  induction p with
  | @start B d0 ht a =>
    obtain ⟨g,hg,eg,fix⟩ := J.absorb d0 ht
    obtain ⟨T,e,old⟩ := moveTarget S hg eg
    have bot : T.glue.old ∘ I.incoming.map = Z.incoming.map := by
      rw [old,Function.comp_assoc,base,fix]
    have R := Run.step (Run.start c top b) v h (fun _ => rfl) T bot
    refine ⟨_,R,?_⟩
    rintro x t _ ⟨z,hz,he⟩ rfl
    exact ⟨z,hz.symm,by rw [e]; exact he⟩
  | @step n N C a r prev x hx y hy M D T bot ih =>
    obtain ⟨W,K,R,eq,fix⟩ := J.peel T bot
    obtain ⟨s,p,hs⟩ := ih K (fun i => b i.succ) (fun i => h i.succ)
      (fun i z => by simpa using move i.succ z)
    have dis : ∀ i, Disjoint (range (b 0).a)
        (range ((Fin.cons v (fun j : Fin n => b j.succ) : Fin (n+1) → Framing A k q) i).a) := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using (h 0).symm
      | succ i =>
        rw [Fin.cons_succ]
        apply Set.disjoint_left.mpr
        rintro _ ⟨w,rfl⟩ ⟨z,hz⟩
        obtain ⟨u,hu,eu⟩ := move 0 w
        obtain ⟨t,ht,et⟩ := move i.succ z
        rw [Fin.cons_zero] at eu
        rw [Fin.cons_succ] at et
        have te : t = u := Subtype.ext (ht.trans (hz.trans hu.symm))
        exact Set.disjoint_left.mp (hx i) (mem_range_self w)
          ⟨z,et.symm.trans ((congrArg S.endMap.keep te).trans eu)⟩
    have ty (z) : s ((b 0).a z) (y.a z) :=
      hs _ _ _ (by simpa using move 0 z) (hy z)
    have H := (Run.step p (b 0) dis ty R fix).swap
    rw [show Fin.cons (b 0) (fun i : Fin n => b i.succ) = b from Fin.cons_self_tail b] at H
    refine ⟨_,H,?_⟩
    rintro x t _ hxt ⟨z,hz,rfl⟩
    exact ⟨z,hs _ _ _ hxt hz,by rw [eq]⟩
  | @reorder n N C a r prev e ih =>
    obtain ⟨s,p,hs⟩ := ih J (b ∘ e.symm) (fun i => h _) (fun i z => by
      simpa using move (e.symm i) z)
    have eq : (Fin.cons v (b ∘ e.symm) : Fin (n+1) → Framing A k q) ∘ fixZero e =
        Fin.cons v b := by
      funext i
      cases i using Fin.cases <;> simp [fixZero]
    rw [← eq]
    exact ⟨s,p.reorder _,hs⟩

theorem carriedBack {x : Framing N k q} (R : Replacement x M)
    (T : Replacement (exchanged R) N) (rest : Restores R T)
    (v : Framing N q k) (h : Disjoint (range x.a) (range v.a)) :
    Disjoint (range (exchanged R).a) (range (carry R v h).a) ∧
    ∀ z, Through T ((carry R v h).a z) (v.a z) := by
  have mem (z) : v.a z ∈ SurgeryData.complement x := by
    rintro ⟨w,_,hw⟩
    exact Set.disjoint_left.mp h ⟨w,hw⟩ (mem_range_self z)
  constructor
  · apply Set.disjoint_right.mpr
    rintro _ ⟨z,rfl⟩
    exact (offFoot R ⟨_,mem z⟩).mpr (Set.disjoint_right.mp h (mem_range_self z))
  · intro z
    obtain ⟨p,e⟩ := rest.2 ⟨_,mem z⟩
    exact ⟨⟨_,p⟩,rfl,e⟩

def Realized (a : Fin n → Framing L k q) : Prop :=
  ∃ (N : HandleData.Closed.{0} d) (C : Cobordism L N) (b : Fin n → Framing N q k)
    (_ : Presented C a b) (r : N.X → L.X → Prop), Run (turn C) b r

theorem Realized.add (p : Realized a) (x : Framing L k q) (w : Wall k q)
    (h : ∀ i, Disjoint (range x.a) (range (a i).a)) :
    Realized (Fin.cons x a) := by
  obtain ⟨N,C,b,P,r,run⟩ := p
  obtain ⟨y,hy,hb⟩ := P.transport x h
  obtain ⟨M,D,col,I,K,c,u,S,R,tc,tu,es,er,_,rest⟩ := paired y
  obtain ⟨l,_,_⟩ := DCollar.disjoint C.outgoing C.incoming C.separate.symm
  obtain ⟨Z,J,_,_⟩ := joinAt C D l col.left
  obtain ⟨W,G,T,eq,bot⟩ := J.peel (V := I) S es
  obtain ⟨g,hg,eg,fix⟩ := G.absorb c tc
  let := C.compact
  obtain ⟨A,old,_,_,rep⟩ := changeSource (F := C.outgoing) T g hg eg
  have base : A.glue.old ∘ C.incoming.map = Z.incoming.map := by
    rw [old,Function.comp_assoc,fix,bot]
  have e : A.endMap = S.endMap := rep.trans eq
  have front := P.append x w h hy hb A base
  rw [e] at front
  obtain ⟨F,_⟩ := front
  have step (i) := carriedBack _ _ rest (b i) (hb i)
  obtain ⟨s,H,_⟩ := run.prepend (U := turn D) u tu R er J.reverse
    (fun i => carry S.endMap (b i) (hb i)) (fun i => (step i).1) (fun i => (step i).2)
  exact ⟨M,Z,_,F,s,H⟩

theorem empty (a : Fin 0 → Framing L k q) (w : Wall k q) : Realized a := by
  obtain ⟨I,c,top⟩ := initial L
  obtain ⟨b,P,_⟩ := (Run.start c top a).realize w
  let R := (Homeomorph.refl L.X).prodCongr unitInterval.symmHomeomorph
  have hr : initialProduct L I.W (c.j ∘ R) := by
    refine ⟨⟨c.product.1.1.comp R.isOpenEmbedding,?_⟩,c.product.2.comp R.surjective⟩
    intro _ n s g x _
    refine Iff.trans ?_ (c.product.1.2 _ n s (R ∘ g) x rfl)
    exact and_congr Iff.rfl (goodOneSub (f := fun t => (g t).2.val)).symm
  have bot (x) : (c.j ∘ R) (x,0) = I.outgoing.map x := by
    change c.j (x,unitInterval.symm 0) = _
    rw [unitInterval.symm_zero,top]
  have last (x) : (c.j ∘ R) (x,1) = I.incoming.map x := by
    change c.j (x,unitInterval.symm 1) = _
    rw [unitInterval.symm_one,c.base]
  let u : Cylinder (turn I) := ⟨_,hr,bot,congrArg range (funext last)⟩
  exact ⟨L,I,b,P,Eq,Run.start u last b⟩

theorem realizeDisjoint (w : Wall k q) (a : Fin n → Framing L k q)
    (h : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a)) :
    Realized a := by
  induction n with
  | zero => exact empty a w
  | succ n ih =>
    have r := ih (Fin.tail a) (fun i j hij => h ((Fin.succ_injective _).ne hij))
    simpa only [Fin.cons_self_tail] using
      r.add (a 0) w (fun i => h (Ne.symm i.succ_ne_zero))

theorem construct : LowerBatchPairSpec.statement := by
  intro d n _ hn L _
  dsimp only
  intro a r e R apart
  have h : Pairwise fun i j => Disjoint (range (a i).a) (range (a j).a) := by
    intro i j hij
    apply (apart hij).mono
    · rintro _ ⟨z,rfl⟩
      exact ⟨_,((R i).wallEq z).symm⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨_,((R j).wallEq z).symm⟩
  let w : Wall 2 (d+1-2) := (⟨!₂[1,0],by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]; norm_num⟩,⟨0,by simp⟩)
  obtain ⟨N,C,b,P,s,H⟩ := realizeDisjoint w a h
  obtain ⟨_,Q,_⟩ := H.realize (r ⟨0,hn⟩,⟨0,by simp⟩)
  refine ⟨N,C,P.I,Q.I,P.c,Q.c,P.j,Q.j,P.ms,Q.ms,P.batch,Q.batch,P.labels,Q.labels,
    Q.top,P.base,Q.base,P.foot,?_⟩
  intro i z
  exact (congrArg (fun v : Framing N (d+1-2) 2 => C.outgoing.map (v.a z))
    (Q.foot i)).trans (P.freeEq i z)

end IndexGeometry.TOP08.LowerBatchPair

import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.FiniteProperEmbedding
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.HomotopyOperator
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimAmbient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideTracePieces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualModelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WindowToHandles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ExteriorRank
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ExteriorUnpack

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace IndexGeometry.TOP08.WindowToHandles
open JointTopology HandleData SurgeryData SideMorse TestSphere Set Topology
open JointTopology.ReorderData.Lower

variable {d k q n : ℕ} {L N : HandleData.Closed.{0} d} {R : Region.{0} d}
  {H : Height R} {a b : ℝ}

structure Cut (L : HandleData.Closed.{0} d) (R : Region.{0} d) where
  M : HandleData.Closed.{0} d
  C : Cobordism L M
  i : M.X → R.W.X
  emb : IsEmbedding i
  plots : ∀ z, matchesAt (charts M.smooth) (charts R.W.smooth) i z

variable {U V Z : Cut L R}

structure PartialBatch (U V : Cut L R) (k q : ℕ) where
  j : U.C.W.X → V.C.W.X
  ms : List (Mark U.M V.C.W k q)
  handles : SurgeryData.Batch U.C.outgoing k q V.C.outgoing j ms
  base : j ∘ U.C.incoming.map = V.C.incoming.map

def Available (D : PartialBatch U V k q) (f : Sheet R k q) : Prop :=
  ∃ (x : Framing U.M k q) (y : Wall k q → V.M.X), V.i ∘ y = f ∧
    V.C.outgoing.map ∘ y = D.j ∘ U.C.outgoing.map ∘ x.a ∧
    ∀ m ∈ D.ms, Disjoint (range x.a) (range m.1.a)

def start (U : Cut L R) (k q : ℕ) : PartialBatch U U k q :=
  ⟨id,[],.start U.C.outgoing id (identityDiffeo _) rfl,rfl⟩

theorem initially (dim : k+q = d+1) (lev : range U.i = MorseData.level H.h a)
    {f : Sheet R k q} (hf : Marked H a f) : Available (start U k q) f := by
  have lift (p) : ∃ x, U.i x = f p := by
    change f p ∈ range U.i
    rw [lev]
    exact hf.2.1 (mem_range_self p)
  choose x hx using lift
  have eq : U.i ∘ x = f := funext hx
  refine ⟨⟨dim,x,U.emb.of_comp_iff.mp (eq.symm ▸ hf.1),?_⟩,x,eq,rfl,by simp [start]⟩
  intro z m s g t e
  rw [U.plots _ m s (x ∘ g) t rfl, ← Function.comp_assoc, eq]
  exact hf.2.2 z m s g t e

theorem localize (D : PartialBatch U V k q)
    (x : Framing U.M k q) (y : Framing V.M k q)
    (tr : V.C.outgoing.map ∘ y.a = D.j ∘ U.C.outgoing.map ∘ x.a)
    (ap : ∀ m ∈ D.ms, Disjoint (range x.a) (range m.1.a))
    (S : Step V.C.outgoing Z.C.outgoing y) :
    ∃ T : Step V.C.outgoing Z.C.outgoing y, T.endMap = S.endMap ∧
      T.glue.old ∘ V.C.incoming.map = S.glue.old ∘ V.C.incoming.map ∧
      ∀ m ∈ D.ms, Disjoint (range (T.glue.old ∘ m.2)) T.glue.rounding.zone := by
  let := V.C.compact
  have diskCp (r : ℕ) : CompactSpace (HandleData.Disk r) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : HandleData.V r) 1
  let := diskCp k
  let := diskCp q
  let A := ⋃ m ∈ D.ms, range m.2
  have cp : IsCompact A := D.ms.finite_toSet.isCompact_biUnion fun m hm =>
    isCompact_range (batchMark D.handles m hm).1.continuous
  have miss : Disjoint A (range (V.C.outgoing.map ∘ y.a)) := by
    rw [tr]
    apply Set.disjoint_left.mpr
    intro v hv
    obtain ⟨m,hm,t,rfl⟩ := mem_iUnion₂.mp hv
    rintro ⟨z,hz⟩
    exact blockMissesFoot D.handles m hm x (ap m hm) z t hz
  obtain ⟨T,J,eq,_,_,chart,dis,fix,_⟩ := ReorderData.Mixed.smallMixed S A cp miss
  refine ⟨T,eq,funext fun v => fix _ (V.C.incoming.incl v).property (separateEnds V.C v),?_⟩
  intro m hm
  apply dis.mono
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,mem_iUnion₂.mpr ⟨m,hm,mem_range_self t⟩,rfl⟩
  · rintro _ ⟨p,_,rfl⟩
    exact chart (mem_range_self p)

def Realizes (V Z : Cut L R) (P : Piece H a b k q) : Prop :=
  ∃ (y : Framing V.M k q) (S : Step V.C.outgoing Z.C.outgoing y),
    V.i ∘ y.a = P.foot ∧ S.glue.old ∘ V.C.incoming.map = Z.C.incoming.map ∧
    ∀ u v, P.graph (V.i u) (Z.i v) →
      S.glue.old (V.C.outgoing.map u) = Z.C.outgoing.map v

theorem append (D : PartialBatch U V k q) (P : Piece H a b k q)
    (lev : range Z.i = MorseData.level H.h b)
    (step : Realizes V Z P) (ready : Available D P.foot) :
    ∃ E : PartialBatch U Z k q, ∀ f g : Sheet R k q,
      Available D f → Through P.graph f g → Available E g := by
  obtain ⟨x,w,ew,tr,ap⟩ := ready
  obtain ⟨y,S,ey,base,along⟩ := step
  have e : w = y.a := funext fun p => V.emb.injective (congrFun (ew.trans ey.symm) p)
  subst w
  obtain ⟨T,eq,bt,loc⟩ := localize D x y tr ap S
  refine ⟨⟨_,_,.add D.handles x y T tr ap loc,?_⟩,?_⟩
  · rw [Function.comp_assoc,D.base,bt,base]
  rintro f g ⟨u,v,ev,tv,old⟩ h
  have lift (p) : ∃ z, Z.i z = g p := by
    change g p ∈ range Z.i
    rw [lev]
    exact (layerLevels (.one P) _ _ (h p)).2
  choose z hz using lift
  have off (p) : v p ∉ range y.a := by
    rintro ⟨s,hs⟩
    exact (h p).1 ⟨s,(congrFun ey s).symm.trans
      ((congrArg V.i hs).trans (congrFun ev p))⟩
  refine ⟨u,z,funext hz,?_,?_⟩
  · funext p
    change Z.C.outgoing.map (z p) = T.glue.old ((D.j ∘ U.C.outgoing.map ∘ u.a) p)
    rw [← tv,Function.comp_apply,smallOff eq (mem_range_self _) ?_]
    · apply Eq.symm
      apply along
      rw [hz,show V.i (v p) = f p from congrFun ev p]
      exact h p
    · rintro ⟨s,hs⟩
      exact off p ⟨s,faceInj _ hs⟩
  · intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · apply Set.disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ ⟨s,hs⟩
      apply off p
      refine ⟨s,faceInj V.C.outgoing ?_⟩
      exact (congrFun tr s).trans ((congrArg (D.j ∘ U.C.outgoing.map) hs).trans
        (congrFun tv p).symm)
    · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
      exact old m hmem

variable {g : Rel R} {A : Set (Sheet R k q)} {B : Set (Sheet R q k)}

/-- At a join every later wall has a full inverse image in the earlier
open exterior, including all its rim points. -/
theorem accumulate (S : ℝ → Cut L R)
    (steps : ∀ {a b} (P : Piece H a b k q),
      range (S b).i = MorseData.level H.h b ∧ Realizes (S a) (S b) P)
    (l : TestSphere.Layer H k q a b n g A B)
    (D : PartialBatch U (S a) k q) (ready : ∀ f ∈ A, Available D f) :
    ∃ E : PartialBatch U (S b) k q, ∀ f z : Sheet R k q,
      Available D f → Through g f z → Available E z := by
  induction l with
  | empty =>
    refine ⟨D,fun f z hf h => ?_⟩
    rwa [show z = f from funext fun p => (h p).2.symm]
  | one P => exact append D P (steps P).1 (steps P).2 (ready _ (mem_singleton _))
  | @join a b c n m g h A B F G l r apart ih jh =>
    obtain ⟨E,he⟩ := ih D (fun f hf => ready f (.inl hf))
    have nextReady (z) (hz : z ∈ F) : Available E z := by
      have lift (p) : ∃ x, g x (z p) :=
        (apart _ (footOutside r z hz p).1).resolve_right (footOutside r z hz p).2
      choose f hf using lift
      exact he f z (ready f (.inr ⟨z,hz,hf⟩)) hf
    obtain ⟨J,hj⟩ := jh E nextReady
    refine ⟨J,fun f z hf hz => ?_⟩
    unfold Through at hz
    choose y hy using hz
    exact hj y z (he f y hf (fun p => (hy p).1)) (fun p => (hy p).2)

theorem makeLayer (S : ℝ → Cut L R) (dim : k+q = d+1)
    (lev : range (S a).i = MorseData.level H.h a)
    (steps : ∀ {a b} (P : Piece H a b k q),
      range (S b).i = MorseData.level H.h b ∧ Realizes (S a) (S b) P)
    (l : TestSphere.Layer H k q a b n g A B) :
    ∃ E : HandleLayer (S a).C.outgoing (S b).C.outgoing k q,
      E.old ∘ (S a).C.incoming.map = (S b).C.incoming.map := by
  obtain ⟨E,_⟩ := accumulate S steps l (start _ k q)
    (fun f hf => initially dim lev ((layerMarkings l).1 f hf))
  exact ⟨⟨dim,_,_,_,_,E.handles,id,.skip⟩,E.base⟩

theorem assemble {C : Cobordism L N} (K : Collared C)
    (c : Cylinder U.C)
    (low : HandleLayer U.C.outgoing V.C.outgoing 2 (d+1-2))
    (high : HandleLayer V.C.outgoing Z.C.outgoing 3 (d-2))
    (hl : low.old ∘ U.C.incoming.map = V.C.incoming.map)
    (hh : high.old ∘ V.C.incoming.map = Z.C.incoming.map)
    (e : Z.M = N) (h : HEq Z.C C) : Nonempty (TwoLayer C 2) := by
  subst N
  obtain rfl := eq_of_heq h
  obtain ⟨j,germ⟩ := pairCollars c low high hl hh
  exact ⟨⟨⟨j,K.right⟩,U.M,V.M,U.C,c,V.C,low,high,hl,hh,germ⟩⟩

def Pieces (S : ℝ → Cut L R) (H : Height R) (k q : ℕ) : Prop :=
  ∀ {a b} (P : Piece H a b k q),
    range (S b).i = MorseData.level H.h b ∧ Realizes (S a) (S b) P

theorem lastLevel (S : ℝ → Cut L R) (steps : Pieces S H k q)
    (l : TestSphere.Layer H k q a b n g A B)
    (lev : range (S a).i = MorseData.level H.h a) :
    range (S b).i = MorseData.level H.h b := by
  induction l with
  | empty => exact lev
  | one P => exact (steps P).1
  | join _ _ _ ih jh => exact jh (ih lev)

theorem ofPieces {C : Cobordism L N} (K : Collared C) (hd : 5 ≤ d)
    (W : Window H 2 (d-2)) (hc : W.c = 1)
    (S : ℝ → Cut L R) (c : Cylinder (S 0).C)
    (lev : range (S 0).i = MorseData.level H.h 0)
    (e : (S 1).M = N) (h : HEq (S 1).C C)
    (p : Pieces S H 2 (d-2+1)) (r : Pieces S H 3 (d-2)) :
    Nonempty (TwoLayer C 2) := by
  obtain ⟨low,hl⟩ := makeLayer S (by omega) lev p W.low
  obtain ⟨high,hh⟩ := makeLayer S (by omega) (lastLevel S p W.low lev) r W.high
  have aux : ∃ low : HandleLayer (S 0).C.outgoing (S W.b).C.outgoing 2 (d+1-2),
      low.old ∘ (S 0).C.incoming.map = (S W.b).C.incoming.map := by
    rw [show d+1-2 = d-2+1 by omega]
    exact ⟨low,hl⟩
  obtain ⟨l,eq⟩ := aux
  exact assemble K c l high eq hh (by rw [hc]; exact e) (by rw [hc]; exact h)

open MorseData SmoothManifolds Filter

def Subcut (H : Height R) (lo : L.X → R.W.X) (t : ℝ) (U : Cut L R) : Prop :=
  range U.i = level H.h t ∧ ∃ j : U.C.W.X → R.W.X, IsEmbedding j ∧
    (∀ z, matchesAt (charts U.C.W.smooth) (charts R.W.smooth) j z) ∧
    range j = sublevel H.h t ∧ j ∘ U.C.incoming.map = lo ∧ j ∘ U.C.outgoing.map = U.i

theorem frontier_eq (ha : a ∈ Ioo (0:ℝ) 1) (reg : regular R H.h a a) :
    frontier (sublevel H.h a) = level H.h a := by
  ext x
  refine ⟨fun h => Decomposition.atFront (HandleBlock.scalarCont H.morse.1) h,?_⟩
  intro hx
  change H.h x = a at hx
  subst a
  refine ⟨subset_closure (show x ∈ sublevel H.h (H.h x) from le_refl (H.h x)),fun hi => ?_⟩
  obtain ⟨ct,eq⟩ := Exchange.Relative.oldGerm (H := H) ha (.inl reg)
  have hi' : ∀ᶠ t in 𝓝 (H.h x), H.flow.move x t ∈ sublevel H.h (H.h x) :=
    ct.eventually (by rw [H.flow.stay]; exact mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t,⟨ht,et⟩,lt⟩ := ((hi'.and eq).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (H.h x)))).exists
  exact (not_lt_of_ge (show H.h (H.flow.move x t) ≤ H.h x from ht)) (lt.trans_eq et.symm)

theorem interiorCut [CompactSpace R.W.X] (lo : L.X → R.W.X)
    (emb : IsEmbedding lo) (pl : ∀ z, matchesAt (charts L.smooth) (charts R.W.smooth) lo z)
    (bot : range lo = level H.h 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (reg : regular R H.h a a) :
    ∃ U : Cut L R, Subcut H lo a U := by
  have ends : boundary R.W.smooth = level H.h 0 ∪ level H.h 1 := by
    rw [H.bottom,H.top,R.ends]
  obtain ⟨D⟩ := Decomposition.subDomain H.morse.1 (l := a) (by
    intro x hx
    refine ⟨?_,reg x ⟨hx.ge,hx.le⟩⟩
    rw [ends]
    rintro (h|h)
    · exact ha.1.ne (Eq.trans (Eq.symm h) hx)
    · exact ha.2.ne (Eq.trans hx.symm h))
  have ct := HandleBlock.scalarCont H.morse.1
  have cp : CompactSpace D.body.X := by
    rw [← isCompact_univ_iff,D.emb.isCompact_iff,image_univ,D.image]
    exact (isClosed_le ct continuous_const).isCompact
  let := cp
  let := D.body.smooth.topologicalManifold.hausdorff
  obtain ⟨f,ef,pf,eq⟩ := Decomposition.liftMap D _ lo emb pl (by
    rw [bot]
    intro x hx
    exact le_trans (le_of_eq hx) ha.1.le)
  have ef' : D.i ∘ f = lo := funext eq
  let T := D.i ⁻¹' level H.h a
  have bd : boundary D.body.smooth = range f ∪ T := by
    apply Set.image_injective.mpr D.emb.injective
    rw [D.face,frontier_eq ha reg,ends,image_union,← range_comp,ef',bot]
    have sub : level H.h a ⊆ range D.i := by
      rw [D.image]
      exact fun _ hx => le_of_eq hx
    rw [show D.i '' T = level H.h a from image_preimage_eq_of_subset sub]
    have e : sublevel H.h a ∩ (level H.h 0 ∪ level H.h 1) = level H.h 0 := by
      ext x
      change H.h x ≤ a ∧ (H.h x = 0 ∨ H.h x = 1) ↔ H.h x = 0
      constructor
      · rintro ⟨le,h|h⟩
        · exact h
        · exact (ha.2.not_ge (h ▸ le)).elim
      · intro h
        exact ⟨h.le.trans ha.1.le,.inl h⟩
    rw [e]
  have dis (x) : f x ∉ T := by
    intro hx
    have h : H.h (D.i (f x)) = 0 := by rw [eq]; exact bot.subset (mem_range_self x)
    exact ha.1.ne (h.symm.trans hx)
  have op : IsOpen ((Subtype.val : boundary D.body.smooth → D.body.X) ⁻¹' T) := by
    have e : (Subtype.val : boundary D.body.smooth → D.body.X) ⁻¹' T =
        (Subtype.val ⁻¹' range f)ᶜ := by
      ext x
      have h := bd.subset x.property
      exact ⟨fun ht ⟨u,hu⟩ => dis u (hu.symm ▸ ht),fun hn => h.resolve_left hn⟩
    rw [e]
    let := L.closed.1
    exact ((isCompact_range ef.continuous).isClosed.preimage continuous_subtype_val).isOpen_compl
  have cpT : IsCompact T :=
    (isClosed_eq (ct.comp D.emb.continuous) continuous_const).isCompact
  obtain ⟨M,G,hG⟩ := ReorderData.Upper.openBoundaryFace (Y := D.body) cpT
    (by rw [bd]; exact subset_union_right) op
  obtain ⟨F,J,hF,hJ,sep,cov⟩ := C3_1.makeEnds (A := L) (B := M) D.body f G.map
    (C3_1.paramEmb (Decomposition.plotEmbedding (X := L.toBody) (Y := D.body) ef pf))
    (C3_1.faceParam G) (fun x y h => dis x (hG.subset ⟨y,h.symm⟩)) (by rw [hG,bd])
  let C : Cobordism L M := ⟨D.body,cp,F,J,sep,cov⟩
  refine ⟨⟨M,C,D.i ∘ J.map,D.emb.comp (faceEmbedding J),?_⟩,?_,D.i,D.emb,D.induced,
    D.image,?_,rfl⟩
  · intro z m s g t e
    exact (facePlots J z m s g t e).trans (D.induced _ m s (J.map ∘ g) t rfl)
  · change range (D.i ∘ J.map) = _
    rw [range_comp,hJ,hG]
    apply image_preimage_eq_of_subset
    rw [D.image]
    exact fun _ hx => le_of_eq hx
  · change D.i ∘ F.map = lo
    rw [hF,ef']

theorem identify {X Y : Body.{0} d} {D E : Body.{0} (d+1)}
    (f : X.X → D.X) (g : Y.X → E.X) (h : X = Y) (e : D = E) (u : HEq f g) :
    range (fun x => cast (congrArg Body.X e) (f x)) = range g := by
  subst Y E
  obtain rfl := eq_of_heq u
  rfl

theorem identifyBody {D E : Body.{0} (d+1)} (e : D = E) :
    let j := cast (congrArg Body.X e)
    IsEmbedding j ∧ (∀ z, matchesAt (charts D.smooth) (charts E.smooth) j z) ∧
      Function.Surjective j := by
  subst E
  exact ⟨IsEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl,Function.surjective_id⟩

theorem fullCut (C : Cobordism L N) (H : Height R) (e : R.W = C.W)
    (ea : R.A = L.toBody) (eb : R.B = N.toBody)
    (el : HEq R.lo C.incoming.map) (er : HEq R.hi C.outgoing.map) :
    ∃ (lo : L.X → R.W.X) (Z : Cut L R), IsEmbedding lo ∧
      (∀ z, matchesAt (charts L.smooth) (charts R.W.smooth) lo z) ∧
      range lo = level H.h 0 ∧ Z.M = N ∧ HEq Z.C C ∧ Subcut H lo 1 Z := by
  let j := cast (congrArg Body.X e.symm)
  obtain ⟨ej,pj,sj⟩ := identifyBody e.symm
  have plot {M : HandleData.Closed.{0} d} (F : Face C.W M) (z) :
      matchesAt (charts M.smooth) (charts R.W.smooth) (j ∘ F.map) z := by
    intro m s g t h
    exact (facePlots F z m s g t h).trans (pj _ m s (F.map ∘ g) t rfl)
  refine ⟨j ∘ C.incoming.map,⟨N,C,j ∘ C.outgoing.map,ej.comp (faceEmbedding _),
    plot _⟩,ej.comp (faceEmbedding _),plot _,?_,rfl,HEq.rfl,?_,j,ej,pj,?_,rfl,rfl⟩
  · rw [H.bottom]
    exact identify C.incoming.map R.lo ea.symm e.symm el.symm
  · rw [H.top]
    exact identify C.outgoing.map R.hi eb.symm e.symm er.symm
  · rw [show range j = univ from range_eq_univ.mpr sj]
    exact (eq_univ_of_forall fun x => (H.bounds x).2 : sublevel H.h 1 = univ).symm

theorem regularEnds (P : Piece H a b k q) :
    regular R H.h a a ∧ regular R H.h b b := by
  obtain ⟨z,hz,_,uniq⟩ := P.critical
  have ht := P.time z
  rw [hz] at ht
  simp [QuadraticData.f] at ht
  have lt := P.interval.2.1
  constructor
  · intro x hx hc
    have h : H.h x = a := le_antisymm hx.2 hx.1
    rw [(uniq x ⟨hx.1,h.le.trans lt.le⟩).mp hc] at h
    linarith
  · intro x hx hc
    have h : H.h x = b := le_antisymm hx.2 hx.1
    rw [(uniq x ⟨lt.le.trans h.ge,hx.2⟩).mp hc] at h
    linarith

def Initial (lo : L.X → R.W.X) (U : Cut L R) : Prop :=
  ∃ (I : Cobordism L L) (c : Cylinder I) (e : IsEmbedding lo)
    (p : ∀ z, matchesAt (charts L.smooth) (charts R.W.smooth) lo z),
    U = ⟨L,I,lo,e,p⟩ ∧ ∀ x, c.j (x,1) = I.outgoing.map x

theorem Initial.cylinder {lo : L.X → R.W.X} (h : Initial lo U) : Nonempty (Cylinder U.C) := by
  obtain ⟨I,c,_,_,rfl,_⟩ := h
  exact ⟨c⟩

theorem stages [CompactSpace R.W.X] {lo : L.X → R.W.X}
    (emb : IsEmbedding lo) (pl : ∀ z, matchesAt (charts L.smooth) (charts R.W.smooth) lo z)
    (bot : range lo = level H.h 0) (top : Subcut H lo 1 Z) :
    ∃ S : ℝ → Cut L R, S 1 = Z ∧ Initial lo (S 0) ∧ range (S 0).i = level H.h 0 ∧
      ∀ t ∈ Ioc (0:ℝ) 1, regular R H.h t t → Subcut H lo t (S t) := by
  classical
  obtain ⟨I,c,hc⟩ := LowerBatchPair.initial L
  let U : Cut L R := ⟨L,I,lo,emb,pl⟩
  have ex (t : ℝ) : ∃ V : Cut L R, (t = 0 → V = U) ∧ (t = 1 → V = Z) ∧
      (t ∈ Ioc (0:ℝ) 1 → regular R H.h t t → Subcut H lo t V) := by
    by_cases one : t = 1
    · subst t
      exact ⟨Z,by simp,fun _ => rfl,fun _ _ => top⟩
    by_cases ok : t ∈ Ioc (0:ℝ) 1 ∧ regular R H.h t t
    · obtain ⟨V,h⟩ := interiorCut lo emb pl bot ⟨ok.1.1,lt_of_le_of_ne ok.1.2 one⟩ ok.2
      exact ⟨V,fun ht => (ok.1.1.ne' ht).elim,fun ht => (one ht).elim,fun _ _ => h⟩
    exact ⟨U,fun _ => rfl,fun ht => (one ht).elim,fun ht reg => (ok ⟨ht,reg⟩).elim⟩
  choose S hS using ex
  refine ⟨S,(hS 1).2.1 rfl,?_,?_,fun t => (hS t).2.2⟩
  · rw [(hS 0).1 rfl]
    exact ⟨I,c,emb,pl,rfl,hc⟩
  · rw [(hS 0).1 rfl]
    exact bot

/-- The remaining local comparison, with both cuts in their given coordinates.
The left cut at time zero is an independent incoming cylinder. -/
def Elementary : Prop :=
  ∀ {d : ℕ} {L : HandleData.Closed.{0} d} {R : Region.{0} d} [CompactSpace R.W.X]
    {H : Height R} {lo : L.X → R.W.X} {a b : ℝ} {k q : ℕ} {U V : Cut L R},
    5 ≤ d → (k = 2 ∨ k = 3) → IsEmpty R.S.X →
    IsEmbedding lo → (∀ z, matchesAt (charts L.smooth) (charts R.W.smooth) lo z) →
    range lo = level H.h 0 →
    ((a = 0 ∧ Initial lo U ∧ range U.i = level H.h 0) ∨ (0 < a ∧ Subcut H lo a U)) →
    Subcut H lo b V → ∀ P : Piece H a b k q, Realizes U V P

theorem buildOfElementary (localStep : Elementary) : WindowToHandlesSpec.build := by
  intro d L N C K hd _ _ R empty e ea eb el er _ _ H W hc _
  let : CompactSpace R.W.X := by rw [e]; exact C.compact
  obtain ⟨lo,Z,emb,pl,bot,em,ec,top⟩ := fullCut C H e ea eb el er
  obtain ⟨S,last,init,lev,cuts⟩ := stages emb pl bot top
  have steps {k q : ℕ} (hk : k = 2 ∨ k = 3) : Pieces S H k q := by
    intro a b P
    obtain ⟨ha,lt,hb⟩ := P.interval
    obtain ⟨ra,rb⟩ := regularEnds P
    have v := cuts b ⟨ha.trans_lt lt,hb⟩ rb
    refine ⟨v.1,localStep hd hk empty emb pl bot ?_ v P⟩
    rcases ha.eq_or_lt with h|h
    · subst a
      exact .inl ⟨rfl,init,lev⟩
    exact .inr ⟨h,cuts a ⟨h,lt.le.trans hb⟩ ra⟩
  exact ofPieces K hd W hc S init.cylinder.some lev (by rw [last]; exact em)
    (by rw [last]; exact ec) (steps (.inl rfl)) (steps (.inr rfl))


/-- Compare two embedded sets using their common ambient smooth structure. -/
theorem liftInto {X : Type} [TopologicalSpace X] {P : Plots X}
    {Y : Body.{0} (d+1)} {i : Y.X → R.W.X}
    (ei : IsEmbedding i) (pi : ∀ z, matchesAt (charts Y.smooth) (charts R.W.smooth) i z)
    {f : X → R.W.X} (ef : IsEmbedding f)
    (pf : ∀ z, matchesAt P (charts R.W.smooth) f z) (sub : range f ⊆ range i) :
    ∃ g : X → Y.X, i ∘ g = f ∧ IsEmbedding g ∧ ∀ z, matchesAt P (charts Y.smooth) g z := by
  choose g hg using fun x => sub (mem_range_self (f := f) x)
  have eq : i ∘ g = f := funext hg
  refine ⟨g,eq,ei.of_comp_iff.mp (by rw [eq]; exact ef),?_⟩
  intro z m s u x e
  refine (pf z m s u x e).trans ?_
  rw [← eq,Function.comp_assoc]
  exact (pi _ m s (g ∘ u) x rfl).symm

structure Band (H : Height R) (a w : ℝ) (M : HandleData.Closed.{0} d)
    (u : M.X → R.W.X) where
  pos : 0 < w
  j : M.X × Ioo (-w) w → R.W.X
  prod : openProduct (pair (charts M.smooth) (ambient Subtype.val)) (charts R.W.smooth) j
  image : range j = H.h ⁻¹' Ioo (a-w) (a+w)
  time : ∀ p, H.h (j p) = a + p.2.val
  base : ∀ x, j (x,⟨0,neg_lt_zero.mpr pos,pos⟩) = u x

theorem bandExists (U : Cut L R) (ha : 0 < a) (ab : a < b) (hb : b ≤ 1)
    (reg : regular R H.h a a) (lev : range U.i = level H.h a) :
    ∃ w : ℝ, w < a ∧ a+w < b ∧ Nonempty (Band H a w U.M U.i) := by
  obtain ⟨l,r,m,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_Ioo.inter (Exchange.Relative.oldOpen H)).mem_nhds
      (show a ∈ Ioo 0 b ∩ _ from ⟨⟨ha,ab⟩,reg⟩))
  obtain ⟨w,hw,lt⟩ := exists_between (lt_min (sub_pos.mpr m.1) (sub_pos.mpr m.2))
  have fit : Icc (a-w) (a+w) ⊆ Ioo l r :=
    Icc_subset_Ioo (by linarith [(lt_min_iff.mp lt).1]) (by linarith [(lt_min_iff.mp lt).2])
  have low := (sub (fit (left_mem_Icc.mpr (by linarith)))).1.1
  have high := (sub (fit (right_mem_Icc.mpr (by linarith)))).1.2
  have rg : regular R H.h (a-w) (a+w) :=
    fun x hx => (sub (fit hx)).2 x ⟨le_rfl,le_rfl⟩
  have travel := H.flow.travel _ _ low.le (high.le.trans hb) rg
  have ma : a ∈ Icc (a-w) (a+w) := by constructor <;> linarith
  let F : level H.h a × Icc (a-w) (a+w) → R.W.X :=
    fun p => H.flow.move p.1.val p.2.val
  obtain ⟨ef,rf,pf⟩ := travel.2 a ma
  have hit (p : level H.h a × Icc (a-w) (a+w)) : H.h (F p) = p.2.val :=
    (travel.1 p.1.val (show H.h p.1.val ∈ Icc _ _ by
      rw [show H.h p.1.val = a from p.1.property]; exact ma) _ p.2.property).1
  let u : U.M.X → level H.h a := fun x => ⟨U.i x,lev.subset (mem_range_self x)⟩
  let v : Ioo (-w) w → Icc (a-w) (a+w) := fun t =>
    ⟨a+t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
  have eu : IsEmbedding u := IsEmbedding.subtypeVal.of_comp_iff.mp U.emb
  have ev : IsEmbedding v := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((Homeomorph.addLeft a).isEmbedding.comp IsEmbedding.subtypeVal)
  let j := F ∘ Prod.map u v
  have ej : IsEmbedding j := ef.comp (eu.prodMap ev)
  have time (p) : H.h (j p) = a+p.2.val := hit _
  have image : range j = H.h ⁻¹' Ioo (a-w) (a+w) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      change H.h (j p) ∈ Ioo _ _
      rw [time]
      constructor <;> linarith [p.2.property.1,p.2.property.2]
    intro hx
    obtain ⟨p,hp⟩ := rf.symm.subset (show x ∈ slab H.h (a-w) (a+w) from Ioo_subset_Icc_self hx)
    have ht : H.h x = p.2.val := (congrArg H.h hp.symm).trans (hit p)
    obtain ⟨y,hy⟩ := lev.symm.subset p.1.property
    change H.h x ∈ Ioo _ _ at hx
    refine ⟨(y,⟨H.h x-a,by constructor <;> linarith [hx.1,hx.2]⟩),?_⟩
    exact (congrArg F (Prod.ext (Subtype.ext hy)
      (Subtype.ext (show a+(H.h x-a) = p.2.val by linarith)))).trans hp
  refine ⟨w,by linarith,high,⟨⟨hw,j,⟨⟨ej,?_⟩,?_⟩,image,time,?_⟩⟩⟩
  · rw [image]
    exact isOpen_Ioo.preimage (HandleBlock.scalarCont H.morse.1)
  · intro z n s g x _
    refine Iff.trans ?_ (pf _ n s (Prod.map u v ∘ g) x rfl)
    refine and_congr (U.plots _ n s (Prod.fst ∘ g) x rfl) ?_
    constructor
    · rintro ⟨O,o,h,f,sf,e⟩
      exact ⟨O,o,h,fun y => a+f y,contDiffOn_const.add sf,e.mono fun _ hy =>
        congrArg (a+·) hy⟩
    · rintro ⟨O,o,h,f,sf,e⟩
      refine ⟨O,o,h,fun y => f y-a,sf.sub contDiffOn_const,?_⟩
      filter_upwards [e] with y hy
      change f y.val = a+(g y).2.val at hy
      change f y.val-a = (g y).2.val
      linarith
  · intro x
    change H.flow.move (U.i x) (a+0) = U.i x
    rw [add_zero,← show H.h (U.i x) = a from lev.subset (mem_range_self x),H.flow.stay]

variable {w : ℝ} {M : HandleData.Closed.{0} d} {u : M.X → R.W.X}

theorem Band.collar (B : Band H a w M u)
    {Y : Body.{0} (d+1)} {i : Y.X → R.W.X}
    (ei : IsEmbedding i) (pi : ∀ z, matchesAt (charts Y.smooth) (charts R.W.smooth) i z)
    (F : Face Y M) (base : i ∘ F.map = u)
    (σ : Ico (0:ℝ) w → Ioo (-w) w) (es : IsEmbedding σ)
    (dir : (∀ t, (σ t).val = t.val) ∨ (∀ t, (σ t).val = -t.val))
    (side : ∀ p, B.j p ∈ range i ↔ p.2 ∈ range σ)
    (bd : ∀ x, i x ∈ range B.j → (x ∈ boundary Y.smooth ↔ H.h (i x) = a)) :
    ∃ (c : Collar M.smooth Y F.map) (e : c.width = w),
      ∀ p, i (c.j p) = B.j (p.1,σ ⟨p.2.val,by rw [← e]; exact p.2.property⟩) := by
  let f := B.j ∘ Prod.map (id : M.X → M.X) σ
  have ef : IsEmbedding f := B.prod.1.isEmbedding.comp (IsEmbedding.id.prodMap es)
  have pf : ∀ z, matchesAt (pair (charts M.smooth) (ambient Subtype.val))
      (charts R.W.smooth) f z := by
    intro z n s g x _
    refine Iff.trans ?_ (B.prod.2 _ n s (Prod.map id σ ∘ g) x rfl)
    refine and_congr Iff.rfl ?_
    rcases dir with h|h
    · constructor
      · rintro ⟨O,o,hx,t,st,et⟩
        exact ⟨O,o,hx,t,st,et.mono fun _ hy => hy.trans (h _).symm⟩
      · rintro ⟨O,o,hx,t,st,et⟩
        exact ⟨O,o,hx,t,st,et.mono fun _ hy => hy.trans (h _)⟩
    · constructor
      · rintro ⟨O,o,hx,t,st,et⟩
        refine ⟨O,o,hx,fun y => -t y,st.neg,?_⟩
        filter_upwards [et] with y hy
        exact (congrArg Neg.neg hy).trans (h _).symm
      · rintro ⟨O,o,hx,t,st,et⟩
        refine ⟨O,o,hx,fun y => -t y,st.neg,?_⟩
        filter_upwards [et] with y hy
        change t y.val = (σ (g y).2).val at hy
        rw [hy,h,neg_neg]; rfl
  obtain ⟨g,eg,ge,gp⟩ := liftInto ei pi ef pf (by
    rintro _ ⟨x,rfl⟩
    exact (side _).mpr (mem_range_self _))
  have eq (p) : i (g p) = B.j (p.1,σ p.2) := congrFun eg p
  have op : range g = i ⁻¹' range B.j := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(eq x).symm⟩
    rintro ⟨p,hp⟩
    obtain ⟨t,ht⟩ := (side p).mp ⟨_,hp.symm⟩
    exact ⟨(p.1,t),ei.injective ((eq _).trans
      ((congrArg B.j (show (p.1,σ t) = p from Prod.ext (by rfl) ht)).trans hp))⟩
  refine ⟨⟨w,B.pos,g,?_,?_,⟨⟨ge,?_⟩,gp⟩⟩,rfl,eq⟩
  · intro x
    apply ei.injective
    rw [eq,show i (F.map x) = u x from congrFun base x,← B.base x]
    apply congrArg B.j
    refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    rcases dir with h|h <;> simp [h]
  · intro p
    rw [bd _ ⟨_,(eq p).symm⟩,eq,B.time,add_eq_left]
    rcases dir with h|h <;> simp [h]
  · rw [op]
    exact B.prod.1.isOpen_range.preimage ei.continuous

structure RealSlab (H : Height R) (a b : ℝ) (U V : Cut L R) where
  D : Cobordism U.M V.M
  j : D.W.X → R.W.X
  emb : IsEmbedding j
  plots : ∀ z, matchesAt (charts D.W.smooth) (charts R.W.smooth) j z
  image : range j = slab H.h a b
  left : j ∘ D.incoming.map = U.i
  right : j ∘ D.outgoing.map = V.i

theorem boundaryLevels {C : Cobordism L M} {i : C.W.X → R.W.X}
    (ei : IsEmbedding i) (bot : range (i ∘ C.incoming.map) = level H.h a)
    (top : range (i ∘ C.outgoing.map) = level H.h b) (x : C.W.X) :
    x ∈ boundary C.W.smooth ↔ H.h (i x) = a ∨ H.h (i x) = b := by
  constructor
  · intro hx
    have he : (⟨x,hx⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪
        range C.outgoing.incl := by rw [C.cover]; trivial
    rcases he with ⟨y,hy⟩|⟨y,hy⟩
    · exact .inl (bot.subset ⟨y,congrArg (i ∘ Subtype.val) hy⟩)
    · exact .inr (top.subset ⟨y,congrArg (i ∘ Subtype.val) hy⟩)
  · rintro (h|h)
    · obtain ⟨y,hy⟩ := bot.symm.subset h
      rw [← ei.injective (show i (C.incoming.map y) = i x from hy)]
      exact (C.incoming.incl y).property
    · obtain ⟨y,hy⟩ := top.symm.subset h
      rw [← ei.injective (show i (C.outgoing.map y) = i x from hy)]
      exact (C.outgoing.incl y).property

theorem joinSlab {lo : L.X → R.W.X}
    (bot : range lo = level H.h 0)
    (P : Piece H a b k q) (ha : 0 < a) (hu : Subcut H lo a U) (hv : Subcut H lo b V)
    (T : RealSlab H a b U V) :
    Nonempty (LowerBatchPair.Join U.C T.D V.C) := by
  obtain ⟨lu,i,ei,pi,ri,bi,ti⟩ := hu
  obtain ⟨lv,j,ej,pj,rj,bj,tj⟩ := hv
  obtain ⟨w,wa,wb,⟨B⟩⟩ := bandExists U ha P.interval.2.1 P.interval.2.2 (regularEnds P).1 lu
  have pw := B.pos
  let neg : Ico (0:ℝ) w → Ioo (-w) w :=
    fun t => ⟨-t.val,neg_lt_neg t.property.2,by linarith [t.property.1]⟩
  let pos : Ico (0:ℝ) w → Ioo (-w) w :=
    fun t => ⟨t.val,by linarith [t.property.1],t.property.2⟩
  have en : IsEmbedding neg := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal)
  have ep : IsEmbedding pos := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have ns (p) : B.j p ∈ range i ↔ p.2 ∈ range neg := by
    rw [ri]
    change H.h (B.j p) ≤ a ↔ _
    rw [B.time]
    constructor
    · intro h
      exact ⟨⟨-p.2.val,by constructor <;> linarith [p.2.property.1]⟩,Subtype.ext (neg_neg _)⟩
    · rintro ⟨t,ht⟩
      rw [← ht]
      change a + -t.val ≤ a
      linarith [t.property.1]
  have ps (p) : B.j p ∈ range T.j ↔ p.2 ∈ range pos := by
    rw [T.image]
    change H.h (B.j p) ∈ Icc a b ↔ _
    rw [B.time]
    constructor
    · intro h
      exact ⟨⟨p.2.val,by linarith [h.1],p.2.property.2⟩,rfl⟩
    · rintro ⟨t,ht⟩
      rw [← ht]
      change a+t.val ∈ Icc a b
      constructor <;> linarith [t.property.1,t.property.2]
  obtain ⟨l,wl,el⟩ := B.collar ei pi U.C.outgoing ti neg en (.inr fun _ => rfl) ns (by
    intro x hx
    rw [boundaryLevels (C := U.C) (H := H) (a := 0) (b := a) ei (by rw [bi,bot]) (by rw [ti,lu])]
    exact or_iff_right (by linarith [(B.image.subset hx).1]))
  obtain ⟨r,wr,er⟩ := B.collar T.emb T.plots T.D.incoming T.left pos ep (.inl fun _ => rfl) ps (by
    intro x hx
    rw [boundaryLevels (C := T.D) (H := H) (a := a) (b := b) T.emb
      (by rw [T.left,lu]) (by rw [T.right,lv])]
    exact or_iff_left (by linarith [(B.image.subset hx).2]))
  obtain ⟨f,ef,fe,fp⟩ := liftInto ej pj ei pi (by
    rw [ri,rj]
    exact fun x hx => le_trans hx P.interval.2.1.le)
  obtain ⟨g,eg,ge,gp⟩ := liftInto ej pj T.emb T.plots (by
    rw [T.image,rj]
    exact fun x hx => hx.2)
  obtain ⟨s,es,se,sp⟩ := liftInto ej pj B.prod.1.isEmbedding B.prod.2 (by
    rw [B.image,rj]
    exact fun x hx => le_trans (le_of_lt hx.2) wb.le)
  have openS : IsOpen (range s) := by
    rw [← preimage_image_eq (range s) ej.injective,← range_comp,es]
    exact B.prod.1.isOpen_range.preimage ej.continuous
  have seam : ∃ m : U.M.X × Ioo (-l.width) r.width → V.C.W.X,
      openProduct (pair (charts U.M.smooth) (ambient Subtype.val)) (charts V.C.W.smooth) m ∧
      ∀ p, j (m p) = B.j (p.1,⟨p.2.val,⟨by rw [← wl]; exact p.2.property.1,by
        rw [← wr]; exact p.2.property.2⟩⟩) := by
    clear el er
    generalize l.width = w₁ at wl ⊢
    generalize r.width = w₂ at wr ⊢
    subst w₁ w₂
    exact ⟨s,⟨⟨se,openS⟩,sp⟩,congrFun es⟩
  obtain ⟨m,mp,me⟩ := seam
  refine ⟨⟨f,g,Decomposition.plotEmbedding (X := U.C.W) (Y := V.C.W) fe fp,
    Decomposition.plotEmbedding (X := T.D.W) (Y := V.C.W) ge gp,fp,gp,?_,?_,?_,?_,
    l,r,m,mp,?_,?_⟩⟩
  · funext x
    apply ej.injective
    exact (congrFun bj x).trans ((congrFun bi x).symm.trans (congrFun ef _).symm)
  · funext x
    apply ej.injective
    exact (congrFun tj x).trans ((congrFun T.right x).symm.trans (congrFun eg _).symm)
  · intro x y
    rw [← ej.injective.eq_iff,show j (f x) = i x from congrFun ef x,
      show j (g y) = T.j y from congrFun eg y]
    constructor
    · intro h
      have h₁ : H.h (i x) ≤ a := ri.subset (mem_range_self x)
      have h₂ : a ≤ H.h (T.j y) := (T.image.subset (mem_range_self y)).1
      rw [← h] at h₂
      obtain ⟨z,hz⟩ := lu.symm.subset (le_antisymm h₁ h₂)
      exact ⟨z,ei.injective ((congrFun ti z).trans hz),
        T.emb.injective ((congrFun T.left z).trans (hz.trans h))⟩
    · rintro ⟨z,rfl,rfl⟩
      exact (congrFun ti z).trans (congrFun T.left z).symm
  · intro x
    rcases le_total (H.h (j x)) a with h|h
    · obtain ⟨z,hz⟩ := ri.symm.subset h
      exact ⟨.inl z,ej.injective ((congrFun ef z).trans hz)⟩
    · obtain ⟨z,hz⟩ := T.image.symm.subset ⟨h,rj.subset (mem_range_self x)⟩
      exact ⟨.inr z,ej.injective ((congrFun eg z).trans hz)⟩
  · intro p h
    apply ej.injective
    rw [me,show ∀ x, j (f x) = i x from congrFun ef,el]
    exact congrArg B.j (Prod.ext (by rfl) (Subtype.ext (neg_neg _).symm))
  · intro p h
    apply ej.injective
    rw [me,show ∀ x, j (g x) = T.j x from congrFun eg,er]

theorem firstComparison {lo : L.X → R.W.X} (h : Initial lo U) (v : Subcut H lo b V)
    (T : RealSlab H 0 b U V) {y : Framing U.M k q} (A : Trace y T.D) :
    ∃ S : Step U.C.outgoing V.C.outgoing y, S.endMap = A.step.endMap ∧
      S.glue.old ∘ U.C.incoming.map = V.C.incoming.map := by
  obtain ⟨I,c,e,p,rfl,tc⟩ := h
  obtain ⟨_,j,ej,pj,rj,bj,tj⟩ := v
  have rg : range T.j = range j := by
    rw [T.image,rj]
    ext x
    exact ⟨fun hx => hx.2,fun hx => ⟨(H.bounds x).1,hx⟩⟩
  obtain ⟨f,ef,fe,fp⟩ := liftInto ej pj T.emb T.plots rg.subset
  have sf : Function.Surjective f := by
    intro x
    obtain ⟨z,hz⟩ := rg.symm.subset (mem_range_self x)
    exact ⟨z,ej.injective ((congrFun ef z).trans hz)⟩
  obtain ⟨g,hg,eg⟩ := productIdentification (W := T.D.W) (Y := V.C.W)
    (j := id) (p := charts T.D.W.smooth) ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
    Function.surjective_id ⟨fe.isOpenEmbedding_of_surjective sf,fp⟩ sf
  have top : g ∘ T.D.outgoing.map = V.C.outgoing.map := by
    funext x
    apply ej.injective
    exact (congrArg j (eg _)).trans ((congrFun ef _).trans
      ((congrFun T.right x).trans (congrFun tj x).symm))
  obtain ⟨S,bs,_,_,es⟩ := LowerBatchPair.onInitial c tc A
  obtain ⟨B,eb,ob⟩ := LowerBatchPair.moveTarget S hg top
  refine ⟨B,eb.trans es,?_⟩
  change B.glue.old ∘ I.incoming.map = _
  rw [ob,Function.comp_assoc,bs]
  funext x
  apply ej.injective
  exact (congrArg j (eg _)).trans ((congrFun ef _).trans
    ((congrFun T.left x).trans (congrFun bj x).symm))

theorem laterComparison (T : RealSlab H a b U V)
    (J : LowerBatchPair.Join U.C T.D V.C)
    {y : Framing U.M k q} (A : Trace y T.D) :
    ∃ S : Step U.C.outgoing V.C.outgoing y, S.endMap = A.step.endMap ∧
      S.glue.old ∘ U.C.incoming.map = V.C.incoming.map := by
  obtain ⟨I,c,tc⟩ := LowerBatchPair.initial U.M
  obtain ⟨S,bs,_,_,es⟩ := LowerBatchPair.onInitial c tc A
  obtain ⟨W,G,B,eq,bot⟩ := J.peel (V := I) S bs
  obtain ⟨f,hf,tf,bf⟩ := G.absorb c tc
  let := U.C.compact
  obtain ⟨P,op,_,_,ep⟩ := changeSource (F := U.C.outgoing) B f hf tf
  refine ⟨P,ep.trans (eq.trans es),?_⟩
  rw [op,Function.comp_assoc,bf,bot]

/-- Local trace comparison on the slab alone. The outgoing coordinates
are prescribed on the unchanged open exterior. -/
def SlabTrace : Prop :=
  ∀ {d : ℕ} {L : HandleData.Closed.{0} d} {R : Region.{0} d} [CompactSpace R.W.X]
    {H : Height R} {a b : ℝ} {k q : ℕ} {U V : Cut L R},
    5 ≤ d → (k = 2 ∨ k = 3) → IsEmpty R.S.X →
    range U.i = level H.h a → range V.i = level H.h b →
    ∀ (P : Piece H a b k q) (y : Framing U.M k q), U.i ∘ y.a = P.foot →
    ∃ (T : RealSlab H a b U V) (A : Trace y T.D),
      ∀ x z, P.graph (U.i x) (V.i z) →
        ∃ t : SurgeryData.complement y, t.val = x ∧ A.step.endMap.keep t = z

theorem elementaryOfSlabTrace (trace : SlabTrace) : Elementary := by
  intro d L R cp H lo a b k q U V hd hk empty _ _ bot hu hv P
  have lu : range U.i = level H.h a := by
    rcases hu with ⟨rfl,_,h⟩|⟨_,h⟩
    · exact h
    exact h.1
  obtain ⟨y,w,ew,tr,_⟩ := initially (U := U) P.dim lu (f := P.foot) P.left
  have e : w = y.a := funext fun p => faceInj U.C.outgoing (congrFun tr p)
  subst w
  obtain ⟨T,A,along⟩ := trace hd hk empty lu hv.1 P y ew
  have cmp : ∃ S : Step U.C.outgoing V.C.outgoing y, S.endMap = A.step.endMap ∧
      S.glue.old ∘ U.C.incoming.map = V.C.incoming.map := by
    rcases hu with ⟨rfl,h,_⟩ | ⟨ha,h⟩
    · exact firstComparison h hv T A
    obtain ⟨J⟩ := joinSlab bot P ha h hv T
    exact laterComparison T J A
  obtain ⟨S,es,bs⟩ := cmp
  refine ⟨y,S,ew,bs,fun x z h => ?_⟩
  obtain ⟨t,rfl,rfl⟩ := along x z h
  rw [← es,S.oldEnd]

theorem buildOfSlabTrace (trace : SlabTrace) : WindowToHandlesSpec.build :=
  buildOfElementary (elementaryOfSlabTrace trace)


open SmoothHandle

theorem slabFront (P : Piece H a b k q) {x : R.W.X}
    (hx : x ∈ frontier (slab H.h a b)) :
    (H.h x = a ∧ 0 < a) ∨ (H.h x = b ∧ b < 1) := by
  have ct := HandleBlock.scalarCont H.morse.1
  obtain ⟨ha,ab,hb⟩ := P.interval
  have h : H.h x ∈ Icc a b := (isClosed_Icc.preimage ct).frontier_subset hx
  by_contra hn
  have l : ∀ᶠ y in 𝓝 x, a ≤ H.h y := by
    rcases h.1.eq_or_lt with e|e
    · have z : a = 0 := le_antisymm (le_of_not_gt fun lt => hn (.inl ⟨e.symm,lt⟩)) ha
      exact Eventually.of_forall fun y => z ▸ (H.bounds y).1
    exact (ct.continuousAt.eventually (lt_mem_nhds e)).mono fun _ hy => hy.le
  have r : ∀ᶠ y in 𝓝 x, H.h y ≤ b := by
    rcases h.2.eq_or_lt with e|e
    · have z : b = 1 := le_antisymm hb (le_of_not_gt fun lt => hn (.inr ⟨e,lt⟩))
      exact Eventually.of_forall fun y => z ▸ (H.bounds y).2
    exact (ct.continuousAt.eventually (gt_mem_nhds e)).mono fun _ hy => hy.le
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (l.and r))

theorem slabDomain (P : Piece H a b k q) :
    Nonempty (Domain R.W.smooth (slab H.h a b)) := by
  have ct := HandleBlock.scalarCont H.morse.1
  obtain ⟨ha,ab,hb⟩ := P.interval
  apply Domains.domain (isClosed_Icc.preimage ct).frontier_subset
  intro x hx
  have h := slabFront P hx
  refine ⟨?_,?_⟩
  · rw [← R.ends,← H.bottom,← H.top]
    rintro (e|e)
    · change H.h x = 0 at e
      rcases h with ⟨e',l⟩|⟨e',l⟩ <;> linarith
    · change H.h x = 1 at e
      rcases h with ⟨e',l⟩|⟨e',l⟩ <;> linarith
  rcases h with ⟨e,ha⟩|⟨e,hb⟩
  · refine Domains.height H.downMorse.1 (fun h =>
      (regularEnds P).1 x ⟨e.ge,e.le⟩ ((H.downCrit x).mp h))
      (show H.down x = 1-a by rw [Height.down,e]) ?_
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds (e.trans_lt ab))] with y hy
    change H.h y ∈ Icc a b ↔ 1-H.h y ≤ 1-a
    rw [sub_le_sub_iff_left,mem_Icc,and_iff_left hy.le]
  · refine Domains.height H.morse.1 ((regularEnds P).2 x ⟨e.ge,e.le⟩) e ?_
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds (ab.trans_eq e.symm))] with y hy
    exact and_iff_right hy.le

theorem slabBoundary (P : Piece H a b k q) (D : Domain R.W.smooth (slab H.h a b)) :
    D.i '' boundary D.body.smooth = level H.h a ∪ level H.h b := by
  rw [D.face,← R.ends,← H.bottom,← H.top]
  obtain ⟨ha,ab,hb⟩ := P.interval
  ext x
  constructor
  · rintro (⟨h,e|e⟩|h)
    · exact .inl (le_antisymm (le_trans (le_of_eq e) ha) h.1)
    · exact .inr (le_antisymm h.2 (le_trans hb (ge_of_eq e)))
    · exact (slabFront P h).imp And.left And.left
  rintro (e|e)
  · change H.h x = a at e
    have m : x ∈ slab H.h a b := ⟨e.ge,e.le.trans ab.le⟩
    rcases ha.eq_or_lt with z|z
    · exact .inl ⟨m,.inl (e.trans z.symm)⟩
    have fr := frontier_eq (H := H.reverse) (a := 1-a)
      ⟨by linarith,by linarith⟩ (regularEnds P.reverse).2
    have f : x ∈ frontier (sublevel H.reverse.h (1-a)) :=
      fr.symm.subset (congrArg (fun t : ℝ => 1-t) e)
    exact .inr ⟨subset_closure m,fun hi => f.2 (interior_mono
      (show slab H.h a b ⊆ sublevel H.reverse.h (1-a) from
        fun _ h => sub_le_sub_left h.1 1) hi)⟩
  · change H.h x = b at e
    have m : x ∈ slab H.h a b := ⟨ab.le.trans e.ge,e.le⟩
    rcases hb.eq_or_lt with z|z
    · exact .inl ⟨m,.inr (e.trans z)⟩
    have f := (frontier_eq ⟨ha.trans_lt ab,z⟩ (regularEnds P).2).symm.subset
      (show x ∈ level H.h b from e)
    exact .inr ⟨subset_closure m,fun hi => f.2 (interior_mono
      (show slab H.h a b ⊆ sublevel H.h b from fun _ h => h.2) hi)⟩

theorem realSlabExists [CompactSpace R.W.X] (P : Piece H a b k q)
    (lu : range U.i = level H.h a) (lv : range V.i = level H.h b) :
    Nonempty (RealSlab H a b U V) := by
  obtain ⟨D⟩ := slabDomain P
  have ct := HandleBlock.scalarCont H.morse.1
  have cp : CompactSpace D.body.X := by
    rw [← isCompact_univ_iff,D.emb.isCompact_iff,image_univ,D.image]
    exact (isClosed_Icc.preimage ct).isCompact
  have ab := P.interval.2.1
  obtain ⟨f,ef,fe,fp⟩ := liftInto D.emb D.induced U.emb U.plots (by
    rw [D.image,lu]
    intro x hx
    change H.h x = a at hx
    exact ⟨hx.ge,hx.le.trans ab.le⟩)
  obtain ⟨g,eg,ge,gp⟩ := liftInto D.emb D.induced V.emb V.plots (by
    rw [D.image,lv]
    intro x hx
    change H.h x = b at hx
    exact ⟨ab.le.trans hx.ge,hx.le⟩)
  have bd : boundary D.body.smooth = range f ∪ range g := by
    apply Set.image_injective.mpr D.emb.injective
    rw [slabBoundary P D,image_union,← range_comp,← range_comp,ef,eg,lu,lv]
  have dis (x y) (h : f x = g y) : False := by
    have e : U.i x = V.i y := (congrFun ef x).symm.trans
      ((congrArg D.i h).trans (congrFun eg y))
    exact ab.ne ((show H.h (U.i x) = a from lu.subset (mem_range_self x)).symm.trans
      ((congrArg H.h e).trans (lv.subset (mem_range_self y))))
  obtain ⟨F,G,hf,hg,s,c⟩ := C3_1.makeEnds (A := U.M) (B := V.M) D.body f g
    (C3_1.paramEmb (Decomposition.plotEmbedding (X := U.M.toBody) (Y := D.body) fe fp))
    (C3_1.paramEmb (Decomposition.plotEmbedding (X := V.M.toBody) (Y := D.body) ge gp))
    dis bd
  exact ⟨⟨⟨D.body,cp,F,G,s,c⟩,D.i,D.emb,D.induced,D.image,
    (congrArg (D.i ∘ ·) hf).trans ef,(congrArg (D.i ∘ ·) hg).trans eg⟩⟩

section Comparison
open QuadraticData
variable (P : Piece H a b k q) {y : Framing U.M k q}
  (lu : range U.i = level H.h a) (ey : U.i ∘ y.a = P.foot)
include lu ey

theorem baseChange :
    ∃ e : SurgeryData.complement y ≃ₜ P.lower, ∀ p, (e p).val = U.i p.val := by
  have mem (p : SurgeryData.complement y) :
      U.i p.val ∈ level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1} := by
    refine ⟨lu.subset (mem_range_self _),?_⟩
    rintro ⟨t,ht,h⟩
    exact p.property ⟨t,ht,U.emb.injective ((congrFun ey t).trans h)⟩
  let f : SurgeryData.complement y → P.lower := fun p => ⟨_,mem p⟩
  have ef : IsEmbedding f :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (U.emb.comp IsEmbedding.subtypeVal)
  have sf : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := lu.symm.subset z.property.1
    have mx : x ∈ SurgeryData.complement y := by
      rintro ⟨p,hp,rfl⟩
      exact z.property.2 ⟨p,hp,(congrFun ey p).symm.trans hx⟩
    exact ⟨⟨x,mx⟩,Subtype.ext hx⟩
  exact ⟨(Equiv.ofBijective f ⟨ef.injective,sf⟩).toHomeomorphOfContinuousOpen
    ef.continuous (ef.isOpenEmbedding_of_surjective sf).isOpenMap,fun _ => rfl⟩

abbrev clock (P : Piece H a b k q) : QuadraticData.Time ≃ₜ Icc a b :=
  SideMorse.Trace.timeChange (by norm_num) P.interval.2.1

variable {D : Cobordism U.M N}

theorem compareBlocks (G : Gluing y P.size D) :
    ∃ (e : SurgeryData.complement y ≃ₜ P.lower) (f : D.W.X → R.W.X),
      (∀ p, (e p).val = U.i p.val) ∧ IsEmbedding f ∧ range f = slab H.h a b ∧
      (∀ z, f (G.inside z) = P.inner z) ∧
      (∀ p, f (G.outside p) = P.outer (e p.1,clock P p.2)) := by
  obtain ⟨e,he⟩ := baseChange P lu ey
  let E := e.prodCongr (clock P)
  let A := Sum.elim G.inside G.outside
  let B := Sum.elim P.inner (P.outer ∘ E)
  have cross (z p) : G.inside z = G.outside p ↔ P.inner z = P.outer (E p) := by
    rw [G.meet,P.meet]
    have time : 2*((E p).2.val-a)/(b-a)-1 = p.2.val := by
      change 2*(SideMorse.Trace.affine (-1) 1 a b p.2.val-a)/(b-a)-1 = p.2.val
      unfold SideMorse.Trace.affine
      field_simp [(sub_pos.mpr P.interval.2.1).ne']
      ring
    rw [time]
    change _ ↔ ∃ u : Rim k q, _ ∧ (e p.1).val = _
    simp only [he,← ey,Function.comp_apply,U.emb.injective.eq_iff]
  have same (x z) : A x = A z ↔ B x = B z := by
    cases x with
    | inl x =>
      cases z with
      | inl z => exact G.innerEmb.injective.eq_iff.trans P.emb.injective.eq_iff.symm
      | inr z => exact cross x z
    | inr x =>
      cases z with
      | inl z => exact eq_comm.trans ((cross z x).trans eq_comm)
      | inr z =>
        exact G.outerEmb.injective.eq_iff.trans (P.exterior.1.comp E.isEmbedding).injective.eq_iff.symm
  choose r hr using (show Function.Surjective A from G.quotient.surjective)
  let f := B ∘ r
  have eq (x) : f (A x) = B x := (same _ _).mp (hr _)
  have ct : Continuous f := G.quotient.continuous_iff.mpr (by
    rw [show f ∘ Sum.elim G.inside G.outside = B from funext eq]
    exact continuous_sum_dom.mpr ⟨P.emb.continuous,P.exterior.1.continuous.comp E.continuous⟩)
  have inj : Function.Injective f := fun x z h =>
    (hr x).symm.trans (((same (r x) (r z)).mpr h).trans (hr z))
  let := D.compact
  let := R.W.smooth.topologicalManifold.hausdorff
  refine ⟨e,f,he,(ct.isClosedEmbedding inj).isEmbedding,?_,fun z => eq (.inl z),fun p => eq (.inr p)⟩
  rw [← P.cover]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    change B (r u) ∈ _
    cases r u with
    | inl t => exact .inl (mem_range_self t)
    | inr p => exact .inr (mem_range_self (E p))
  · rintro (⟨z,rfl⟩|⟨p,rfl⟩)
    · exact ⟨_,eq (.inl z)⟩
    obtain ⟨t,rfl⟩ := E.surjective p
    exact ⟨_,eq (.inr t)⟩

/-- The comparison is smooth on each closed piece separately. -/
structure Comparison (G : Gluing y P.size D) (f : D.W.X → R.W.X) : Prop where
  emb : IsEmbedding f
  image : range f = slab H.h a b
  inner : ∀ z, matchesAt (ambient Subtype.val) (charts R.W.smooth) (f ∘ G.inside) z
  outer : ∀ z, matchesAt (pair
    (fun s u x => charts U.M.smooth s (Subtype.val ∘ u) x) (ambient Subtype.val))
    (charts R.W.smooth) (f ∘ G.outside) z
  time : ∀ x, H.h (f x) = a+(b-a)*((G.height x+1)/2)
  bottom : f ∘ D.incoming.map = U.i
  exterior : ∀ x z, P.graph (U.i x) z →
    ∃ t : SurgeryData.complement y, t.val = x ∧ f (D.outgoing.map (G.replacement.keep t)) = z

theorem comparison (G : Gluing y P.size D) :
    ∃ f, Comparison P G f := by
  obtain ⟨e,f,he,ef,rf,fi,fo⟩ := compareBlocks P lu ey G
  have tm (t) : (clock P t).val = a+(b-a)*((t.val+1)/2) := by
    change SideMorse.Trace.affine (-1) 1 a b t.val = _
    unfold SideMorse.Trace.affine
    ring
  refine ⟨f,ef,rf,?_,?_,?_,?_,?_⟩
  · rw [show f ∘ G.inside = P.inner from funext fi]
    exact P.smooth
  · intro z n s g x _
    rw [show f ∘ G.outside = P.outer ∘ Prod.map e (clock P) from funext fo]
    refine Iff.trans ?_ (P.exterior.2 _ n s (Prod.map e (clock P) ∘ g) x rfl)
    refine and_congr ?_ ?_
    · have eq : Subtype.val ∘ Prod.fst ∘ Prod.map e (clock P) ∘ g =
          U.i ∘ Subtype.val ∘ Prod.fst ∘ g := funext fun t => he _
      change _ ↔ charts R.W.smooth s (Subtype.val ∘ Prod.fst ∘ Prod.map e (clock P) ∘ g) x
      rw [eq]
      exact U.plots _ n s _ x rfl
    · constructor
      · exact SideMorse.Trace.timePlot (by norm_num) P.interval.2.1 (Prod.snd ∘ g) x
      · intro h
        have back := SideMorse.Trace.timePlot P.interval.2.1
          (show (-1:ℝ) < 1 by norm_num) (clock P ∘ Prod.snd ∘ g) x h
        change ambient Subtype.val s ((clock P).symm ∘ clock P ∘ Prod.snd ∘ g) x at back
        simpa only [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] using back
  · intro t
    obtain ⟨z,rfl⟩ := G.quotient.surjective t
    cases z with
    | inl z =>
      change H.h (f (G.inside z)) = a+(b-a)*((G.height (G.inside z)+1)/2)
      rw [fi,P.time,G.onBlock]
    | inr z =>
      change H.h (f (G.outside z)) = a+(b-a)*((G.height (G.outside z)+1)/2)
      rw [fo,P.height,G.onCylinder,tm]
  · funext x
    change f (D.incoming.map x) = U.i x
    by_cases h : x ∈ range y.a
    · obtain ⟨p,rfl⟩ := h
      obtain ⟨z,hz,ez⟩ := G.low p
      obtain ⟨w,hw,ew⟩ := P.low p
      have zw : z = w := Subtype.ext (hz.trans hw.symm)
      rw [← ez,fi,zw,ew]
      exact (congrFun ey p).symm
    have hc : x ∈ SurgeryData.complement y := fun ⟨p,_,hp⟩ => h ⟨p,hp⟩
    rw [← G.left ⟨x,hc⟩,fo,P.start,he]
    · rw [tm]; norm_num
  · rintro x z ⟨off,_,p,hx,ht,rfl⟩
    have hc : x ∈ SurgeryData.complement y := by
      rintro ⟨s,_,hs⟩
      exact off ⟨s,(congrFun ey s).symm.trans (congrArg U.i hs)⟩
    refine ⟨⟨x,hc⟩,rfl,?_⟩
    rw [← G.right,fo]
    apply congrArg P.outer
    refine Prod.ext (Subtype.ext ((he _).trans hx.symm)) (Subtype.ext ?_)
    rw [ht,tm]
    norm_num

end Comparison

/-- Relative smoothing across the lateral seam. The comparison need
only stay fixed on the incoming end and the exterior of the outgoing end. -/
def SmoothSeam : Prop :=
  ∀ {d k q : ℕ} {L N : HandleData.Closed.{0} d} {R : Region.{0} d}
    {H : Height R} {a b : ℝ} {U V : Cut L R} {D : Cobordism U.M N}
    {y : Framing U.M k q} (P : Piece H a b k q) (G : QuadraticData.Gluing y P.size D)
    (T : RealSlab H a b U V) (f : D.W.X → R.W.X),
    5 ≤ d → (k = 2 ∨ k = 3) → IsEmpty R.S.X →
    range U.i = level H.h a → range V.i = level H.h b → U.i ∘ y.a = P.foot →
    Comparison P G f →
    ∃ (g : D.W.X → T.D.W.X) (h : N.X → V.M.X),
      IsDiffeomorphism D.W.smooth T.D.W.smooth g ∧
      IsDiffeomorphism N.smooth V.M.smooth h ∧
      g ∘ D.incoming.map = T.D.incoming.map ∧ g ∘ D.outgoing.map = T.D.outgoing.map ∘ h ∧
      ∀ t, V.i (h (G.replacement.keep t)) = f (D.outgoing.map (G.replacement.keep t))

theorem slabTraceOfSmoothSeam (smooth : SmoothSeam) : SlabTrace := by
  intro d L R cp H a b k q U V hd hk empty lu lv P y ey
  have hq : 0 < q := by have := P.dim; omega
  obtain ⟨T⟩ := realSlabExists P lu lv
  obtain ⟨B⟩ := Quadratic.band_exists y P.pos hq
  obtain ⟨N,D,⟨G⟩⟩ := B.realize
  obtain ⟨f,hf⟩ := comparison P lu ey G
  obtain ⟨g,h,dg,dh,bg,tg,fix⟩ := smooth P G T f hd hk empty lu lv ey hf
  obtain ⟨A,keep,_⟩ := Surgery.ModelTrace.modelTrace G
  obtain ⟨S,old,_⟩ := NoMinima.postStep (H := T.D.outgoing) A.step dg dh tg
  obtain ⟨left,right,_⟩ := DCollar.disjoint T.D.incoming T.D.outgoing T.D.separate
  have base (x) : S.glue.old (A.parametrization (x,0)) = T.D.incoming.map x := by
    rw [old,Function.comp_apply,A.bottom]
    exact congrFun bg x
  refine ⟨T,⟨⟨left,right⟩,A.cylinder,A.parametrization,A.product,A.top,A.level,S,base⟩,?_⟩
  intro x z hz
  obtain ⟨t,ht,eq⟩ := hf.exterior _ _ hz
  refine ⟨t,ht,?_⟩
  change S.endMap.keep t = z
  have top : S.endMap.keep t = h (G.replacement.keep t) := by
    apply faceInj T.D.outgoing
    rw [S.oldEnd,old,Function.comp_apply,← A.step.oldEnd,keep]
    exact congrFun tg _
  exact V.emb.injective ((congrArg V.i top).trans ((fix t).trans eq))

theorem buildOfSmoothSeam (smooth : SmoothSeam) : WindowToHandlesSpec.build :=
  buildOfSlabTrace (slabTraceOfSmoothSeam smooth)


theorem outgoingOfDiffeo (hd : 5 ≤ d) {A B : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B}
    {g : D.W.X → E.W.X} (dg : IsDiffeomorphism D.W.smooth E.W.smooth g)
    (base : g ∘ D.incoming.map = E.incoming.map) :
    ∃ h : N.X → B.X, IsDiffeomorphism N.smooth B.smooth h ∧
      g ∘ D.outgoing.map = E.outgoing.map ∘ h := by
  cases d <;> try omega
  obtain ⟨⟨eg,pg⟩,sg⟩ := diffeoProduct (Y := D.W) (Z := E.W) dg
  have rg : range (g ∘ D.outgoing.map) = range E.outgoing.map := by
    have old : boundary D.W.smooth \ range D.incoming.map = range D.outgoing.map :=
      C3_1.unused (C3_1.swap D)
    have new : boundary E.W.smooth \ range E.incoming.map = range E.outgoing.map :=
      C3_1.unused (C3_1.swap E)
    rw [range_comp,← old,← new,← base,range_comp,Set.image_sdiff eg.injective]
    congr 1
    ext x
    obtain ⟨x,rfl⟩ := sg x
    rw [Set.mem_image]
    simp only [eg.injective.eq_iff,exists_eq_right]
    exact (regularBoundary (regularDiffeo (W := D.W) (Y := E.W) dg x)).symm
  have pm (z) : matchesAt (charts N.smooth) (charts E.W.smooth) (g ∘ D.outgoing.map) z := by
    intro n s p x hx
    exact (facePlots D.outgoing z n s p x hx).trans (pg _ n s (D.outgoing.map ∘ p) x rfl)
  choose h eq using fun z => rg.subset (mem_range_self z)
  have he : E.outgoing.map ∘ h = g ∘ D.outgoing.map := funext eq
  have emb : IsEmbedding h := (faceEmbedding E.outgoing).of_comp_iff.mp
    (by rw [he]; exact eg.isEmbedding.comp (faceEmbedding D.outgoing))
  have sur : Function.Surjective h := by
    intro x
    obtain ⟨y,hy⟩ := rg.symm.subset (mem_range_self x)
    exact ⟨y,faceInj _ ((eq y).trans hy)⟩
  have pl (z) : matchesAt (charts N.smooth) (charts B.smooth) h z := by
    intro n s p x hx
    refine (pm z n s p x hx).trans ?_
    rw [← he,Function.comp_assoc]
    exact (facePlots E.outgoing _ n s (h ∘ p) x rfl).symm
  obtain ⟨k,hk,ek⟩ := productIdentification (W := N.toBody) (Y := B.toBody)
    (j := id) (p := charts N.smooth) ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
    Function.surjective_id ⟨emb.isOpenEmbedding_of_surjective sur,pl⟩ sur
  exact ⟨h,(show k = h from funext ek) ▸ hk,he.symm⟩

def SmoothTime {A B : HandleData.Closed.{0} d} (E : Cobordism A B)
    (t : E.W.X → ℝ) : Prop :=
  ∀ n (s : Set (ModelData.Euclidean n)) (u : s → E.W.X) (x : s),
    charts E.W.smooth s u x → ambient t s u x

/-- A relative smoothing problem for a homeomorphism out of the standard
quadratic gluing. On each half both directions preserve all smooth plots.
At the bottom the homeomorphism is already smooth as a map of levels. -/
def RelativeSmoothing : Prop :=
  ∀ {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q}
    {s : ℝ} (G : QuadraticData.Gluing y s D) (f : D.W.X ≃ₜ E.W.X),
    5 ≤ d → (k = 2 ∨ k = 3) →
    (∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z) →
    (∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z) →
    f ∘ D.incoming.map = E.incoming.map →
    SmoothTime E (G.height ∘ f.symm) →
    ∃ g : D.W.X → E.W.X, IsDiffeomorphism D.W.smooth E.W.smooth g ∧
      g ∘ D.incoming.map = E.incoming.map ∧
      ∀ t, g (D.outgoing.map (G.replacement.keep t)) = f (D.outgoing.map (G.replacement.keep t))

open scoped ContDiff in
theorem smoothSeamOfRelative (smooth : RelativeSmoothing) : SmoothSeam := by
  intro d k q L N R H a b U V D y P G T f hd hk _ _ _ _ hf
  have rg := hf.image.trans T.image.symm
  choose j ej using fun x => rg.subset (mem_range_self x)
  have eq : T.j ∘ j = f := funext ej
  have emb := T.emb.of_comp_iff.mp (show IsEmbedding (T.j ∘ j) by rw [eq]; exact hf.emb)
  have sur : Function.Surjective j := by
    intro x
    obtain ⟨u,hu⟩ := rg.symm.subset (mem_range_self x)
    exact ⟨u,T.emb.injective ((ej u).trans hu)⟩
  let F := (Equiv.ofBijective j ⟨emb.injective,sur⟩).toHomeomorphOfContinuousOpen
    emb.continuous (emb.isOpenEmbedding_of_surjective sur).isOpenMap
  have transfer {X : Type} {p : Plots X} {u : X → D.W.X}
      (h : ∀ z, matchesAt p (charts R.W.smooth) (f ∘ u) z) (z) :
      matchesAt p (charts T.D.W.smooth) (F ∘ u) z := by
    intro n s v x hx
    refine (h z n s v x hx).trans ?_
    rw [← eq,Function.comp_assoc,Function.comp_assoc]
    exact (T.plots _ n s ((F ∘ u) ∘ v) x rfl).symm
  have base : F ∘ D.incoming.map = T.D.incoming.map := funext fun x =>
    T.emb.injective ((ej _).trans ((congrFun hf.bottom x).trans (congrFun T.left x).symm))
  have time : SmoothTime T.D (G.height ∘ F.symm) := by
    intro n s u x hu
    have ht := RegularSlab.scalarPlot H.morse.1 ((T.plots _ n s u x rfl).mp hu)
    let c := fun t : ℝ => 2*((t-a)/(b-a))-1
    apply SmoothHandle.Gluing.transfer ht isOpen_univ (mem_univ _)
      (show ContDiff ℝ ∞ c by unfold c; fun_prop).contDiffOn
    refine Filter.Eventually.of_forall fun z => ?_
    change c (H.h (T.j (u z))) = G.height (F.symm (u z))
    have e : T.j (u z) = f (F.symm (u z)) := by
      rw [← ej]
      exact congrArg T.j (F.apply_symm_apply _).symm
    rw [e,hf.time]
    unfold c
    have ne : b-a ≠ 0 := sub_ne_zero.mpr P.interval.2.1.ne'
    field_simp
    ring
  obtain ⟨g,dg,bg,fix⟩ := smooth (E := T.D) G F hd hk
    (transfer hf.inner) (transfer hf.outer) base time
  obtain ⟨h,dh,top⟩ := outgoingOfDiffeo (D := D) (E := T.D) hd dg bg
  refine ⟨g,h,dg,dh,bg,top,fun t => ?_⟩
  exact (congrFun T.right _).symm.trans ((congrArg T.j ((congrFun top _).symm.trans
    (fix t))).trans (ej _))

theorem buildOfRelativeSmoothing (smooth : RelativeSmoothing) : WindowToHandlesSpec.build :=
  buildOfSmoothSeam (smoothSeamOfRelative smooth)

end IndexGeometry.TOP08.WindowToHandles

namespace IndexGeometry.TOP08.WindowToHandles.Seam
open JointTopology HandleData Topology Filter Set
open JointTopology.RelativeTrace.Graph JointTopology.RelativeTrace.Graph.Strip
open JointTopology.RelativeTrace.Sharp JointTopology.CollarComparison
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- On a compact space, having just one preimage under a local homeomorphism
is locally constant. This works even when a level is disconnected. -/
theorem uniqueClopen {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : X → X} (cf : Continuous f) (op : IsOpenMap f) (inj : IsLocallyInjective f) :
    IsClopen {x | ∃! y, f y = x} := by
  constructor
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    by_cases h : x ∈ range f
    · obtain ⟨y,rfl⟩ := h
      obtain ⟨z,hz,ne⟩ : ∃ z, f z = f y ∧ z ≠ y := by
        by_contra! hn
        exact hx ⟨y,rfl,hn⟩
      obtain ⟨U,V,ou,ov,hy,hz',dis⟩ := t2_separation ne.symm
      filter_upwards [(op U ou).mem_nhds (show f y ∈ f '' U from ⟨y,hy,rfl⟩),
        (op V ov).mem_nhds (show f y ∈ f '' V from ⟨z,hz',hz⟩)] with t a b
      obtain ⟨u,hu,eu⟩ := a
      obtain ⟨v,hv,ev⟩ := b
      intro h
      exact disjoint_left.mp dis hu (h.unique ev eu ▸ hv)
    · filter_upwards [(isCompact_range cf).isClosed.isOpen_compl.mem_nhds h] with t ht
      exact fun he => ht he.exists
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y,rfl,hy⟩
    obtain ⟨U,o,m,i⟩ := inj y
    have out : f y ∉ f '' Uᶜ := by
      rintro ⟨z,hz,e⟩
      exact hz ((hy z e).symm ▸ m)
    filter_upwards [(op U o).mem_nhds (show f y ∈ f '' U from ⟨y,m,rfl⟩),
      (o.isClosed_compl.isCompact.image cf).isClosed.isOpen_compl.mem_nhds out] with t ht hn
    obtain ⟨z,hz,rfl⟩ := ht
    exact ⟨z,rfl,fun u hu => i (by by_contra h; exact hn ⟨u,h,hu⟩) hz hu⟩

variable {k q : ℕ}
abbrev closedBand (k q : ℕ) (r : ℝ) := band k q ×ˢ Icc (-r) r

/-- A local ambient diffeomorphism that also respects the indicated subset. -/
def LocalModel {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (F : X → X) (p : X) : Prop :=
  ∃ j : OpenPartialHomeomorph X X, p ∈ j.source ∧
    ContDiffOn ℝ ∞ j j.source ∧ ContDiffOn ℝ ∞ j.symm j.target ∧
    j.IsImage K K ∧ ∀ x ∈ j.source, j x = F x

theorem localProperties {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {F : X → X} {f : K → K} (e : ∀ x, (f x).val = F x.val)
    (h : ∀ x ∈ K, LocalModel K F x) :
    Continuous f ∧ IsOpenMap f ∧ IsLocallyInjective f := by
  refine ⟨continuous_iff_continuousAt.mpr ?_,?_,?_⟩
  · intro x
    obtain ⟨j,m,_,_,_,eq⟩ := h x x.property
    refine IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
      (((j.continuousAt m).comp continuous_subtype_val.continuousAt).congr ?_)
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (j.open_source.eventually_mem m)] with y hy
    exact (eq _ hy).trans (e y).symm
  · intro U o
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,m,_,_,im,eq⟩ := h x x.property
    obtain ⟨V,vo,rfl⟩ := isOpen_induced_iff.mp o
    have h' : (f x).val = j x := (e x).trans (eq _ m).symm
    have mem : (f x).val ∈ j '' (j.source ∩ V) := ⟨x,⟨m,hx⟩,h'.symm⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((j.isOpen_image_of_subset_source (j.open_source.inter vo) inter_subset_left).eventually_mem
        mem)] with y hy
    obtain ⟨z,⟨hz,hv⟩,he⟩ := hy
    have hK : z ∈ K := (im hz).mp (he.symm ▸ y.property)
    exact ⟨⟨z,hK⟩,hv,Subtype.ext ((e _).trans ((eq _ hz).symm.trans he))⟩
  · intro x
    obtain ⟨j,m,_,_,_,eq⟩ := h x x.property
    refine ⟨Subtype.val ⁻¹' j.source,j.open_source.preimage continuous_subtype_val,m,?_⟩
    intro a ha b hb hab
    exact Subtype.ext (j.injOn ha hb ((eq _ ha).trans ((e a).symm.trans
      ((congrArg Subtype.val hab).trans ((e b).trans (eq _ hb).symm)))))

theorem bandBijective {r : ℝ} (hr : 0 < r) {F : Total k q → Total k q}
    (h : ∀ x ∈ closedBand k q r, LocalModel (closedBand k q r) F x)
    (edge : ∀ x ∈ closedBand k q r, (F x).2 = r → F x = x)
    (fixed : ∀ z ∈ band k q, F (z,r) = (z,r)) :
    BijOn F (closedBand k q r) (closedBand k q r) := by
  let K := closedBand k q r
  have maps : MapsTo F K K := by
    intro x hx
    obtain ⟨j,m,_,_,im,eq⟩ := h x hx
    rw [← eq _ m]
    exact (im m).mpr hx
  let f : K → K := fun x => ⟨F x.val,maps x.property⟩
  have e (x : K) : (f x).val = F x.val := rfl
  have cp : CompactSpace K := isCompact_iff_compactSpace.mp (compact_band.prod isCompact_Icc)
  obtain ⟨c,o,i⟩ := localProperties e h
  have all (x : K) : ∃! y, f y = x := by
    let : Fact (-r ≤ r) := ⟨by linarith⟩
    let g : Icc (-r) r → K := fun t => ⟨(x.val.1,t.val),x.property.1,t.property⟩
    have cg : Continuous g := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have cl := (uniqueClopen c o i).preimage cg
    let t : Icc (-r) r := ⟨r,by constructor <;> linarith⟩
    have ht : ∃! y, f y = g t := by
      refine ⟨g t,Subtype.ext (fixed _ x.property.1),fun y hy => ?_⟩
      have a : F y.val = (g t).val := congrArg Subtype.val hy
      exact Subtype.ext ((edge y y.property (congrArg Prod.snd a)).symm.trans a)
    exact (cl.eq_univ ⟨t,ht⟩).symm.subset (mem_univ (⟨x.val.2,x.property.2⟩ : Icc (-r) r))
  refine ⟨maps,?_,?_⟩
  · intro x hx y hy eq
    exact congrArg Subtype.val ((all (f ⟨x,hx⟩)).unique
      (show f ⟨x,hx⟩ = _ from rfl) (show f ⟨y,hy⟩ = _ from Subtype.ext eq.symm))
  · intro x hx
    obtain ⟨y,hy,_⟩ := all ⟨x,hx⟩
    exact ⟨y,y.property,congrArg Subtype.val hy⟩

variable {F : Total k q → Total k q} {r : ℝ}

theorem mixZero (F : Total k q → Total k q) (x : Total k q) :
    mixAt F 0 x = x := by
  have hz {n : ℕ} (a b : HandleData.V n) : radialMix 0 a b = a := by
    simpa only [radialMix,blend,sub_zero,zero_smul,add_zero,one_smul] using radialMix_self 0 a
  simp [mixAt,hz,blend]

theorem mixBound (dF : ContDiff ℝ ∞ F) (fix : ∀ z, F (z,0) = (z,0)) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ z ∈ band k q, ∀ s : ℝ, |s| < δ →
      ∀ t ∈ Icc (0:ℝ) 1, regularMix F t (z,s) ∧ |(mixAt F t (z,s)).2| < r := by
  have c : Continuous (fun p : ℝ × ℝ × Tang k q =>
      |(mixAt F p.2.1 (p.2.2,p.1)).2|) := by
    have := dF.continuous
    simp only [mixAt,blend,smul_eq_mul]
    fun_prop
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), ∀ p ∈ Icc (0:ℝ) 1 ×ˢ band k q,
      |(mixAt F p.1 (p.2,s)).2| < r := by
    apply (isCompact_Icc.prod compact_band).eventually_forall_of_forall_eventually
    intro p _
    exact (c.continuousAt (x := (0,p))).eventually (gt_mem_nhds (by
      change |(mixAt F p.1 (p.2,0)).2| < r; rw [mixAt_fixed fix]; simpa using hr)) 
  obtain ⟨a,ha,le⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨b,hb,good⟩ := regularMix_width dF.continuous fix
  obtain ⟨δ,hd,lt⟩ := exists_between (lt_min hr (lt_min ha hb))
  simp only [lt_min_iff] at lt
  refine ⟨δ,hd,lt.1,fun z hz s hs t ht => ⟨good _ ht _ hz _ (hs.trans lt.2.2),?_⟩⟩
  exact le (y := s) (by simpa [Real.dist_eq] using hs.trans lt.2.1) (t,z) ⟨ht,hz⟩

theorem mixLocal {v : Total k q → ℝ} (cf : Continuous F) (cv : Continuous v)
    {p : Total k q} (good : regularMix F (v p) p)
    (hp : |p.2| < r) (small : |(mixAt F (v p) p).2| < r)
    (nice : Nice (fun x => mixAt F (v x) x) p)
    (inv : ∃ j : OpenPartialHomeomorph (Total k q) (Total k q), p ∈ j.source ∧
      (j : Total k q → Total k q) = (fun x => mixAt F (v x) x) ∧
      ContDiffOn ℝ ∞ j.symm j.target) :
    LocalModel (closedBand k q r) (fun x => mixAt F (v x) x) p := by
  obtain ⟨j,m,e,dj⟩ := inv
  have ev : ∀ᶠ x : Total k q in 𝓝 p, regularMix F (v x) x ∧
      |x.2| < r ∧ |(mixAt F (v x) x).2| < r :=
    ((cv.prodMk continuous_id).continuousAt.eventually (regularMix_near cf good)).and
    ((continuous_snd.abs.continuousAt.eventually (gt_mem_nhds hp)).and
      (nice.diff.continuousAt.snd.abs.eventually (gt_mem_nhds small)))
  obtain ⟨V,hv,ov,mv⟩ := mem_nhds_iff.mp ev
  obtain ⟨O,oo,mo,do'⟩ := nice
  refine ⟨j.restrOpen (V ∩ O) (ov.inter oo),⟨m,mv,mo⟩,?_,dj.mono fun _ hx => hx.1,
    ?_,fun x _ => congrFun e x⟩
  · change ContDiffOn ℝ ∞ j _
    rw [e]
    exact do'.mono fun _ h => h.2.2
  · intro x hx
    obtain ⟨g,i,o⟩ := hv hx.2.1
    change j x ∈ closedBand k q r ↔ _
    rw [e]
    have hi : x.2 ∈ Icc (-r) r := abs_le.mp i.le
    have ho : (mixAt F (v x) x).2 ∈ Icc (-r) r := abs_le.mp o.le
    change blend (v x) x.2 (F x).2 ∈ Icc (-r) r at ho
    simp only [closedBand,mem_prod,hi,ho,and_true,band,Metric.mem_sphere,dist_zero_right,
      mixAt,radialMix_norm g.1,radialMix_norm g.2]

structure Modification (F : Total k q → Total k q) (r : ℝ) where
  map : Total k q → Total k q
  bij : BijOn map (closedBand k q r) (closedBand k q r)
  model : ∀ p ∈ closedBand k q r, LocalModel (closedBand k q r) map p
  time : ∀ p, (map p).1.1 = p.1.1
  near : ∀ᶠ s in 𝓝 (0:ℝ), ∀ z, map (z,s) = mixAt F 1 (z,s)
  fixed : ∀ p, F p = p → map p = p
  support : ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ∀ p, ρ ≤ |p.2| → map p = p

theorem modify (dF : ContDiff ℝ ∞ F) (fix : ∀ z, F (z,0) = (z,0))
    (slope : ∀ z ∈ band k q, 0 < (fderiv ℝ F (z,0) (0,1)).2) (hr : 0 < r) :
    Nonempty (Modification F r) := by
  let u := fun w : ℝ × ℝ => 1-w.1
  let J := interpolate F u
  have ok (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) (z) (hz : z ∈ band k q) :
      Damping.AtSeam J b z := by
    apply Damping.of_interpolation (H := F) (b := 1-b)
      (interpolate_nice dF fix (show ContDiff ℝ ∞ u by unfold u; fun_prop) hz b)
      (Eventually.of_forall fun p => mixAt_fixed fix _ _) _
      (dF.differentiable (by simp) _) (slope z hz)
    · exact Eventually.of_forall fun _ => by simp only [u,Strip.interpolate,mixAt,blend,smul_eq_mul]
    · constructor <;> linarith [hb.1,hb.2]
  obtain ⟨δ,hd,lt,good⟩ := mixBound dF fix hr
  obtain ⟨ρ,χ,hρ,small,dc,range,zero,one,inv⟩ :=
    Damping.common_weight compact_band (fun _ : Unit => J) (fun _ => ok) δ hd
  let v := fun p : Total k q => 1-χ p.2
  let M := fun p => mixAt F (v p) p
  have cv : Continuous v := continuous_const.sub (dc.continuous.comp continuous_snd)
  have out (p : Total k q) (h : ρ ≤ |p.2|) : M p = p := by
    simp only [M,v,one _ h,sub_self,mixZero]
  have bd (p : Total k q) (hp : p ∈ closedBand k q r) (h : |p.2| ≤ ρ) :=
    good _ hp.1 _ (h.trans_lt small) (v p) (by
      unfold v; constructor <;> linarith [(range p.2).1,(range p.2).2])
  have model (p) (hp : p ∈ closedBand k q r) : LocalModel (closedBand k q r) M p := by
    rcases le_or_gt |p.2| ρ with h|h
    · exact mixLocal dF.continuous cv (bd p hp h).1 (h.trans_lt (small.trans lt))
        (bd p hp h).2 (inv () _ hp.1 _ h).1 (inv () _ hp.1 _ h).2
    let V := {x : Total k q | ρ < |x.2|}
    have o : IsOpen V := isOpen_lt continuous_const continuous_snd.abs
    exact ⟨(OpenPartialHomeomorph.refl _).restrOpen V o,⟨mem_univ _,h⟩,
      contDiff_id.contDiffOn,contDiff_id.contDiffOn,fun _ _ => Iff.rfl,
      fun x hx => (out x (le_of_lt hx.2)).symm⟩
  have edge (p) (hp : p ∈ closedBand k q r) (e : (M p).2 = r) : M p = p := by
    apply out
    by_contra! h
    have a : |(M p).2| < r := (bd p hp h.le).2
    rw [e,abs_of_pos hr] at a
    exact lt_irrefl _ a
  refine ⟨⟨M,bandBijective hr model edge (fun z _ => out _ (by
    simpa [abs_of_pos hr] using (small.trans lt).le)),model,fun _ => rfl,?_,?_,
    ρ,hρ,small.trans lt,out⟩⟩
  · exact zero.mono fun s hs z => by simp only [M,v,hs,sub_zero]
  · intro p hp
    simp [M,mixAt,hp,radialMix_self,Corner.blend_self]

abbrev halfBand (k q : ℕ) (r : ℝ) := band k q ×ˢ Icc (-r) 0

namespace Modification
variable (M : Modification F r)

include M in
theorem pos : 0 < r := by
  obtain ⟨_,h,l,_⟩ := M.support
  exact h.trans l

theorem cont {p} (hp : p ∈ closedBand k q r) : ContinuousAt M.map p := by
  obtain ⟨j,m,_,_,_,e⟩ := M.model _ hp
  exact (j.continuousAt m).congr ((j.open_source.eventually_mem m).mono e)

theorem nonpos (fix : ∀ z, F (z,0) = (z,0)) (p) (hp : p ∈ closedBand k q r) :
    (M.map p).2 ≤ 0 ↔ p.2 ≤ 0 := by
  obtain ⟨ρ,_,l,out⟩ := M.support
  have hr := M.pos
  let g := fun s : ℝ => (M.map (p.1,s)).2
  have cg : ContinuousOn g (Icc (-r) r) := by
    intro t ht
    exact ((M.cont (p := (p.1,t)) ⟨hp.1,ht⟩).snd.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have zero (s) (hs : s ∈ Icc (-r) r) (e : g s = 0) : s = 0 := by
    let x := M.map (p.1,s)
    have ex : x = (x.1,0) := Prod.ext rfl e
    have fx : M.map x = x := M.fixed _ (by rw [ex]; exact fix _)
    have hx : x ∈ closedBand k q r := M.bij.1 ⟨hp.1,hs⟩
    exact (congrArg Prod.snd (M.bij.2.1 (show (p.1,s) ∈ closedBand k q r from
      ⟨hp.1,hs⟩) hx fx.symm)).trans e
  change g p.2 ≤ 0 ↔ _
  constructor
  · intro h
    have endpt : 0 ≤ g r := by
      unfold g
      rw [out _ (by simpa [abs_of_pos hr] using l.le)]
      exact hr.le
    have sub : Icc p.2 r ⊆ Icc (-r) r := Icc_subset_Icc_left hp.2.1
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc hp.2.2 (cg.mono sub)
      (show (0:ℝ) ∈ Icc (g p.2) (g r) from ⟨h,endpt⟩)
    exact hs.1.trans_eq (zero s (sub hs) e)
  · intro h
    rcases h.eq_or_lt with e|h
    · rw [e]
      unfold g
      rw [M.fixed _ (fix _)]
    by_contra! bad
    have endpt : g (-r) ≤ 0 := by
      unfold g
      rw [out _ (by simpa [abs_of_pos hr] using l.le)]
      exact neg_nonpos.mpr hr.le
    have sub : Icc (-r) p.2 ⊆ Icc (-r) r := Icc_subset_Icc_right hp.2.2
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc hp.2.1 (cg.mono sub)
      (show (0:ℝ) ∈ Icc (g (-r)) (g p.2) from ⟨endpt,bad.le⟩)
    exact (hs.2.trans_lt h).ne (zero s (sub hs) e)

theorem halfBij (fix : ∀ z, F (z,0) = (z,0)) :
    BijOn M.map (halfBand k q r) (halfBand k q r) := by
  have sub : halfBand k q r ⊆ closedBand k q r :=
    prod_mono_right (Icc_subset_Icc_right M.pos.le)
  refine ⟨fun p hp => ⟨(M.bij.1 (sub hp)).1,(M.bij.1 (sub hp)).2.1,
    (M.nonpos fix p (sub hp)).mpr hp.2.2⟩,M.bij.2.1.mono sub,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := M.bij.2.2 (sub hy)
  exact ⟨x,⟨hx.1,hx.2.1,(M.nonpos fix x hx).mp hy.2.2⟩,rfl⟩

end Modification

open JointTopology.SmoothHandle.Gluing in
theorem matchesModel {K S : Set (Total k q)} {e : K ≃ₜ K}
    (eq : ∀ p : K, (e p).val = F p.val) (p : K) (h : LocalModel S F p.val) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) e p := by
  obtain ⟨j,m,dj,di,_,a⟩ := h
  rintro n s f x rfl
  constructor
  · intro hf
    apply transfer hf j.open_source m dj
    filter_upwards [(ambientContinuous hf).eventually (j.open_source.eventually_mem m)]
      with y hy
    exact (a _ hy).trans (eq _).symm
  · intro hf
    have m' : (e (f x)).val ∈ j.target := by
      rw [eq,← a _ m]
      exact j.map_source m
    have c : ContinuousAt f x := by
      have ce : ContinuousAt (e ∘ f) x :=
        IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr (ambientContinuous hf)
      simpa [Function.comp_def] using e.symm.continuous.continuousAt.comp ce
    apply transfer hf j.open_target m' di
    filter_upwards [(continuous_subtype_val.continuousAt.comp c).eventually
      (j.open_source.eventually_mem m)] with y hy
    change j.symm (e (f y)).val = (f y).val
    change (f y).val ∈ j.source at hy
    rw [eq,← a _ hy,j.left_inv hy]

theorem Modification.negative (M : Modification F r) (fix : ∀ z, F (z,0) = (z,0)) :
    ∃ e : halfBand k q r ≃ₜ halfBand k q r,
      (∀ p, (e p).val = M.map p.val) ∧
      ∀ p, matchesAt (ambient Subtype.val) (ambient Subtype.val) e p := by
  have sub : halfBand k q r ⊆ closedBand k q r :=
    prod_mono_right (Icc_subset_Icc_right M.pos.le)
  have cp : CompactSpace (halfBand k q r) :=
    isCompact_iff_compactSpace.mp (compact_band.prod isCompact_Icc)
  let a := Equiv.ofBijective _ (M.halfBij fix).bijective
  have ca : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
      ((M.cont (sub x.property)).comp continuous_subtype_val.continuousAt)
  exact ⟨ca.homeoOfEquivCompactToT2,fun _ => rfl,fun p =>
    matchesModel (fun _ => rfl) p (M.model _ (sub p.property))⟩

theorem extendById {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space Y] {j : X → Y} (cj : Continuous j)
    (ij : Function.Injective j) (e : X ≃ₜ X)
    (moved : ∀ x, e x ≠ x → j x ∈ interior (range j)) :
    ∃ a : Y ≃ₜ Y, (∀ x, a (j x) = j (e x)) ∧ (∀ y ∉ range j, a y = y) := by
  let f := Function.extend j (j ∘ e) id
  have onj (x) : f (j x) = j (e x) := ij.extend_apply _ _ _
  have off (y) (hy : y ∉ range j) : f y = y := Function.extend_apply' _ _ _ hy
  have bd (y) (hy : y ∉ interior (range j)) : f y = y := by
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      rw [onj,show e x = x from Classical.byContradiction (fun a => hy (moved x a))]
    exact off _ h
  have cf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    have eq : f ⁻¹' s = j '' ((j ∘ e) ⁻¹' s) ∪ ((interior (range j))ᶜ ∩ s) := by
      ext y
      constructor
      · intro hy
        by_cases h : y ∈ range j
        · obtain ⟨x,rfl⟩ := h
          exact Or.inl ⟨x,show j (e x) ∈ s from (onj x) ▸ (show f (j x) ∈ s from hy),rfl⟩
        exact Or.inr ⟨fun a => h (interior_subset a),(off _ h) ▸ (show f y ∈ s from hy)⟩
      · rintro (⟨x,h,rfl⟩|⟨h,h'⟩)
        · exact mem_preimage.mpr ((onj x).symm ▸ (show j (e x) ∈ s from h))
        exact mem_preimage.mpr ((bd y h).symm ▸ h')
    rw [eq]
    exact ((hs.preimage (cj.comp e.continuous)).isCompact.image cj).isClosed.union
      (isOpen_interior.isClosed_compl.inter hs)
  have bij : Function.Bijective f := by
    constructor
    · intro y z h
      by_cases hy : y ∈ range j <;> by_cases hz : z ∈ range j
      · obtain ⟨x,rfl⟩ := hy
        obtain ⟨w,rfl⟩ := hz
        rw [onj,onj] at h
        exact congrArg j (e.injective (ij h))
      · obtain ⟨x,rfl⟩ := hy
        rw [onj,off _ hz] at h
        exact (hz ⟨_,h⟩).elim
      · obtain ⟨x,rfl⟩ := hz
        rw [onj,off _ hy] at h
        exact (hy ⟨_,h.symm⟩).elim
      · rwa [off _ hy,off _ hz] at h
    · intro y
      by_cases hy : y ∈ range j
      · obtain ⟨x,rfl⟩ := hy
        exact ⟨j (e.symm x),by rw [onj,e.apply_symm_apply]⟩
      exact ⟨y,off _ hy⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cf,onj,off⟩

open SurgeryData
variable {w : ℝ}

def pack (p : QuadraticData.Side k q w) : Total k q :=
  (((p.2.1.val + 1)/2,QuadraticData.dirs p.1),p.2.2.val)

theorem pack_mem (p : QuadraticData.Side k q w) : (pack p).1 ∈ band k q := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change (0:ℝ) ≤ (p.2.1.val+1)/2
    linarith [p.2.1.property.1]
  · change (p.2.1.val+1)/2 ≤ (1:ℝ)
    linarith [p.2.1.property.2]
  · simpa [pack,QuadraticData.dirs] using p.1.1.property
  · simpa [pack,QuadraticData.dirs] using p.1.2.property

def unpack (lt : r < w) (x : halfBand k q r) : QuadraticData.Side k q w :=
  ((⟨x.val.1.2.1,by simpa using x.property.1.2.1⟩,
    ⟨x.val.1.2.2,by simpa using x.property.1.2.2⟩),
   ⟨2*x.val.1.1-1,by constructor <;> linarith [x.property.1.1.1,x.property.1.1.2]⟩,
   ⟨x.val.2,by constructor <;> linarith [x.property.2.1,x.property.2.2]⟩)

theorem pack_unpack (lt : r < w) (x : halfBand k q r) :
    pack (unpack lt x) = x.val := by
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change (2*x.val.1.1-1+1)/2 = x.val.1.1
  ring

theorem unpack_pack (lt : r < w) (p : QuadraticData.Side k q w)
    (h : p.2.2.val ∈ Icc (-r) 0) :
    unpack lt ⟨pack p,pack_mem p,h⟩ = p := by
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  change 2*((p.2.1.val+1)/2)-1 = p.2.1.val
  ring

variable {d : ℕ} {A N : HandleData.Closed.{0} d} {D : Cobordism A N}
  {y : Framing A k q} {b : ℝ} (G : QuadraticData.Gluing y b D)

def strip (lt : r < G.width) : halfBand k q r → D.W.X := G.seam ∘ unpack lt

theorem stripInj (lt : r < G.width) : Function.Injective (strip G lt) := by
  intro x z h
  have a := congrArg pack (G.smooth.1.injective h)
  exact Subtype.ext ((pack_unpack lt x).symm.trans (a.trans (pack_unpack lt z)))

theorem stripOpen (lt : r < G.width) (x : halfBand k q r)
    (h : x.val.2 ∈ Ioo (-r) 0) : strip G lt x ∈ interior (range (strip G lt)) := by
  let U := {p : QuadraticData.Side k q G.width | p.2.2.val ∈ Ioo (-r) 0}
  have o : IsOpen U := isOpen_Ioo.preimage (by fun_prop :
    Continuous (fun p : QuadraticData.Side k q G.width => p.2.2.val))
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((G.smooth.1.isOpenMap U o).mem_nhds (show strip G lt x ∈ G.seam '' U from
      ⟨unpack lt x,h,rfl⟩)) ?_)
  rintro _ ⟨p,hp,rfl⟩
  have a := Ioo_subset_Icc_self (show p.2.2.val ∈ Ioo (-r) 0 from hp)
  exact ⟨⟨pack p,pack_mem p,a⟩,congrArg G.seam (unpack_pack lt p a)⟩

theorem Modification.patch (M : Modification F r) (fix : ∀ z, F (z,0) = (z,0))
    (lt : r < G.width) :
    ∃ a : D.W.X ≃ₜ D.W.X, (∀ x ∉ range (strip G lt), a x = x) ∧
      ∀ x : halfBand k q r, ∃ z : halfBand k q r, z.val = M.map x.val ∧
        a (strip G lt x) = strip G lt z := by
  let := D.compact
  let := D.W.smooth.topologicalManifold.hausdorff
  have cp : CompactSpace (halfBand k q r) :=
    isCompact_iff_compactSpace.mp (compact_band.prod isCompact_Icc)
  obtain ⟨e,he,_⟩ := M.negative fix
  have c : Continuous (strip G lt) := G.smooth.1.continuous.comp (by unfold unpack; fun_prop)
  have moved (x) (ne : e x ≠ x) : strip G lt x ∈ interior (range (strip G lt)) := by
    apply stripOpen
    constructor
    · by_contra! h
      obtain ⟨ρ,_,l,out⟩ := M.support
      exact ne (Subtype.ext ((he x).trans (out _ (by linarith [neg_le_abs x.val.2]))))
    · by_contra! h
      have eq : x.val = (x.val.1,0) := Prod.ext rfl (le_antisymm x.property.2.2 h)
      exact ne (Subtype.ext ((he x).trans (M.fixed _ (by rw [eq]; exact fix _))))
  obtain ⟨a,ha,off⟩ := extendById c (stripInj G lt) e moved
  exact ⟨a,off,fun x => ⟨e x,he x,ha x⟩⟩

theorem stripCoords (lt : r < G.width) (x : halfBand k q r) :
    ∃ z, G.inside z = strip G lt x ∧
      QuadraticData.f z.val = 2*x.val.1.1-1 ∧ QuadraticData.r z.val = b+x.val.2 := by
  obtain ⟨z,e,h⟩ := G.minus (unpack lt x) x.property.2.2
  have pos : 0 < b+x.val.2 := by linarith [G.small.2,x.property.2.1]
  have a := Quadratic.coords_recover (unpack lt x).1 (2*x.val.1.1-1) _ pos
  refine ⟨z,e,?_⟩
  rw [h]
  exact ⟨congrArg (fun p => p.2.1) a,congrArg (fun p => p.2.2) a⟩

theorem stripHeight (lt : r < G.width) (x : halfBand k q r) :
    G.height (strip G lt x) = 2*x.val.1.1-1 := by
  obtain ⟨z,e,h,_⟩ := stripCoords G lt x
  rw [← e,G.onBlock,h]

theorem stripMeet (lt : r < G.width) (x : halfBand k q r) (p)
    (h : strip G lt x = G.outside p) : x.val.2 = 0 := by
  obtain ⟨z,e,_,a⟩ := stripCoords G lt x
  obtain ⟨u,hu,_⟩ := (G.meet z p).mp (e.trans h)
  have er : QuadraticData.r z.val = b := by
    rw [hu]
    exact congrArg (fun t => t.2.2)
      (Quadratic.coords_recover u p.2.val b (G.small.1.trans G.small.2))
  linarith

structure Patched (G : QuadraticData.Gluing y b D) (M : Modification F r)
    (lt : r < G.width) where
  a : D.W.X ≃ₜ D.W.X
  off : ∀ x ∉ range (strip G lt), a x = x
  onStrip : ∀ x : halfBand k q r, ∃ z : halfBand k q r, z.val = M.map x.val ∧
    a (strip G lt x) = strip G lt z
  bottom : ∀ x, a (D.incoming.map x) = D.incoming.map x
  outer : ∀ p, a (G.outside p) = G.outside p
  height : ∀ x, G.height (a x) = G.height x

theorem Modification.realize (M : Modification F r) (fix : ∀ z, F (z,0) = (z,0))
    (bot : ∀ x ∈ halfBand k q r, x.1.1 = 0 → F x = x)
    (lt : r < G.width) : Nonempty (Patched G M lt) := by
  obtain ⟨a,off,onS⟩ := M.patch G fix lt
  have same (p) (h : ∀ x : halfBand k q r, strip G lt x = p → F x.val = x.val) :
      a p = p := by
    by_cases hp : p ∈ range (strip G lt)
    · obtain ⟨x,rfl⟩ := hp
      obtain ⟨z,ez,eq⟩ := onS x
      rw [eq,show z = x from Subtype.ext (ez.trans (M.fixed _ (h x rfl)))]
    exact off p hp
  refine ⟨⟨a,off,onS,fun p => same _ ?_,fun p => same _ ?_,?_⟩⟩
  · intro x hx
    apply bot _ x.property
    have h := stripHeight G lt x
    rw [hx,← G.ends.left.base,G.incoming] at h
    change -1+(0:ℝ) = _ at h
    linarith
  · intro x hx
    have e : x.val = (x.val.1,0) := Prod.ext rfl (stripMeet G lt x p hx)
    rw [e]
    exact fix _
  · intro p
    by_cases hp : p ∈ range (strip G lt)
    · obtain ⟨x,rfl⟩ := hp
      obtain ⟨z,ez,eq⟩ := onS x
      rw [eq,stripHeight,stripHeight,ez,M.time]
    rw [off _ hp]

variable {B : HandleData.Closed.{0} d} {E : Cobordism A B}

/-- A common parameterization detects smoothness at interior points of its image. -/
theorem viaPlots {X : Type} {P : Plots X} {j : X → D.W.X}
    {f : D.W.X ≃ₜ E.W.X} {z : D.W.X} (hz : z ∈ interior (range j))
    (pj : ∀ x, matchesAt P (charts D.W.smooth) j x)
    (pf : ∀ x, matchesAt P (charts E.W.smooth) (f ∘ j) x) :
    matchesAt (charts D.W.smooth) (charts E.W.smooth) f z := by
  classical
  rintro n s u x rfl
  by_cases c : ContinuousAt u x
  · obtain ⟨w,_⟩ := interior_subset hz
    let v : s → X := fun t => if h : u t ∈ range j then h.choose else w
    have eq : j ∘ v =ᶠ[𝓝 x] u := by
      filter_upwards [c.eventually (mem_interior_iff_mem_nhds.mp hz)] with t ht
      simp only [Function.comp_apply,v]
      split
      · exact ht.choose_spec
      · contradiction
    exact (DGlue.chartsCongr _ eq).symm.trans ((pj _ n s v x rfl).symm.trans
      ((pf _ n s v x rfl).trans (DGlue.chartsCongr _ (eq.fun_comp f))))
  · refine iff_of_false (fun h => c h.1) (fun h => c ?_)
    simpa [Function.comp_def] using f.symm.continuous.continuousAt.comp h.1

theorem away {f : D.W.X ≃ₜ E.W.X}
    (pi : ∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z)
    (po : ∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z)
    {z : D.W.X} (hz : z ∉ range G.inside ∩ range G.outside) :
    matchesAt (charts D.W.smooth) (charts E.W.smooth) f z := by
  let := D.W.smooth.topologicalManifold.hausdorff
  have cover (x) : x ∈ range G.inside ∨ x ∈ range G.outside := by
    obtain ⟨p,rfl⟩ := G.quotient.surjective x
    cases p with
    | inl v => exact Or.inl ⟨v,rfl⟩
    | inr v => exact Or.inr ⟨v,rfl⟩
  by_cases hi : z ∈ range G.inside
  · have ho : z ∉ range G.outside := fun h => hz ⟨hi,h⟩
    apply viaPlots (D := D) (E := E) _ G.innerSmooth pi
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(isCompact_range G.outerEmb.continuous).isClosed.isOpen_compl.mem_nhds ho]
      with x hx
    exact (cover x).resolve_right hx
  · apply viaPlots (D := D) (E := E) _ G.outerSmooth po
    let cp := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q b)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(isCompact_range G.innerEmb.continuous).isClosed.isOpen_compl.mem_nhds hi]
      with x hx
    exact (cover x).resolve_left hx

open JointTopology.SmoothHandle.Gluing in
theorem stripPlots (lt : r < G.width) (x : halfBand k q r) :
    matchesAt (ambient Subtype.val) (charts D.W.smooth) (strip G lt) x := by
  rintro n s p t rfl
  refine Iff.trans ?_ (G.smooth.2 _ n s (unpack lt ∘ p) t rfl)
  let j := fun a : Total k q => (a.1.2,2*a.1.1-1,a.2)
  let i := fun a : QuadraticData.Plane k q × ℝ × ℝ => (((a.2.1+1)/2,a.1),a.2.2)
  constructor
  · intro h
    exact transfer h isOpen_univ (mem_univ _)
      (show ContDiff ℝ ∞ j by unfold j; fun_prop).contDiffOn (EventuallyEq.refl _ _)
  · intro h
    exact transfer h isOpen_univ (mem_univ _)
      (show ContDiff ℝ ∞ i by unfold i; fun_prop).contDiffOn
      (Eventually.of_forall fun y => pack_unpack lt (p y))

variable {G} {M : Modification F r} {lt : r < G.width}

theorem Patched.stripPlots (P : Patched G M lt) (fix : ∀ z, F (z,0) = (z,0))
    (x : halfBand k q r) :
    matchesAt (ambient Subtype.val) (charts D.W.smooth) (P.a ∘ strip G lt) x := by
  obtain ⟨e,he,de⟩ := M.negative fix
  have eq : P.a ∘ strip G lt = strip G lt ∘ e := by
    funext t
    obtain ⟨z,hz,h⟩ := P.onStrip t
    exact h.trans (congrArg (strip G lt) (Subtype.ext (hz.trans (he t).symm)))
  rw [eq]
  rintro n s p t rfl
  exact (de _ n s p t rfl).trans (Seam.stripPlots G lt _ n s (e ∘ p) t rfl)

theorem Patched.localId (P : Patched G M lt) (x : D.W.X)
    (out : ∀ t : halfBand k q r, strip G lt t = x → t.val.2 ≤ -r) :
    P.a =ᶠ[𝓝 x] id := by
  let := D.W.smooth.topologicalManifold.hausdorff
  let cp := isCompact_iff_compactSpace.mp (show IsCompact (halfBand k q r) from
    compact_band.prod isCompact_Icc)
  obtain ⟨ρ,_,l,hρ⟩ := M.support
  let S := {t : halfBand k q r | -ρ ≤ t.val.2}
  have cl : IsClosed S := isClosed_le continuous_const (by fun_prop :
    Continuous (fun t : halfBand k q r => t.val.2))
  have c : Continuous (strip G lt) := G.smooth.1.continuous.comp (by unfold unpack; fun_prop)
  have o : x ∉ strip G lt '' S := by
    rintro ⟨t,ht,e⟩
    exact (neg_lt_neg l).not_ge ((show -ρ ≤ t.val.2 from ht).trans (out t e))
  filter_upwards [(cl.isCompact.image c).isClosed.isOpen_compl.mem_nhds o] with y hy
  by_cases h : y ∈ range (strip G lt)
  · obtain ⟨t,rfl⟩ := h
    have nh : ¬ -ρ ≤ t.val.2 := fun a => hy ⟨t,a,rfl⟩
    obtain ⟨z,hz,e⟩ := P.onStrip t
    exact e.trans (congrArg (strip G lt) (Subtype.ext (hz.trans (hρ _
      (by linarith [neg_le_abs t.val.2])))))
  exact P.off _ h

theorem Patched.away (P : Patched G M lt) (fix : ∀ z, F (z,0) = (z,0))
    {x : D.W.X} (hx : x ∉ range G.inside ∩ range G.outside) :
    matchesAt (charts D.W.smooth) (charts D.W.smooth) P.a x := by
  by_cases h : ∃ t : halfBand k q r, strip G lt t = x ∧ -r < t.val.2
  · obtain ⟨t,rfl,l⟩ := h
    have neg : t.val.2 < 0 := by
      refine lt_of_le_of_ne t.property.2.2 fun e => hx ?_
      obtain ⟨z,hz,_⟩ := stripCoords G lt t
      exact ⟨⟨z,hz⟩,⟨_,(G.plus (unpack lt t) e.ge).symm⟩⟩
    exact viaPlots (D := D) (E := D) (stripOpen G lt t ⟨l,neg⟩)
      (Seam.stripPlots G lt) (P.stripPlots fix)
  push Not at h
  have ev := P.localId x h
  rintro n s u z rfl
  by_cases c : ContinuousAt u z
  · exact (DGlue.chartsCongr _ (ev.comp_tendsto c)).symm
  refine iff_of_false (fun a => c a.1) (fun a => c ?_)
  simpa [Function.comp_def] using P.a.symm.continuous.continuousAt.comp a.1

open JointTopology.ReorderData.Lower SmoothManifolds in
theorem Patched.compare (P : Patched G M lt) (fix : ∀ z, F (z,0) = (z,0))
    {f : D.W.X ≃ₜ E.W.X}
    (pi : ∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z)
    (po : ∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z)
    (base : f ∘ D.incoming.map = E.incoming.map)
    (center : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → D.W.X) (x : s),
      p x ∈ range G.inside ∩ range G.outside →
        (charts D.W.smooth s (P.a ∘ p) x ↔ charts E.W.smooth s (f ∘ p) x)) :
    ∃ g : D.W.X → E.W.X, IsDiffeomorphism D.W.smooth E.W.smooth g ∧
      g ∘ D.incoming.map = E.incoming.map ∧
      ∀ t, g (D.outgoing.map (G.replacement.keep t)) = f (D.outgoing.map (G.replacement.keep t)) := by
  let Q : Plots D.W.X := fun s p x => charts D.W.smooth s (P.a ∘ p) x
  have h : ∀ z, matchesAt Q (charts E.W.smooth) f z := by
    rintro _ n s p x rfl
    by_cases hx : p x ∈ range G.inside ∩ range G.outside
    · exact center n s p x hx
    exact (P.away fix hx n s p x rfl).symm.trans
      (Seam.away G (E := E) (f := f) pi po hx n s p x rfl)
  obtain ⟨g,dg,eg⟩ := productIdentification (W := D.W) (Y := E.W) (p := Q)
    (j := P.a) (l := f) ⟨P.a.isOpenEmbedding,fun _ _ _ _ _ _ => Iff.rfl⟩
    P.a.surjective ⟨f.isOpenEmbedding,h⟩ f.surjective
  refine ⟨g,dg,funext fun x => ?_,fun t => ?_⟩
  · exact (congrArg g (P.bottom x).symm).trans ((eg _).trans (congrFun base x))
  · rw [← G.right]
    exact (congrArg g (P.outer _).symm).trans (eg _)


open ExteriorRank (centerRep LocalMatch)

/-- Local extension of the exterior inverse. Only its germ at the rim
and a representative in the inner half of the packed coordinates matter. -/
structure Extension (G : QuadraticData.Gluing y b D) (f : D.W.X ≃ₜ E.W.X) where
  r : ℝ
  pos : 0 < r
  lt : r < G.width
  F : Total k q → Total k q
  smooth : ContDiff ℝ ∞ F
  fixed : ∀ z, F (z,0) = (z,0)
  slope : ∀ z ∈ band k q, 0 < (fderiv ℝ F (z,0) (0,1)).2
  bot : ∀ x ∈ halfBand k q r, x.1.1 = 0 → F x = x
  inv : E.W.X → D.W.X
  center : ∀ x ∈ range G.inside ∩ range G.outside,
    LocalMatch E.W D.W inv (f x)
  outer : ∀ p, inv (f (G.outside p)) = G.outside p
  inner : ∀ t z : halfBand k q r,
    z.val = mixAt F 1 t.val → inv (f (strip G lt t)) = strip G lt z

variable {f : D.W.X ≃ₜ E.W.X}

theorem Extension.germ (J : Extension G f) {M : Modification J.F J.r}
    (P : Patched G M J.lt) {x : D.W.X} (hx : x ∈ range G.inside ∩ range G.outside) :
    P.a =ᶠ[𝓝 x] J.inv ∘ f := by
  obtain ⟨p,rfl,hp⟩ := centerRep G hx
  unfold EventuallyEq
  rw [← G.smooth.1.map_nhds_eq p,Filter.eventually_map]
  have c : Continuous (fun t : QuadraticData.Side k q G.width => t.2.2.val) := by fun_prop
  have near := c.continuousAt (x := p)
  rw [ContinuousAt,hp] at near
  filter_upwards [near.eventually M.near,near.eventually (lt_mem_nhds (neg_lt_zero.mpr J.pos))]
    with t ht h
  change P.a (G.seam t) = J.inv (f (G.seam t))
  rcases le_total 0 t.2.2.val with a|a
  · rw [G.plus t a,P.outer,J.outer]
  have m : t.2.2.val ∈ Icc (-J.r) 0 := ⟨le_of_lt h,a⟩
  let u : halfBand k q J.r := ⟨pack t,pack_mem t,m⟩
  have e : strip G J.lt u = G.seam t := congrArg G.seam (unpack_pack J.lt t m)
  obtain ⟨v,hv,ev⟩ := P.onStrip u
  rw [← e,ev]
  exact (J.inner u v (hv.trans (ht u.val.1))).symm

def ExtensionProblem : Prop :=
  ∀ {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q}
    {s : ℝ} (G : QuadraticData.Gluing y s D) (f : D.W.X ≃ₜ E.W.X),
    5 ≤ d → (k = 2 ∨ k = 3) →
    (∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z) →
    (∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z) →
    f ∘ D.incoming.map = E.incoming.map →
    SmoothTime E (G.height ∘ f.symm) →
    Nonempty (Extension G f)

theorem relativeOfExtension (ext : ExtensionProblem) : RelativeSmoothing := by
  intro d k q A B N D E y b G f hd hk pi po base time
  obtain ⟨J⟩ := ext G f hd hk pi po base time
  obtain ⟨M⟩ := modify J.smooth J.fixed J.slope J.pos
  obtain ⟨P⟩ := M.realize G J.fixed J.bot J.lt
  apply P.compare J.fixed pi po base
  intro n s p x hx
  by_cases c : ContinuousAt p x
  · exact (DGlue.chartsCongr _ ((J.germ P hx).comp_tendsto c)).trans
      (J.center _ hx n s (f ∘ p) x rfl (f.continuous.continuousAt.comp c)).symm
  refine iff_of_false (fun h => c ?_) (fun h => c ?_)
  · simpa [Function.comp_def] using P.a.symm.continuous.continuousAt.comp h.1
  · simpa [Function.comp_def] using f.symm.continuous.continuousAt.comp h.1

theorem buildOfExtension (ext : ExtensionProblem) : WindowToHandlesSpec.build :=
  buildOfRelativeSmoothing (relativeOfExtension ext)

open JointTopology.Surgery.Radial SmoothManifolds

theorem mixOne {x : Total k q} (hx : x.1 ∈ band k q) (hy : (F x).1 ∈ band k q)
    (t : (F x).1.1 = x.1.1) : mixAt F 1 x = F x := by
  have a {n} {u v : HandleData.V n} (hu : u ∈ Metric.sphere (0 : HandleData.V n) 1)
      (hv : v ∈ Metric.sphere (0 : HandleData.V n) 1) : radialMix 1 u v = v := by
    simp only [Metric.mem_sphere,dist_zero_right] at hu hv
    simp [radialMix,hu,blend,normalizeV,hv]
  exact Prod.ext (Prod.ext t.symm (Prod.ext (a hx.2.1 hy.2.1) (a hx.2.2 hy.2.2)))
    (by simp [mixAt,blend])

/-- A smooth embedding of a closed inner strip in a possibly wider inner strip. -/
structure Transition (k q : ℕ) (r w : ℝ) where
  pos : 0 < r
  c : halfBand k q r → halfBand k q w
  cont : Continuous c
  inj : Function.Injective c
  plots : ∀ t, matchesAt (ambient Subtype.val) (ambient Subtype.val) c t
  center : ∀ t, t.val.2 = 0 → (c t).val = t.val
  time : ∀ t, (c t).val.1.1 = t.val.1.1

theorem Transition.represent (T : Transition k q r w) :
    ∃ F : Total k q → Total k q, ContDiff ℝ ∞ F ∧ (∀ z, F (z,0) = (z,0)) ∧
      (∀ z ∈ band k q, 0 < (fderiv ℝ F (z,0) (0,1)).2) ∧
      ∀ t : halfBand k q r, F t.val = (T.c t).val := by
  let cp := isCompact_iff_compactSpace.mp (show IsCompact (halfBand k q r) from
    compact_band.prod isCompact_Icc)
  let i := Subtype.val ∘ T.c
  obtain ⟨H,dH,hH⟩ := extendPlot (Subtype.val : halfBand k q r → Total k q)
    continuous_subtype_val Subtype.val_injective i
    (fun n s p x h => (T.plots _ n s p x rfl).mp h)
  obtain ⟨K,dK,hK⟩ := extendPlot i (continuous_subtype_val.comp T.cont)
    (Subtype.val_injective.comp T.inj) Subtype.val
    (fun n s p x h => (T.plots _ n s p x rfl).mpr h)
  have zero (z) (hz : z ∈ band k q) : H (z,0) = (z,0) ∧ K (z,0) = (z,0) := by
    let t : halfBand k q r := ⟨(z,0),hz,neg_nonpos.mpr T.pos.le,le_rfl⟩
    have e : i t = (z,0) := T.center t rfl
    exact ⟨(hH t).trans e,(congrArg K e.symm).trans (hK t)⟩
  have h (t : halfBand k q r) : flat H t.val = i t := by
    rw [flat,(zero _ t.property.1).1,sub_add_cancel,hH]
  have g (t : halfBand k q r) : flat K (i t) = t.val := by
    rw [flat,(zero (i t).1 (T.c t).property.1).2,sub_add_cancel,hK]
  have d : ContDiff ℝ ∞ (flat H) := by unfold flat; fun_prop
  have e : ContDiff ℝ ∞ (flat K) := by unfold flat; fun_prop
  refine ⟨flat H,d,flat_fixed _,fun z hz => ?_,h⟩
  have ev : ∀ᶠ s in 𝓝[≥] (0:ℝ), (z,(-1:ℝ)*s) ∈ halfBand k q r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds T.pos)] with s (hs : 0 ≤ s) (hr : s < r)
    exact ⟨hz,by dsimp; linarith,by dsimp; linarith⟩
  apply Damping.normal_positive (G := flat K) (b := -1) (by norm_num)
    (d.differentiable (by simp) _) (e.differentiable (by simp) _) (flat_fixed _ _)
    (Eventually.of_forall (flat_fixed _))
  · filter_upwards [ev] with s hs
    exact (congrArg (flat K) (h ⟨_,hs⟩)).trans (g ⟨_,hs⟩)
  · filter_upwards [ev.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)] with s hs
    have eq : flat H (z,-1*s) = (T.c ⟨_,hs⟩).val := h ⟨_,hs⟩
    rw [eq,neg_one_mul]
    exact neg_nonneg.mpr (T.c ⟨_,hs⟩).property.2.2

theorem innerTransfer (G : QuadraticData.Gluing y b D) (lt : r < G.width)
    (pi : ∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z)
    (x : halfBand k q r) :
    matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ strip G lt) x := by
  choose z e _ using stripCoords G lt
  have eq : strip G lt = G.inside ∘ z := (funext e).symm
  have h := stripPlots G lt x
  rw [eq] at h ⊢
  intro n s p t ht
  exact (h n s p t ht).trans ((G.innerSmooth _ n s (z ∘ p) t rfl).symm.trans
    (pi _ n s (z ∘ p) t rfl))

/-- A local inverse on the exterior that continues across the rim, respecting
height and the incoming marking. Its values away from these sets are irrelevant. -/
structure LocalInverse (G : QuadraticData.Gluing y b D) (f : D.W.X ≃ₜ E.W.X) where
  r : ℝ
  w : ℝ
  pos : 0 < r
  le : r ≤ w
  lt : w < G.width
  inv : E.W.X → D.W.X
  outer : ∀ p, inv (f (G.outside p)) = G.outside p
  plots : ∀ t, LocalMatch E.W D.W inv
    (f (strip G (le.trans_lt lt) t))
  emb : IsEmbedding (inv ∘ f ∘ strip G (le.trans_lt lt))
  into : ∀ t, inv (f (strip G (le.trans_lt lt) t)) ∈ range (strip G lt)
  time : ∀ t, G.height (inv (f (strip G (le.trans_lt lt) t))) =
    G.height (strip G (le.trans_lt lt) t)
  bottom : ∀ t, t.val.1.1 = 0 →
    inv (f (strip G (le.trans_lt lt) t)) = strip G (le.trans_lt lt) t

theorem stripWiden {r w} (l : r ≤ w) (a : w < G.width) (x : halfBand k q r) :
    ∃ t : halfBand k q w, t.val = x.val ∧ strip G a t = strip G (l.trans_lt a) x := by
  exact ⟨⟨x.val,x.property.1,(neg_le_neg l).trans x.property.2.1,x.property.2.2⟩,rfl,rfl⟩

theorem LocalInverse.extension (J : LocalInverse G f)
    (pi : ∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z) :
    Nonempty (Extension G f) := by
  let lr := J.le.trans_lt J.lt
  choose c ec using J.into
  have eq : strip G J.lt ∘ c = J.inv ∘ f ∘ strip G lr := funext ec
  let := D.W.smooth.topologicalManifold.hausdorff
  let cp := isCompact_iff_compactSpace.mp (show IsCompact (halfBand k q J.w) from
    compact_band.prod isCompact_Icc)
  have emb : IsEmbedding (strip G J.lt) :=
    ((G.smooth.1.continuous.comp (by unfold unpack; fun_prop :
      Continuous (unpack (k := k) (q := q) J.lt))).isClosedEmbedding
        (stripInj G J.lt)).isEmbedding
  have ce := emb.of_comp_iff.mp (show IsEmbedding (strip G J.lt ∘ c) by rw [eq]; exact J.emb)
  have fix (t) (h : J.inv (f (strip G lr t)) = strip G lr t) : (c t).val = t.val := by
    obtain ⟨u,hu,eu⟩ := stripWiden J.le J.lt t
    exact (congrArg Subtype.val (stripInj G J.lt ((ec t).trans (h.trans eu.symm)))).trans hu
  have center (t : halfBand k q J.r) (h : t.val.2 = 0) : (c t).val = t.val := by
    apply fix
    unfold strip
    simp only [Function.comp_apply,G.plus (unpack lr t) h.ge,J.outer]
  have time (t) : (c t).val.1.1 = t.val.1.1 := by
    have a := J.time t
    rw [← ec,stripHeight,stripHeight] at a
    linarith
  have plots (t) : matchesAt (ambient Subtype.val) (ambient Subtype.val) c t := by
    rintro n s p z rfl
    by_cases cpz : ContinuousAt p z
    · have cs : Continuous (strip G lr) := G.smooth.1.continuous.comp (by unfold unpack; fun_prop)
      refine (innerTransfer G lr pi _ n s p z rfl).trans
        ((J.plots _ n s ((f ∘ strip G lr) ∘ p) z rfl
          ((f.continuous.comp cs).continuousAt.comp cpz)).trans ?_)
      rw [← Function.comp_assoc,← eq]
      exact (stripPlots G J.lt _ n s (c ∘ p) z rfl).symm
    · exact iff_of_false (fun h => cpz (IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
        (SmoothHandle.Gluing.ambientContinuous h))) (fun h => cpz
          ((IsEmbedding.subtypeVal.comp ce).isInducing.continuousAt_iff.mpr
            (SmoothHandle.Gluing.ambientContinuous h)))
  let T : Transition k q J.r J.w := ⟨J.pos,c,ce.continuous,ce.injective,plots,center,time⟩
  obtain ⟨F,dF,fF,sF,eF⟩ := T.represent
  change ∀ t, F t.val = (c t).val at eF
  refine ⟨⟨J.r,J.pos,lr,F,dF,fF,sF,?_,J.inv,?_,J.outer,?_⟩⟩
  · intro x hx h
    exact (eF ⟨x,hx⟩).trans (fix _ (J.bottom _ h))
  · intro x hx
    obtain ⟨p,rfl,hp⟩ := centerRep G hx
    have m : p.2.2.val ∈ Icc (-J.r) 0 := by rw [hp]; exact ⟨neg_nonpos.mpr J.pos.le,le_rfl⟩
    have e : strip G lr ⟨pack p,pack_mem p,m⟩ = G.seam p := congrArg G.seam (unpack_pack lr p m)
    rw [← e]
    exact J.plots _
  · intro t z h
    have hm : (F t.val).1 ∈ band k q := by rw [eF]; exact (c t).property.1
    have ht : (F t.val).1.1 = t.val.1.1 := by rw [eF]; exact time t
    rw [mixOne t.property.1 hm ht,eF] at h
    obtain ⟨u,hu,eu⟩ := stripWiden J.le J.lt z
    exact (ec t).symm.trans ((congrArg (strip G J.lt) (Subtype.ext (h.symm.trans hu.symm))).trans eu)

def InverseProblem : Prop :=
  ∀ {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q}
    {s : ℝ} (G : QuadraticData.Gluing y s D) (f : D.W.X ≃ₜ E.W.X),
    5 ≤ d → (k = 2 ∨ k = 3) →
    (∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z) →
    (∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z) →
    f ∘ D.incoming.map = E.incoming.map →
    SmoothTime E (G.height ∘ f.symm) →
    Nonempty (LocalInverse G f)

theorem buildOfInverse (inv : InverseProblem) : WindowToHandlesSpec.build := by
  apply buildOfExtension
  intro d k q A B N D E y b G f hd hk pi po base time
  obtain ⟨J⟩ := inv G f hd hk pi po base time
  exact J.extension pi

theorem narrow (G : QuadraticData.Gluing y b D) (hw : 0 < w) (lt : w < G.width)
    {S : Set D.W.X} (h : ∀ x ∈ range G.inside ∩ range G.outside, S ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∃ l : r ≤ w, range (strip G (l.trans_lt lt)) ⊆ S := by
  let cp := isCompact_iff_compactSpace.mp (show IsCompact (halfBand k q w) from
    compact_band.prod isCompact_Icc)
  have c : Continuous (strip G lt) := G.smooth.1.continuous.comp (by unfold unpack; fun_prop)
  let v := fun x : halfBand k q w => x.val.2
  have cv : Continuous v := continuous_subtype_val.snd
  let bad := (strip G lt ⁻¹' interior S)ᶜ
  have cl : IsClosed bad := (isOpen_interior.preimage c).isClosed_compl
  have out : (0:ℝ) ∉ v '' bad := by
    rintro ⟨t,ht,e⟩
    obtain ⟨z,hz,_⟩ := stripCoords G lt t
    exact ht (mem_interior_iff_mem_nhds.mpr (h (strip G lt t)
      ⟨⟨z,hz⟩,⟨_,(G.plus (unpack lt t) e.ge).symm⟩⟩))
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp
    ((cl.isCompact.image cv).isClosed.isOpen_compl.mem_nhds out)
  obtain ⟨r,hr,lt'⟩ := exists_between (lt_min hw hd)
  obtain ⟨l,a⟩ := lt_min_iff.mp lt'
  refine ⟨r,hr,l.le,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu,eu⟩ := stripWiden l.le lt t
  rw [← eu]
  apply interior_subset
  by_contra hn
  have m : v u ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    unfold v
    rw [hu]
    constructor <;> linarith [t.property.2.1,t.property.2.2]
  exact sub m ⟨u,hn,rfl⟩

structure GermInverse (G : QuadraticData.Gluing y b D) (f : D.W.X ≃ₜ E.W.X) where
  inv : E.W.X → D.W.X
  outer : ∀ p, inv (f (G.outside p)) = G.outside p
  inj : ∀ x ∈ range G.inside ∩ range G.outside, ∃ U ∈ 𝓝 x, InjOn (inv ∘ f) U
  near : ∀ x ∈ range G.inside ∩ range G.outside, ∀ᶠ z in 𝓝 x,
    ContinuousAt (inv ∘ f) z ∧
    LocalMatch E.W D.W inv (f z) ∧
    G.height (inv (f z)) = G.height z ∧ (G.height z = -1 → inv (f z) = z)

theorem GermInverse.localInverse (J : GermInverse G f) : Nonempty (LocalInverse G f) := by
  let := D.W.smooth.topologicalManifold.hausdorff
  let cb := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q b)
  let K := range G.inside ∩ range G.outside
  let a := J.inv ∘ f
  have cp : IsCompact K := (isCompact_range G.innerEmb.continuous).inter
    (isCompact_range G.outerEmb.continuous)
  have fix (x) (h : x ∈ K) : a x = x := by
    obtain ⟨p,hp⟩ := h.2
    rw [← hp]
    exact J.outer _
  have i : InjOn a K := fun x hx y hy e => (fix x hx).symm.trans (e.trans (fix y hy))
  obtain ⟨U,o,sub,inj⟩ := i.exists_isOpen_superset cp
    (fun x hx => (J.near x hx).self_of_nhds.1) J.inj
  obtain ⟨w,hw,l⟩ := exists_between G.small.1
  let S := {z | z ∈ U ∧ a z ∈ U ∧ (z ∈ range G.inside → a z ∈ range (strip G l)) ∧ ContinuousAt a z ∧
    LocalMatch E.W D.W J.inv (f z) ∧
    G.height (a z) = G.height z ∧ (G.height z = -1 → a z = z)}
  have near (x) (hx : x ∈ K) : S ∈ 𝓝 x := by
    have c : ContinuousAt a x := (J.near x hx).self_of_nhds.1
    have h : a x ∈ U := (fix x hx).symm ▸ sub hx
    let V := {p : QuadraticData.Side k q G.width | -w < p.2.2.val}
    have ov : IsOpen V := isOpen_lt continuous_const (by fun_prop :
      Continuous (fun p : QuadraticData.Side k q G.width => p.2.2.val))
    have m : a x ∈ G.seam '' V := by
      obtain ⟨p,e,hp⟩ := centerRep G hx
      exact ⟨p,show -w < p.2.2.val by rw [hp]; linarith,e.trans (fix x hx).symm⟩
    filter_upwards [o.mem_nhds (sub hx),c.eventually (o.eventually_mem h),
      c.eventually ((G.smooth.1.isOpenMap V ov).eventually_mem m),J.near x hx]
      with z hz hu hv hh
    refine ⟨hz,hu,fun hi => ?_,hh⟩
    obtain ⟨p,hp,e⟩ := hv
    rcases le_total p.2.2.val 0 with h0|h0
    · have hm : p.2.2.val ∈ Icc (-w) 0 := ⟨le_of_lt hp,h0⟩
      exact ⟨⟨pack p,pack_mem p,hm⟩,(congrArg G.seam (unpack_pack l p hm)).trans e⟩
    · have same : a (a z) = a z := by rw [← e,G.plus p h0]; exact J.outer _
      have ez : a z = z := inj hu hz same
      have out : z ∈ range G.outside := ⟨_,(G.plus p h0).symm.trans (e.trans ez)⟩
      · obtain ⟨q,eq,hq⟩ := centerRep G ⟨hi,out⟩
        have hm : q.2.2.val ∈ Icc (-w) 0 := by rw [hq]; exact ⟨neg_nonpos.mpr hw.le,le_rfl⟩
        exact ⟨⟨pack q,pack_mem q,hm⟩,(congrArg G.seam (unpack_pack l q hm)).trans
          (eq.trans ez.symm)⟩
  obtain ⟨r,hr,le,subS⟩ := narrow G hw l near
  let j := strip G (le.trans_lt l)
  have hs (t) : j t ∈ S := subS (mem_range_self t)
  refine ⟨⟨r,w,hr,le,l,J.inv,J.outer,fun t => (hs t).2.2.2.2.1,?_,
    fun t => (hs t).2.2.1 (by obtain ⟨z,e,_⟩ := stripCoords G (le.trans_lt l) t; exact ⟨z,e⟩),fun t => (hs t).2.2.2.2.2.1,fun t ht => ?_⟩⟩
  · let cp' := isCompact_iff_compactSpace.mp (show IsCompact (halfBand k q r) from
      compact_band.prod isCompact_Icc)
    have cj : Continuous j := G.smooth.1.continuous.comp (by unfold unpack; fun_prop)
    have ca : Continuous (a ∘ j) := continuous_iff_continuousAt.mpr fun t =>
      (hs t).2.2.2.1.comp cj.continuousAt
    exact (ca.isClosedEmbedding (fun t u e => stripInj G _ (inj (hs t).1 (hs u).1 e))).isEmbedding
  · apply (hs t).2.2.2.2.2.2
    rw [stripHeight,ht]
    norm_num

def GermProblem : Prop :=
  ∀ {d k q : ℕ} {A B N : HandleData.Closed.{0} d}
    {D : Cobordism A N} {E : Cobordism A B} {y : Framing A k q}
    {s : ℝ} (G : QuadraticData.Gluing y s D) (f : D.W.X ≃ₜ E.W.X),
    5 ≤ d → (k = 2 ∨ k = 3) →
    (∀ z, matchesAt (ambient Subtype.val) (charts E.W.smooth) (f ∘ G.inside) z) →
    (∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z) →
    f ∘ D.incoming.map = E.incoming.map →
    SmoothTime E (G.height ∘ f.symm) →
    Nonempty (GermInverse G f)

theorem buildOfGerm (inv : GermProblem) : WindowToHandlesSpec.build := by
  apply buildOfInverse
  intro d k q A B N D E y b G f hd hk pi po base time
  obtain ⟨J⟩ := inv G f hd hk pi po base time
  exact J.localInverse


/-- Vector-valued division by the packed time coordinate. -/
theorem factorTime (H : Total k q → Total k q) (dH : ContDiff ℝ ∞ H) :
    ∃ Q : Total k q → Total k q, ContDiff ℝ ∞ Q ∧
      ∀ x, H x - H ((0,x.1.2),x.2) = x.1.1 • Q x := by
  let v : Total k q := ((1,0),0)
  let j := fun p : Total k q × ℝ => ((p.2*p.1.1.1,p.1.1.2),p.1.2)
  let g := fun p => fderiv ℝ H (j p) v
  have dg : ContDiff ℝ ∞ g :=
    ((dH.fderiv_right (m := ∞) (by simp)).comp
      (show ContDiff ℝ ∞ j by unfold j; fun_prop)).clm_apply contDiff_const
  refine ⟨_,HomotopyResults.smooth_integral g dg,fun x => ?_⟩
  have d (t : ℝ) : HasDerivAt (fun u => H (j (x,u))) (x.1.1 • g (x,t)) t := by
    have dj : HasDerivAt (fun u => j (x,u)) (x.1.1 • v) t := by
      simpa [j,v,Prod.smul_mk] using
        ((((hasDerivAt_id' t).mul_const x.1.1).prodMk (hasDerivAt_const t x.1.2)).prodMk
          (hasDerivAt_const t x.2))
    simpa only [map_smul,Function.comp_def,g] using
      ((dH.differentiable (by simp) (j (x,t))).hasFDerivAt.comp_hasDerivAt t dj)
  have c : Continuous (fun t : ℝ => x.1.1 • g (x,t)) :=
    by have cg := dg.continuous; fun_prop
  rw [← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => H (j (x,t)))
      (fun t _ => d t) (c.intervalIntegrable _ _)]
  simp [j]

/-- Extend packed coordinates off the exterior in a Euclidean embedding of
the target. The preliminary bottom extension B is unchanged at time zero. -/
theorem correctBottom {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {X : Type} [TopologicalSpace X] [CompactSpace X]
    {i : X → Total k q} {e : X → Y} (ci : Continuous i) (ii : Function.Injective i)
    (ce : Continuous e) (ie : Function.Injective e)
    (plots : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → X) (t : s),
      ambient i s p t ↔ ambient e s p t)
    (freeze : ∀ x, ∃ x', i x' = ((0,(i x).1.2),(i x).2))
    {B : Y → Total k q} (dB : ContDiff ℝ ∞ B)
    (base : ∀ x, (i x).1.1 = 0 → B (e x) = i x) :
    ∃ A : Y × ℝ → Total k q, ContDiff ℝ ∞ A ∧
      (∀ x, A (e x,(i x).1.1) = i x) ∧ ∀ y, A (y,0) = B y := by
  obtain ⟨j,dj,ej⟩ := extendPlot i ci ii e (fun n s p t => (plots n s p t).mp)
  let H := fun a => a - B (j a)
  obtain ⟨Q,dQ,eq⟩ := factorTime H (by unfold H; fun_prop)
  obtain ⟨g,dg,eg⟩ := extendPlot e ce ie (Q ∘ i) (fun n s p t h =>
    ambient_comp ((plots n s p t).mpr h) isOpen_univ (mem_univ _) dQ.contDiffOn)
  refine ⟨fun p => B p.1 + p.2 • g p.1,by fun_prop,fun x => ?_,fun y => by simp⟩
  obtain ⟨x',hx⟩ := freeze x
  have h := eq (i x)
  rw [← hx] at h
  unfold H at h
  rw [ej,ej,base x' (by rw [hx]),sub_self,sub_zero] at h
  change B (e x) + (i x).1.1 • g (e x) = i x
  rw [eg,Function.comp_apply,← h]
  abel

open SmoothHandle.Gluing in
theorem bodyCoordinates (W : Body.{0} d) :
    ∃ (n : ℕ) (j : W.X → ModelData.Euclidean n), IsEmbedding j ∧
      ∀ z, matchesAt (charts W.smooth) (ambient id) j z := by
  obtain ⟨n,j,hj,ij,_,a,ha⟩ := FiniteProperEmbedding.exists_finite_proper_embedding W.smooth
  obtain ⟨T,hT⟩ := standardEuclidean_exists n
  have hs := RelativeManifoldApproximation.euclideanImmersion_isSmoothEmbedding
    W.smooth T hT j hj ij ⟨a,ha⟩
  have emb : IsEmbedding j := by
    have e : j = Subtype.val ∘ a := (funext ha).symm
    rw [e]
    exact IsEmbedding.subtypeVal.comp a.isEmbedding
  refine ⟨n,j,emb,?_⟩
  rintro _ m s p x rfl
  constructor
  · intro h
    obtain ⟨c,hc,hx⟩ := W.smooth.smoothStructure.property.1.1 (p x)
    obtain ⟨U,o,mU,F,dF,eF⟩ := (hs.1 (p x)).2 c hc _ hT hx (mem_univ _)
    exact transfer (h.2 c hc hx) o mU dF (eF.comp_tendsto h.1)
  · intro h
    have c : ContinuousAt p x := emb.isInducing.continuousAt_iff.mpr (ambientContinuous h)
    refine ⟨c,fun u hu hm => ?_⟩
    obtain ⟨U,o,mU,F,dF,eF⟩ := TransversePreimage.immersion_coordinate_retraction
      W.smooth T j hs.1 (p x) (hs.2.2.1 _) u _ hu hT hm (mem_univ _)
    exact transfer h o mU dF (eF.comp_tendsto c)

open private seamTime from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.ExteriorUnpack

theorem incomingLevel (G : QuadraticData.Gluing y b D) (x) (hx : G.height x = -1) :
    x ∈ range D.incoming.map := by
  obtain ⟨p,rfl⟩ := G.quotient.surjective x
  cases p with
  | inl z =>
    change G.height (G.inside z) = -1 at hx
    rw [G.onBlock] at hx
    obtain ⟨p,hp⟩ := (Quadratic.bottom_range (k := k) (q := q)
      (G.small.1.trans G.small.2)).symm.subset (show z.val ∈
        {v ∈ QuadraticData.block k q b | QuadraticData.f v = -1} from ⟨z.property,hx⟩)
    obtain ⟨w,hw,e⟩ := G.low p
    exact ⟨_,e.symm.trans (congrArg G.inside (Subtype.ext (hw.trans hp)))⟩
  | inr p =>
    change G.height (G.outside p) = -1 at hx
    rw [G.onCylinder] at hx
    exact ⟨_,(G.left p.1).symm.trans (congrArg G.outside (Prod.ext rfl (Subtype.ext hx.symm)))⟩

theorem packInj : Function.Injective (pack (k := k) (q := q) (w := w)) := by
  intro x y h
  have a := congrArg (fun p => p.1.1) h
  change (x.2.1.val+1)/2 = (y.2.1.val+1)/2 at a
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun p => p.1.2.1) h))
    (Subtype.ext (congrArg (fun p => p.1.2.2) h)))
    (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (congrArg Prod.snd h)))

open SmoothHandle.Gluing in
theorem packPlots (G : QuadraticData.Gluing y b D) (p) :
    matchesAt (ambient pack) (charts D.W.smooth) G.seam p := by
  rintro n s u x rfl
  refine Iff.trans ?_ (G.smooth.2 _ n s u x rfl)
  let j := fun a : Total k q => (a.1.2,2*a.1.1-1,a.2)
  let i := fun a : QuadraticData.Plane k q × ℝ × ℝ => (((a.2.1+1)/2,a.1),a.2.2)
  constructor
  · intro h
    apply transfer h isOpen_univ (mem_univ _)
      (show ContDiff ℝ ∞ j by unfold j; fun_prop).contDiffOn
    filter_upwards with t
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change 2*(((u t).2.1.val+1)/2)-1 = (u t).2.1.val
    ring
  · intro h
    exact transfer h isOpen_univ (mem_univ _)
      (show ContDiff ℝ ∞ i by unfold i; fun_prop).contDiffOn (EventuallyEq.refl _ _)

theorem seamTransfer (G : QuadraticData.Gluing y b D)
    (po : ∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z)
    (base : f ∘ D.incoming.map = E.incoming.map)
    {n} {s : Set (ModelData.Euclidean n)} (p : s → QuadraticData.Side k q G.width) (x : s)
    (hp : (∀ t, 0 ≤ (p t).2.2.val) ∨ (∀ t, (p t).2.1.val = -1)) :
    ambient pack s p x ↔ charts E.W.smooth s (f ∘ G.seam ∘ p) x := by
  refine (packPlots G _ n s p x rfl).trans ?_
  rcases hp with h|h
  · let u := fun t => (G.collar ((p t).1,⟨(p t).2.2.val,h t,(p t).2.2.property.2⟩),(p t).2.1)
    have e : G.seam ∘ p = G.outside ∘ u := funext fun t => G.plus _ (h t)
    rw [e]
    exact (G.outerSmooth _ n s u x rfl).symm.trans (po _ n s u x rfl)
  · choose u hu using fun t => incomingLevel G (G.seam (p t)) ((seamTime G _).trans (h t))
    have e : G.seam ∘ p = D.incoming.map ∘ u := (funext hu).symm
    rw [e,← Function.comp_assoc,base]
    exact (ReorderData.Lower.facePlots D.incoming _ n s u x rfl).symm.trans
      (ReorderData.Lower.facePlots E.incoming _ n s u x rfl)

def zone (k q : ℕ) (w r : ℝ) : Set (QuadraticData.Side k q w) :=
  {p | |p.2.2.val| ≤ r}

theorem compactZone (_hr : 0 < r) (lt : r < w) : IsCompact (zone k q w r) := by
  let := sphereCompact (k := k)
  let := sphereCompact (k := q)
  let j : Rim k q × QuadraticData.Time × Icc (-r) r → QuadraticData.Side k q w :=
    fun p => (p.1,p.2.1,⟨p.2.2.val,(neg_lt_neg lt).trans_le p.2.2.property.1,
      p.2.2.property.2.trans_lt lt⟩)
  have eq : zone k q w r = range j := by
    ext p
    constructor
    · intro hp
      exact ⟨(p.1,p.2.1,⟨p.2.2.val,abs_le.mp hp⟩),rfl⟩
    · rintro ⟨x,rfl⟩
      exact abs_le.mpr x.2.2.property
  rw [eq]
  exact isCompact_range (show Continuous j by unfold j; fun_prop)

structure Coordinates (G : QuadraticData.Gluing y b D) (f : D.W.X ≃ₜ E.W.X) (r : ℝ) where
  map : E.W.X → Total k q
  plots : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → E.W.X) (x : s),
    charts E.W.smooth s p x → ambient map s p x
  time : ∀ z, (map (f z)).1.1 = (G.height z+1)/2
  agree : ∀ p ∈ zone k q G.width r, 0 ≤ p.2.2.val ∨ p.2.1.val = -1 →
    map (f (G.seam p)) = pack p

theorem coordinates (G : QuadraticData.Gluing y b D)
    (po : ∀ z, matchesAt (pair (fun S u x => charts A.smooth S (Subtype.val ∘ u) x)
      (ambient Subtype.val)) (charts E.W.smooth) (f ∘ G.outside) z)
    (base : f ∘ D.incoming.map = E.incoming.map)
    (time : SmoothTime E (G.height ∘ f.symm))
    (hr : 0 < r) (lt : r < G.width) : Nonempty (Coordinates G f r) := by
  obtain ⟨m,j,ej,pj⟩ := bodyCoordinates E.W
  let e := j ∘ f ∘ G.seam
  have emb := ej.comp (f.isEmbedding.comp G.smooth.1.isEmbedding)
  let U := zone k q G.width r ∩ {p | 0 ≤ p.2.2.val}
  let L := zone k q G.width r ∩ {p | p.2.1.val = -1}
  let cu : CompactSpace U := isCompact_iff_compactSpace.mp
    ((compactZone hr lt).inter_right (isClosed_le continuous_const (by fun_prop :
      Continuous (fun p : QuadraticData.Side k q G.width => p.2.2.val))))
  let cl : CompactSpace L := isCompact_iff_compactSpace.mp
    ((compactZone hr lt).inter_right (isClosed_eq (by fun_prop :
      Continuous (fun p : QuadraticData.Side k q G.width => p.2.1.val)) continuous_const))
  have test {n} {s : Set (ModelData.Euclidean n)} (p : s → QuadraticData.Side k q G.width)
      (x : s) (hp : (∀ t, 0 ≤ (p t).2.2.val) ∨ (∀ t, (p t).2.1.val = -1)) :
      ambient pack s p x ↔ ambient e s p x :=
    (seamTransfer G po base p x hp).trans (pj _ n s (f ∘ G.seam ∘ p) x rfl)
  obtain ⟨B,dB,eB⟩ := extendPlot (fun p : L => e p.val)
    (emb.continuous.comp continuous_subtype_val) (emb.injective.comp Subtype.val_injective)
    (fun p => pack p.val) (fun n s p x h =>
      (test (Subtype.val ∘ p) x (Or.inr fun t => (p t).property.2)).mpr h)
  have cp : Continuous (pack (k := k) (q := q) (w := G.width)) := by
    unfold pack QuadraticData.dirs
    fun_prop
  obtain ⟨H,dH,eH,bH⟩ := correctBottom (i := fun p : U => pack p.val)
    (e := fun p : U => e p.val) (cp.comp continuous_subtype_val)
    (packInj.comp Subtype.val_injective) (emb.continuous.comp continuous_subtype_val)
    (emb.injective.comp Subtype.val_injective)
    (fun n s p x => test (Subtype.val ∘ p) x (Or.inl fun t => (p t).property.2))
    (fun x => by
      refine ⟨⟨(x.val.1,⟨-1,le_rfl,by norm_num⟩,x.val.2.2),x.property.1,x.property.2⟩,
        Prod.ext (Prod.ext ?_ rfl) rfl⟩
      change ((-1:ℝ)+1)/2 = 0
      norm_num) dB (fun x hx => by
        change (x.val.2.1.val+1)/2 = 0 at hx
        exact eB ⟨x.val,x.property.1,show x.val.2.1.val = -1 by linarith⟩)
  let R := fun p : ModelData.Euclidean m × ℝ =>
    let v := H (p.1,(p.2+1)/2)
    (((p.2+1)/2,v.1.2),v.2)
  have dr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  refine ⟨⟨fun x => R (j x,G.height (f.symm x)),?_,?_,?_⟩⟩
  · intro n s p x h
    obtain ⟨V,o,mv,g,dg,eg⟩ := (pj _ n s p x rfl).mp h
    obtain ⟨W,u,mw,l,dl,el⟩ := time n s p x h
    refine ⟨V ∩ W,o.inter u,⟨mv,mw⟩,fun y => R (g y,l y),
      dr.comp_contDiffOn ((dg.mono inter_subset_left).prodMk (dl.mono inter_subset_right)),?_⟩
    filter_upwards [eg,el] with y hy hy'
    exact congrArg R (Prod.ext hy hy')
  · intro z
    simp [R]
  · intro p hp h
    have a : H (e p,(pack p).1.1) = pack p := by
      rcases h with h|h
      · exact eH ⟨p,hp,h⟩
      have z : (pack p).1.1 = 0 := by simp [pack,h]
      rw [z,bH]
      exact eB ⟨p,hp,h⟩
    change R (e p,G.height (f.symm (f (G.seam p)))) = pack p
    rw [f.symm_apply_apply,seamTime]
    change (((pack p).1.1,(H (e p,(pack p).1.1)).1.2),(H (e p,(pack p).1.1)).2) = _
    rw [a]

/-- The exterior inverse extends smoothly near the rim. Transfer its local
injectivity and plot equivalence back along the comparison homeomorphism. -/
theorem germ : GermProblem := by
  intro d k q A B N D E y b G f _ _ _ po base time
  obtain ⟨r,hr,lt⟩ := exists_between G.small.1
  obtain ⟨C⟩ := coordinates (E := E) (f := f) G po base time hr lt
  obtain ⟨g,outer,near⟩ := ExteriorUnpack.extend (E := E) G f hr lt C.map C.plots C.time C.agree
  have regular (x) (hx : x ∈ range G.inside ∩ range G.outside) :=
    ExteriorRank.regular (E := E) G f po g outer x hx (near x hx).1 (near x hx).2.1
  refine ⟨⟨g,outer,?_,?_⟩⟩
  · intro x hx
    obtain ⟨U,hU,inj⟩ := (regular x hx).1
    exact ⟨f ⁻¹' U, f.continuous.continuousAt.preimage_mem_nhds hU,
      fun _ ha _ hb eq => f.injective (inj ha hb eq)⟩
  · intro x hx
    have c := f.continuous.continuousAt (x := x)
    filter_upwards [c.eventually (near x hx).1, c.eventually (regular x hx).2,
      (near x hx).2.2] with z cz plots laws
    exact ⟨cz.comp f.continuous.continuousAt, plots, laws⟩

end IndexGeometry.TOP08.WindowToHandles.Seam

namespace IndexGeometry.TOP08.WindowToHandles

/-- A full two-batch window yields the two handle layers on the marked cobordism. -/
theorem build : WindowToHandlesSpec.build :=
  Seam.buildOfGerm Seam.germ

end IndexGeometry.TOP08.WindowToHandles

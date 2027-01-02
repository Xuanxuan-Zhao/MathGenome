import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSlabFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceJoin
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideExchangeCore
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

variable (P : Piece H a b k q)

theorem topFace {x : C.W.X} (h : H.h x = b) (hx : x ∈ range P.inner) :
    x ∈ range P.free := by
  obtain ⟨z,rfl⟩ := hx
  have e : f z.val = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr P.interval.2.1.ne')
    nlinarith [P.time z]
  have m : z.val ∈ range (fun p : Wall q k => (bottom P.size p).swap) := by
    rw [Quadratic.top_range P.pos]
    exact ⟨z.property,e⟩
  obtain ⟨p,hp⟩ := m
  obtain ⟨w,hw,he⟩ := P.high p
  exact ⟨p,he.symm.trans (congrArg P.inner (Subtype.ext (hw.trans hp)))⟩

theorem bottomFace {x : C.W.X} (h : H.h x = a) (hx : x ∈ range P.inner) :
    x ∈ range P.foot := by
  obtain ⟨z,rfl⟩ := hx
  have e : f z.val = -1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr P.interval.2.1.ne')
    nlinarith [P.time z]
  have m : z.val ∈ range (@bottom k q P.size) := by
    rw [Quadratic.bottom_range P.pos]
    exact ⟨z.property,e⟩
  obtain ⟨p,hp⟩ := m
  obtain ⟨w,hw,he⟩ := P.low p
  exact ⟨p,he.symm.trans (congrArg P.inner (Subtype.ext (hw.trans hp)))⟩

theorem onSeam (x : Base P) (u : Rim k q) (e : x.val = P.foot (rim u)) :
    finish P x = P.free (rim u.swap) := by
  obtain ⟨z,hz,ez⟩ := P.high (rim u.swap)
  refine Eq.trans (Eq.symm ((P.meet z (x,last P)).mpr ⟨u,?_,e⟩)) ez
  have h : 2*(b-a)/(b-a)-1 = 1 := by
    have := sub_ne_zero.mpr P.interval.2.1.ne'
    field_simp
    ring
  rw [hz,Quadratic.rim_bottom P.pos]
  change _ = recover (dirs u,2*(b-a)/(b-a)-1,P.size)
  rw [h]
  simp [recover, dirs]

theorem liftTop {y : C.W.X} (hy : H.h y = b) (out : y ∉ range P.free) :
    ∃ x : Base P, x.val ∉ range P.foot ∧ finish P x = y := by
  have m : y ∈ range P.inner ∪ range P.outer := by
    rw [P.cover]
    exact show H.h y ∈ Icc a b by rw [hy]; exact (last P).property
  obtain ⟨⟨x,t⟩,e⟩ := m.resolve_left (fun h => out (topFace P hy h))
  have et : t = last P := Subtype.ext ((P.height (x,t)).symm.trans ((congrArg H.h e).trans hy))
  subst t
  refine ⟨x,?_,e⟩
  rintro ⟨p,hp⟩
  obtain ⟨z,_,hz⟩ := P.low p
  let s : Icc a b := ⟨a,le_rfl,P.interval.2.1.le⟩
  obtain ⟨u,_,hu⟩ := (P.meet z (x,s)).mp ((hz.trans hp).trans (P.start (x,s) rfl).symm)
  exact out ⟨_,(onSeam P x u hu).symm.trans e⟩

variable {P}

namespace Track
variable (L : Track P i j)

theorem embedding : IsEmbedding L.run :=
  P.exterior.1.comp (L.emb.prodMap IsEmbedding.id)

theorem plots (z) : matchesAt (pair (wallPlots i j) (ambient Subtype.val))
    (charts C.W.smooth) L.run z := by
  intro n s g x _
  refine Iff.trans ?_ (P.exterior.2 _ n s (Prod.map L.base id ∘ g) x rfl)
  exact and_congr (L.smooth _ n s (Prod.fst ∘ g) x rfl) Iff.rfl

theorem avoids (p) : L.run p ∉ range P.inner := by
  rintro ⟨z,e⟩
  obtain ⟨u,_,hu⟩ := (P.meet z (L.base p.1,p.2)).mp e
  exact L.outside p.1 ⟨_,hu.symm⟩

theorem graph (p) : P.graph (L.low p) (L.high p) := by
  refine ⟨L.outside p,?_,(L.base p,last P),rfl,rfl,rfl⟩
  rintro ⟨v,hv⟩
  obtain ⟨z,_,hz⟩ := P.high v
  exact L.avoids (p,last P) ⟨z,hz.trans hv⟩

theorem lowEmb : IsEmbedding L.low := IsEmbedding.subtypeVal.comp L.emb

theorem highEmb : IsEmbedding L.high := by
  have e : IsEmbedding (fun p : Wall i j => (p,last P)) :=
    IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id
  exact L.embedding.comp e

theorem lowPlots (z) : matchesAt (wallPlots i j) (charts C.W.smooth) L.low z :=
  L.smooth z

theorem highPlots (z) : matchesAt (wallPlots i j) (charts C.W.smooth) L.high z := by
  intro n s g x _
  refine Iff.trans ?_ (L.plots _ n s (fun y => (g y,last P)) x rfl)
  exact ⟨fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => b,
    contDiffOn_const,Filter.EventuallyEq.rfl⟩,And.left⟩

end Track

variable (P) (Q : Piece H b c i j)
  (apart : Disjoint (range P.free) (range Q.foot))

include apart in
theorem pull : ∃ L : Track P i j, L.high = Q.foot := by
  choose g hg eg using fun p => liftTop P (y := Q.foot p)
    (Q.left.2.1 (mem_range_self _))
    (fun h => Set.disjoint_left.mp apart h (mem_range_self _))
  have eq : finish P ∘ g = Q.foot := funext eg
  have ct : Continuous g := by
    have h : Continuous (fun p => (g p,last P)) := by
      apply P.exterior.1.isInducing.continuous_iff.mpr
      exact Q.left.1.continuous.congr fun p => (eg p).symm
    exact h.fst
  have emb : IsEmbedding g := by
    have cf : Continuous (finish P) :=
      P.exterior.1.continuous.comp (continuous_id.prodMk continuous_const)
    exact IsEmbedding.of_comp ct cf (eq.symm ▸ Q.left.1)
  refine ⟨⟨g,emb,?_,hg⟩,eq⟩
  intro z n s f x hx
  refine (Q.left.2.2 z n s f x hx).trans ?_
  rw [← eq]
  refine (P.exterior.2 _ n s (fun y => (g (f y),last P)) x rfl).symm.trans ?_
  exact ⟨And.left,fun h => ⟨h,univ,isOpen_univ,mem_univ _,fun _ => b,
    contDiffOn_const,Filter.EventuallyEq.rfl⟩⟩

include apart in
theorem push : ∃ R : Track Q q k, R.low = P.free := by
  have out (p) : P.free p ∉ range Q.foot :=
    fun h => Set.disjoint_left.mp apart (mem_range_self _) h
  let g : Wall q k → Base Q := fun p =>
    ⟨P.free p,P.right.2.1 (mem_range_self _),fun h => out p (image_subset_range _ _ h)⟩
  have ct : Continuous g := P.right.1.continuous.subtype_mk _
  exact ⟨⟨g,IsEmbedding.of_comp ct continuous_subtype_val P.right.1,P.right.2.2,out⟩,rfl⟩

theorem Track.compact {P : Piece H a b k q} (L : Track P i j) : IsCompact (range L.run) := by
  let : CompactSpace (HandleData.Sphere i) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V i) 1
  let : CompactSpace (HandleData.Disk j) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V j) 1
  exact isCompact_range L.embedding.continuous

theorem innerCompact : IsCompact (range P.inner) := by
  let := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q P.size)
  exact isCompact_range P.emb.continuous

theorem innerSlab {x} (hx : x ∈ range P.inner) : H.h x ∈ Icc a b := by
  have m : x ∈ range P.inner ∪ range P.outer := Or.inl hx
  rw [P.cover] at m
  exact m

theorem Track.slab {P : Piece H a b k q} (L : Track P i j) {x} (hx : x ∈ range L.run) :
    H.h x ∈ Icc a b := by
  obtain ⟨p,rfl⟩ := hx
  change H.h (P.outer (L.base p.1,p.2)) ∈ _
  rw [P.height]
  exact p.2.property

variable {P Q}

theorem separated (L : Track P i j) (R : Track Q q k)
    (hl : L.high = Q.foot) (hr : R.low = P.free)
    (h : Disjoint (range P.free) (range Q.foot)) :
    Disjoint (range P.inner ∪ range R.run) (range L.run ∪ range Q.inner) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with hp|hp <;> rcases hy with hq|hq
  · obtain ⟨p,rfl⟩ := hq
    exact L.avoids p hp
  · have e := le_antisymm (innerSlab P hp).2 (innerSlab Q hq).1
    exact Set.disjoint_left.mp h (topFace P e hp) (bottomFace Q e hq)
  · have e := le_antisymm (L.slab hq).2 (R.slab hp).1
    refine Set.disjoint_left.mp h (show x ∈ range P.free from ?_) ?_
    · rw [← hr]
      obtain ⟨⟨p,t⟩,rfl⟩ := hp
      exact ⟨p,(Q.start (R.base p,t) ((Q.height _).symm.trans e)).symm⟩
    · rw [← hl]
      obtain ⟨⟨p,t⟩,rfl⟩ := hq
      have et : t = last P := Subtype.ext ((P.height (L.base p,t)).symm.trans e)
      subst t
      exact ⟨p,rfl⟩
  · obtain ⟨p,rfl⟩ := hp
    exact R.avoids p hq

include apart in
theorem disjointExtensions :
    ∃ (L : Track P i j) (R : Track Q q k),
      L.high = Q.foot ∧ R.low = P.free ∧
      (∀ p, P.graph (L.low p) (Q.foot p)) ∧
      (∀ p, Q.graph (P.free p) (R.high p)) ∧
      Disjoint (range P.inner ∪ range R.run) (range L.run ∪ range Q.inner) ∧
      ∃ r : Radius, ∀ p, p.1.2.val < r.val →
        C.side p ∉ (range P.inner ∪ range R.run) ∪ (range L.run ∪ range Q.inner) := by
  obtain ⟨L,hl⟩ := pull P Q apart
  obtain ⟨R,hr⟩ := push P Q apart
  refine ⟨L,R,hl,hr,?_,?_,separated L R hl hr apart,?_⟩
  · rw [← hl]
    exact L.graph
  · rw [← hr]
    exact R.graph
  exact C.escape _ (((innerCompact P).union R.compact).union (L.compact.union (innerCompact Q)))

/-- The two extended blocks admit separate compactly supported smooth cutoffs.
Both vanish on a common strip of the deleted side. -/
theorem cutoffs {A B : Set C.W.X} (ha : IsCompact A) (hb : IsCompact B)
    (dis : Disjoint A B) :
    ∃ (f g : C.W.X → ℝ) (r : Radius),
      IsSmoothReal C.W.smooth f ∧ IsSmoothReal C.W.smooth g ∧
      (∀ x, f x ∈ Icc (0:ℝ) 1 ∧ g x ∈ Icc (0:ℝ) 1) ∧
      Disjoint (tsupport f) (tsupport g) ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = 1 ∧ g y = 0) ∧
      (∀ x ∈ B, ∀ᶠ y in 𝓝 x, f y = 0 ∧ g y = 1) ∧
      ∀ p, p.1.2.val < r.val → C.side p ∉ tsupport f ∪ tsupport g := by
  let := C.W.smooth.topologicalManifold.hausdorff
  obtain ⟨f,sf,bf,⟨U,ou,au,fu⟩,sub,cf⟩ :=
    JointTopology.Partition.compactSmoothCutoff C.W.smooth A Bᶜ ha hb.isClosed.isOpen_compl
      (fun _ hx => Set.disjoint_left.mp dis hx)
  obtain ⟨g,sg,bg,⟨V,ov,bv,gv⟩,sub',cg⟩ :=
    JointTopology.Partition.compactSmoothCutoff C.W.smooth B (tsupport f)ᶜ hb
      cf.isClosed.isOpen_compl (fun _ hx hy => sub hy hx)
  obtain ⟨r,hr⟩ := C.escape _ (cf.union cg)
  have apart' : Disjoint (tsupport f) (tsupport g) :=
    Set.disjoint_left.mpr fun _ hx hy => sub' hy hx
  refine ⟨f,g,r,sf,sg,fun x => ⟨bf x,bg x⟩,apart',?_,?_,hr⟩
  · intro x hx
    filter_upwards [ou.mem_nhds (au hx)] with y hy
    have hf : f y = 1 := fu hy
    have hg : y ∉ tsupport g := Set.disjoint_left.mp apart'
      (subset_closure (show y ∈ Function.support f by simp [Function.mem_support,hf]))
    exact ⟨hf,(notMem_tsupport_iff_eventuallyEq.mp hg).eq_of_nhds⟩
  · intro x hx
    filter_upwards [ov.mem_nhds (bv hx)] with y hy
    have hg : g y = 1 := gv hy
    have hf : y ∉ tsupport f := sub'
      (subset_closure (show y ∈ Function.support g by simp [Function.mem_support,hg]))
    exact ⟨(notMem_tsupport_iff_eventuallyEq.mp hf).eq_of_nhds,hg⟩

/-- A label prescribed on both faces extends constantly along the product lines.
The hypotheses on the two footprints ensure agreement along the entire seam. -/
theorem labelPiece {X : Type*} (P : Piece H a b k q) (v : X) (w : Base P → X)
    (seam : ∀ x : Base P, ∀ u : Rim k q, x.val = P.foot (rim u) → w x = v) :
    ∃ F : C.W.X → X, (∀ z, F (P.inner z) = v) ∧ (∀ p, F (P.outer p) = w p.1) := by
  classical
  let F (x : C.W.X) := if h : x ∈ range P.outer then w h.choose.1 else v
  have outer (p) : F (P.outer p) = w p.1 := by
    unfold F
    rw [dite_eq_left (mem_range_self p)]
    exact congrArg (fun z => w z.1) (P.exterior.1.injective (mem_range_self p).choose_spec)
  refine ⟨F,fun z => ?_,outer⟩
  by_cases h : P.inner z ∈ range P.outer
  · obtain ⟨p,e⟩ := h
    obtain ⟨u,_,hu⟩ := (P.meet z p).mp e.symm
    rw [← e,outer]
    exact seam _ u hu
  exact dite_eq_right h

/-- Propagate data from the middle level through both pieces. This is an
identity of functions. It gives no transverse smoothness at the cut. -/
theorem labelPair {X : Type*} (P : Piece H a b k q) (Q : Piece H b c i j)
    (f : C.W.X → X) (u v : X) (hp : ∀ p, f (P.free p) = u) (hq : ∀ p, f (Q.foot p) = v) :
    ∃ F : C.W.X → X,
      (∀ z, F (P.inner z) = u) ∧ (∀ p, F (P.outer p) = f (finish P p.1)) ∧
      (∀ z, F (Q.inner z) = v) ∧ (∀ p, F (Q.outer p) = f p.1.val) ∧
      EqOn F f (level H.h b) := by
  obtain ⟨l,li,lo⟩ := labelPiece P u (fun x => f (finish P x))
    (fun x t e => (congrArg f (onSeam P x t e)).trans (hp _))
  obtain ⟨r,ri,ro⟩ := labelPiece Q v (fun x => f x.val)
    (fun _ _ e => (congrArg f e).trans (hq _))
  have left : EqOn l f (level H.h b) := by
    intro x hx
    have ex : H.h x = b := hx
    have m : x ∈ range P.inner ∪ range P.outer := by
      rw [P.cover]
      exact show H.h x ∈ Icc a b by rw [ex]; exact (last P).property
    rcases m with h|⟨⟨y,t⟩,rfl⟩
    · obtain ⟨p,rfl⟩ := topFace P ex h
      obtain ⟨z,_,ez⟩ := P.high p
      exact (congrArg l ez.symm).trans ((li z).trans (hp p).symm)
    · have e : t = last P := Subtype.ext ((P.height (y,t)).symm.trans ex)
      subst t
      exact lo _
  have right : EqOn r f (level H.h b) := by
    intro x hx
    have ex : H.h x = b := hx
    have m : x ∈ range Q.inner ∪ range Q.outer := by
      rw [Q.cover]
      exact show H.h x ∈ Icc b c by rw [ex]; exact ⟨le_rfl,Q.interval.2.1.le⟩
    rcases m with h|⟨p,rfl⟩
    · obtain ⟨p,rfl⟩ := bottomFace Q ex h
      obtain ⟨z,_,ez⟩ := Q.low p
      exact (congrArg r ez.symm).trans ((ri z).trans (hq p).symm)
    · exact (ro p).trans (congrArg f (Q.start p ((Q.height p).symm.trans ex)).symm)
  let F := fun x => if H.h x ≤ b then l x else r x
  have hl (x) (h : H.h x ≤ b) : F x = l x := ite_eq_left h
  have hr (x) (h : b ≤ H.h x) : F x = r x := by
    rcases h.eq_or_lt with e|e
    · exact (hl x e.symm.le).trans ((left e.symm).trans (right e.symm).symm)
    exact ite_eq_right e.not_ge
  exact ⟨F,fun z => (hl _ (innerSlab P (mem_range_self z)).2).trans (li z),
    fun p => (hl _ ((P.height p).trans_le p.2.property.2)).trans (lo p),
    fun z => (hr _ (innerSlab Q (mem_range_self z)).1).trans (ri z),
    fun p => (hr _ (p.2.property.1.trans_eq (Q.height p).symm)).trans (ro p),
    fun x hx => (hl _ (le_of_eq hx)).trans (left hx)⟩

theorem Along.side {X : Type*} {F : C.W.X → X} (h : Along P F) :
    ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
      ∀ t s : unitInterval, t.val ∈ Icc a b → s.val ∈ Icc a b →
        F (C.side (p,t)) = F (C.side (p,s)) := by
  obtain ⟨r,hr⟩ := P.fixed
  refine ⟨r,fun p hp t s ht hs => ?_⟩
  obtain ⟨⟨x,u⟩,e,hx⟩ := (hr p hp t ht).2
  obtain ⟨⟨y,v⟩,e',hy⟩ := (hr p hp s hs).2
  let a' : unitInterval := ⟨a,P.interval.1,P.interval.2.1.le.trans P.interval.2.2⟩
  have eq : x = y := Subtype.ext ((hx a' rfl).trans (hy a' rfl).symm)
  subst y
  rw [← e,← e']
  exact h x u v

include apart in
/-- Two labels for independent changes of time. They are smooth on the
middle level in the sense of restriction, and constant along each given
product line. No global regularity of the pair is asserted. -/
theorem labels :
    ∃ (F : C.W.X → ℝ × ℝ) (f g : C.W.X → ℝ) (r : Radius),
      IsSmoothReal C.W.smooth f ∧ IsSmoothReal C.W.smooth g ∧
      (∀ x, f x ∈ Icc (0:ℝ) 1 ∧ g x ∈ Icc (0:ℝ) 1) ∧
      Disjoint (tsupport f) (tsupport g) ∧
      EqOn F (fun x => (f x,g x)) (level H.h b) ∧
      (∀ p, ∀ᶠ y in 𝓝 (P.free p), (f y,g y) = ((1,0) : ℝ × ℝ)) ∧
      (∀ p, ∀ᶠ y in 𝓝 (Q.foot p), (f y,g y) = ((0,1) : ℝ × ℝ)) ∧
      Along P F ∧ Along Q F ∧
      (∀ z, F (P.inner z) = (1,0)) ∧ (∀ z, F (Q.inner z) = (0,1)) ∧
      ∀ p : C.S.X × Radius, p.2.val < r.val →
        ∀ t : unitInterval, t.val ∈ Icc a c → F (C.side (p,t)) = (0,0) := by
  obtain ⟨L,R,hl,hr,_,_,dis,_⟩ := disjointExtensions apart
  obtain ⟨f,g,w,sf,sg,bounds,supp,left,right,side⟩ :=
    cutoffs ((innerCompact P).union R.compact) (L.compact.union (innerCompact Q)) dis
  let m := fun x => (f x,g x)
  have hp (p) : m (P.free p) = (1,0) := by
    obtain ⟨z,_,e⟩ := P.high p
    obtain ⟨h₁,h₂⟩ := (left _ (.inl ⟨z,e⟩)).self_of_nhds
    exact Prod.ext h₁ h₂
  have hq (p) : m (Q.foot p) = (0,1) := by
    obtain ⟨z,_,e⟩ := Q.low p
    obtain ⟨h₁,h₂⟩ := (right _ (.inr ⟨z,e⟩)).self_of_nhds
    exact Prod.ext h₁ h₂
  obtain ⟨F,pi,po,qi,qo,mid⟩ := labelPair P Q m (1,0) (0,1) hp hq
  have pl : Along P F := fun x s t => (po (x,s)).trans (po (x,t)).symm
  have ql : Along Q F := fun x s t => (qo (x,s)).trans (qo (x,t)).symm
  obtain ⟨u,hu⟩ := pl.side
  obtain ⟨v,hv⟩ := ql.side
  let r : Radius := min (min u v) (min w H.width)
  refine ⟨F,f,g,r,sf,sg,bounds,supp,mid,?_,?_,pl,ql,pi,qi,?_⟩
  · intro p
    obtain ⟨z,_,e⟩ := P.high p
    exact (left _ (.inl ⟨z,e⟩)).mono fun _ h => Prod.ext h.1 h.2
  · intro p
    obtain ⟨z,_,e⟩ := Q.low p
    exact (right _ (.inr ⟨z,e⟩)).mono fun _ h => Prod.ext h.1 h.2
  intro p small t ht
  obtain ⟨h,h'⟩ := lt_min_iff.mp (show p.2.val < min (min u.val v.val)
    (min w.val H.width.val) from small)
  obtain ⟨pu,pv⟩ := lt_min_iff.mp h
  obtain ⟨pw,ph⟩ := lt_min_iff.mp h'
  let b' : unitInterval := ⟨b,Q.interval.1,P.interval.2.2⟩
  have eq : F (C.side (p,t)) = F (C.side (p,b')) := by
    rcases le_total t.val b with htb|hbt
    · exact hu p pu t b' ⟨ht.1,htb⟩ (last P).property
    exact hv p pv t b' ⟨hbt,ht.2⟩ ⟨le_rfl,Q.interval.2.1.le⟩
  have mem : C.side (p,b') ∈ level H.h b := (H.side p ph b').1
  have z := side (p,b') pw
  exact eq.trans ((mid mem).trans (Prod.ext
    (notMem_tsupport_iff_eventuallyEq.mp (fun e => z (.inl e))).eq_of_nhds
    (notMem_tsupport_iff_eventuallyEq.mp (fun e => z (.inr e))).eq_of_nhds))

open scoped ContDiff

namespace Clock
variable {x y z : ℝ}

theorem atCenter (F : Clock a c x y) : F.map x = y := by
  rw [F.shift.self_of_nhds]
  ring

theorem increasing (F : Clock a c x y) : StrictMono F.map :=
  strictMono_of_deriv_pos F.pos

def trans (F : Clock a c x y) (G : Clock a c y z) : Clock a c x z where
  map := G.map ∘ F.map
  smooth := G.smooth.comp F.smooth
  pos t := by
    rw [deriv_comp t (G.smooth.differentiable (by simp) _) (F.smooth.differentiable (by simp) _)]
    exact mul_pos (G.pos _) (F.pos _)
  fixed t ht := by
    filter_upwards [F.fixed t ht,G.fixed t ht] with s hs hs'
    rw [Function.comp_apply,hs]
    exact hs'
  shift := by
    have h : Tendsto F.map (𝓝 x) (𝓝 y) := by
      exact (congrArg (fun t => Tendsto F.map (𝓝 x) (𝓝 t)) F.atCenter).mp F.smooth.continuous.continuousAt
    filter_upwards [F.shift,h.eventually G.shift] with s hs hs'
    rw [Function.comp_apply,hs',hs]
    ring

theorem nearby (hx : x ∈ Ioo a c) :
    ∀ᶠ y in 𝓝 x, Nonempty (Clock a c x y) ∧ Nonempty (Clock a c y x) := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds hx)
  let B : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have sm : ContDiff ℝ ∞ B := B.contDiff
  obtain ⟨M,bnd⟩ := (sm.continuous_deriv (by simp)).bounded_above_of_compact_support
    B.hasCompactSupport.deriv
  have step (u v : ℝ) (hu : u ∈ Metric.ball x B.rIn) (small : |v-u| * M < 1) :
      Nonempty (Clock a c u v) := by
    refine ⟨⟨fun t => t + (v-u)*B t,contDiff_id.add (contDiff_const.mul sm),?_,?_,?_⟩⟩
    · intro t
      have h := (hasDerivAt_id' t).add
        (((sm.differentiable (by simp) t).hasDerivAt).const_mul (v-u))
      erw [h.deriv]
      have lt : |(v-u)*deriv B t| < 1 := by
        rw [abs_mul,← Real.norm_eq_abs (deriv B t)]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bnd t) (abs_nonneg _)) small
      linarith [(abs_lt.mp lt).1]
    · intro t ht
      have n : t ∉ tsupport B := by
        rw [B.tsupport_eq]
        exact fun e => ht (sub e)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp n] with s hs
      change B s = 0 at hs
      simp [hs]
    · filter_upwards [B.eventuallyEq_one_of_mem_ball hu] with s hs
      change B s = 1 at hs
      simp [hs]
  have small : ∀ᶠ y in 𝓝 x, |y-x| * M < 1 :=
    (isOpen_lt (show Continuous (fun y : ℝ => |y-x| * M) by fun_prop)
      continuous_const).mem_nhds (by simp)
  filter_upwards [small,Metric.ball_mem_nhds x B.rIn_pos] with y hy m
  exact ⟨step x y (Metric.mem_ball_self B.rIn_pos) hy,step y x m (by rwa [abs_sub_comm])⟩

theorem exists_clock (hx : x ∈ Ioo a c) (hy : y ∈ Ioo a c) :
    Nonempty (Clock a c x y) := by
  refine isPreconnected_Ioo.induction₂' (fun s t => Nonempty (Clock a c s t))
    (fun s hs => (nearby hs).filter_mono nhdsWithin_le_nhds) ?_ hx hy
  rintro _ _ _ _ _ _ ⟨F⟩ ⟨G⟩
  exact ⟨F.trans G⟩

end Clock

theorem admissible_of_cutoffs {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (h : ∀ x, f x ∈ Icc (0:ℝ) 1 ∧ g x ∈ Icc (0:ℝ) 1)
    (dis : Disjoint (tsupport f) (tsupport g)) (x : X) : Admissible (f x,g x) := by
  obtain ⟨⟨p,q⟩,⟨r,s⟩⟩ := h x
  refine ⟨p,r,show f x + g x ≤ 1 from ?_⟩
  by_cases e : f x = 0
  · simpa [e] using s
  have z : g x = 0 := by
    by_contra ne
    exact Set.disjoint_left.mp dis (subset_closure (show x ∈ Function.support f from e))
      (subset_closure (show x ∈ Function.support g from ne))
  simpa [z] using q

theorem propagate {X : Type*} {F : C.W.X → X} {A : X → Prop}
    (l : Along P F) (r : Along Q F) (mid : ∀ x ∈ level H.h b, A (F x))
    (p : ∀ z, A (F (P.inner z))) (q : ∀ z, A (F (Q.inner z))) :
    ∀ x ∈ slab H.h a c, A (F x) := by
  intro x hx
  rcases le_total (H.h x) b with lo|hi
  · have m : x ∈ slab H.h a b := ⟨hx.1,lo⟩
    rw [← P.cover] at m
    rcases m with ⟨z,rfl⟩|⟨⟨z,t⟩,rfl⟩
    · exact p z
    rw [l z t (last P)]
    exact mid _ (P.height (z,last P))
  have m : x ∈ slab H.h b c := ⟨hi,hx.2⟩
  rw [← Q.cover] at m
  rcases m with ⟨z,rfl⟩|⟨⟨z,t⟩,rfl⟩
  · exact q z
  let s : Icc b c := ⟨b,le_rfl,Q.interval.2.1.le⟩
  rw [r z t s]
  exact mid _ (Q.height (z,s))

namespace Clock
variable {x y z v : ℝ} (F : Clock a c x y) (G : Clock a c z v)

theorem smoothMix : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => F.mix G p.1 p.2) := by
  unfold mix
  have := F.smooth
  have := G.smooth
  fun_prop

theorem positive {w} (hw : Admissible w) (t : ℝ) : 0 < deriv (F.mix G w) t := by
  have h := (((hasDerivAt_id' t).const_mul (1-w.1-w.2)).add
    (((F.smooth.differentiable (by simp) t).hasDerivAt).const_mul w.1)).add
    (((G.smooth.differentiable (by simp) t).hasDerivAt).const_mul w.2)
  unfold mix
  erw [h.deriv]
  obtain ⟨hu,hv,hs⟩ := hw
  have h₁ := mul_nonneg hu (F.pos t).le
  have h₂ := mul_nonneg hv (G.pos t).le
  rcases hu.eq_or_lt with e|e
  · rcases hv.eq_or_lt with d|d
    · rw [← e,← d]; norm_num
    linarith [mul_pos d (G.pos t)]
  linarith [mul_pos e (F.pos t)]

theorem unchanged (t : ℝ) (ht : t ∉ Ioo a c) :
    ∀ᶠ s in 𝓝 t, ∀ w, F.mix G w s = s := by
  filter_upwards [F.fixed t ht,G.fixed t ht] with s h k w
  unfold mix
  rw [h,k,id_eq]
  ring

theorem inside {w} (hw : Admissible w) {s} (hs : s ∈ Ioo a c) :
    F.mix G w s ∈ Ioo a c := by
  have inc := strictMono_of_deriv_pos (F.positive G hw)
  exact ⟨((F.unchanged G a (by simp)).self_of_nhds w).symm.trans_lt (inc hs.1),
    (inc hs.2).trans_eq ((F.unchanged G c (by simp)).self_of_nhds w)⟩

end Clock

theorem heightContinuous (H : Height C) : Continuous H.h :=
  continuous_iff_continuousAt.mpr fun x => continuousAt_pi.mp (H.morse.1 x).1 0

open SmoothManifolds.ModelData in
theorem innerInterior (P : Piece H a b k q) {z : block k q P.size}
    (hf : f z.val ∈ Ioo (-1:ℝ) 1) (hr : r z.val < P.size) : range P.inner ∈ 𝓝 (P.inner z) := by
  let V := {p : Plane k q | f p ∈ Ioo (-1 : ℝ) 1 ∧ r p < P.size}
  have ov : IsOpen V := IsOpen.inter (isOpen_Ioo.preimage (show Continuous (@f k q) by
    unfold f; fun_prop)) (isOpen_lt (show Continuous (@r k q) by unfold r; fun_prop) continuous_const)
  have sub : V ⊆ block k q P.size := fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2.le⟩
  have mz : z.val ∈ V := ⟨hf,hr⟩
  let g : V → C.W.X := fun t => P.inner ⟨t.val,sub t.property⟩
  have cg : Continuous g := P.emb.continuous.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨l,_,hl⟩ := C.W.smooth.smoothStructure.property.1.1 (P.inner z)
  let U := Subtype.val '' (g ⁻¹' l.source)
  have ou : IsOpen U := ov.isOpenEmbedding_subtypeVal.isOpenMap _ (l.open_source.preimage cg)
  let i : U → V := fun t => ⟨t.val,t.property.choose.property |> fun h =>
    t.property.choose_spec.2 ▸ h⟩
  have hi (t : U) : g (i t) ∈ l.source := by
    have e : i t = t.property.choose := Subtype.ext t.property.choose_spec.2.symm
    rw [e]; exact t.property.choose_spec.1
  let j : U → Euclidean (d+1) := fun t => (l (g (i t))).val
  have cj : Continuous j := continuous_subtype_val.comp (l.continuousOn.comp_continuous
    (cg.comp (continuous_subtype_val.subtype_mk _)) hi)
  have inj : Function.Injective j := fun s t h =>
    Subtype.ext (congrArg (Subtype.val : block k q P.size → Plane k q) (P.emb.injective
      (l.injOn (hi s) (hi t) (Subtype.ext h))))
  let B : Euclidean (d+1) ≃L[ℝ] (ℝ × Euclidean d) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,Module.finrank_prod,add_comm])
  have op := Quadratic.openRange ou P.dim (B ∘ j) (B.continuous.comp cj) (B.injective.comp inj)
  rw [range_comp] at op
  have oj : IsOpen (range j) := B.toHomeomorph.isOpen_image.mp op
  have m : (l (P.inner z)).val ∈ range j := ⟨⟨z.val,⟨⟨z.val,mz⟩,hl,rfl⟩⟩,rfl⟩
  have cl := continuous_subtype_val.continuousAt.comp (l.continuousAt hl)
  filter_upwards [cl.eventually (oj.mem_nhds m),l.open_source.mem_nhds hl] with t ht ht'
  obtain ⟨s,hs⟩ := ht
  exact ⟨_,l.injOn (hi s) ht' (Subtype.ext hs)⟩

theorem innerNeighborhood (P : Piece H a b k q) {z : block k q P.size}
    (hz : z.val = 0) : range P.inner ∈ 𝓝 (P.inner z) :=
  innerInterior P (by simp [hz,f]) (by simp [hz,r,P.pos])

open JointTopology.Separation
open private indexTranslate translate from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSeparate

namespace Schedule
include apart in
theorem construct : ∃ S : Schedule P Q, Along P S.weight ∧ Along Q S.weight := by
  have ab := P.interval.2.1
  have bc := Q.interval.2.1
  obtain ⟨l⟩ := Clock.exists_clock (a := a) (c := c) (x := (a+b)/2)
    (y := (cut a b c+c)/2) (by constructor <;> linarith)
    (by unfold cut; constructor <;> linarith)
  obtain ⟨r⟩ := Clock.exists_clock (a := a) (c := c) (x := (b+c)/2)
    (y := (a+cut a b c)/2) (by constructor <;> linarith)
    (by unfold cut; constructor <;> linarith)
  obtain ⟨F,f,g,w,sf,sg,bd,dis,mid,fp,fq,pl,ql,lp,rq,side⟩ := labels apart
  refine ⟨⟨l,r,F,⟨f,g,sf,sg,mid,fp,fq⟩,?_,lp,rq,w,side⟩,pl,ql⟩
  refine propagate (A := Admissible) pl ql ?_ ?_ ?_
  · intro x hx
    rw [mid hx]
    exact admissible_of_cutoffs bd dis x
  · intro z
    rw [lp]
    norm_num [Admissible]
  intro z
  rw [rq]
  norm_num [Admissible]

variable (S : Schedule P Q)

theorem unchanged {x : C.W.X} (hx : H.h x ∉ Ioo a c) : S.read =ᶠ[𝓝 x] H.h := by
  filter_upwards [(heightContinuous H).continuousAt.eventually (S.later.unchanged S.earlier _ hx)]
    with y hy
  exact hy _

theorem inside {x : C.W.X} (hx : H.h x ∈ Ioo a c) : S.read x ∈ Ioo a c :=
  S.later.inside S.earlier (S.valid x (Ioo_subset_Icc_self hx)) hx

theorem outsideLevel (t : ℝ) (h : t ∉ Ioo a c) : level S.read t = level H.h t := by
  ext x
  change S.read x = t ↔ H.h x = t
  by_cases m : H.h x ∈ Ioo a c
  · exact iff_of_false (fun e => h (e ▸ S.inside m)) (fun e => h (e ▸ m))
  rw [(S.unchanged m).eq_of_nhds]

theorem bounds (x) : S.read x ∈ Icc (0:ℝ) 1 := by
  by_cases h : H.h x ∈ Ioo a c
  · exact Icc_subset_Icc P.interval.1 Q.interval.2.2 (Ioo_subset_Icc_self (S.inside h))
  rw [(S.unchanged h).eq_of_nhds]
  exact H.bounds x

theorem strip : ∃ r : Radius, ∀ p, p.1.2.val < r.val → S.read (C.side p) = p.2.val := by
  obtain ⟨w,h⟩ := S.side
  refine ⟨min w H.width,?_⟩
  rintro ⟨p,t⟩ hp
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show p.2.val < min w.val H.width.val from hp)
  have e := (H.side p h₂ t).1
  change S.read (C.side (p,t)) = t.val
  by_cases m : t.val ∈ Ioo a c
  · simp [read,Clock.mix,h p h₁ t (Ioo_subset_Icc_self m),e]
  exact ((S.unchanged (x := C.side (p,t)) (by rwa [e])).eq_of_nhds).trans e

theorem firstGerm {z : block k q P.size} (hz : z.val = 0) :
    ∀ᶠ x in 𝓝 (P.inner z), S.read x = H.h x + (c-b) := by
  have m : H.h (P.inner z) = (a+b)/2 := by rw [P.time,hz]; simp [f]; ring
  have e := S.later.shift
  rw [← congrArg nhds m] at e
  filter_upwards [innerNeighborhood P hz,(heightContinuous H).continuousAt.eventually e] with x hx he
  obtain ⟨p,rfl⟩ := hx
  simp only [read,Clock.mix,S.first,he,cut]
  ring

theorem secondGerm {z : block i j Q.size} (hz : z.val = 0) :
    ∀ᶠ x in 𝓝 (Q.inner z), S.read x = H.h x + (a-b) := by
  have m : H.h (Q.inner z) = (b+c)/2 := by rw [Q.time,hz]; simp [f]; ring
  have e := S.earlier.shift
  rw [← congrArg nhds m] at e
  filter_upwards [innerNeighborhood Q hz,(heightContinuous H).continuousAt.eventually e] with x hx he
  obtain ⟨p,rfl⟩ := hx
  simp only [read,Clock.mix,S.second,he,cut]
  ring

theorem centers :
    ∃ z w, z.val = 0 ∧ w.val = 0 ∧
      HasIndex C.W.smooth S.read (P.inner z) k ∧ HasIndex C.W.smooth S.read (Q.inner w) i ∧
      S.read (P.inner z) = (cut a b c+c)/2 ∧ S.read (Q.inner w) = (a+cut a b c)/2 := by
  obtain ⟨z,hz,iz,_⟩ := P.critical
  obtain ⟨w,hw,iw,_⟩ := Q.critical
  refine ⟨z,w,hz,hw,indexTranslate (S.firstGerm hz) iz,indexTranslate (S.secondGerm hw) iw,?_,?_⟩
  · rw [(S.firstGerm hz).self_of_nhds,P.time,hz]
    simp [f,cut]
    ring
  rw [(S.secondGerm hw).self_of_nhds,Q.time,hw]
  simp [f,cut]
  ring

end Schedule

open SmoothManifolds.ModelData
open JointTopology.TraceMorse.Shell

/-- Test a scalar function against a single plot. A one-sided derivative
suffices, so the test applies on closed faces and corners. -/
theorem curveRegular {T : Set ℝ} (γ : T → C.W.X) (t : T)
    (ht : UniqueDiffWithinAt ℝ T t.val)
    (plot : ∀ (s : Set (Euclidean 1)) (u : s → T) (x : s), u x = t →
      ambient Subtype.val s u x → charts C.W.smooth s (γ ∘ u) x)
    {h : C.W.X → ℝ} {φ : ℝ → ℝ} (eq : ∀ u, h (γ u) = φ u.val)
    {v : ℝ} (der : HasDerivAt φ v t.val) (ne : v ≠ 0) :
    ¬ IsCritical C.W.smooth h (γ t) := by
  rintro ⟨c,g,⟨ca,cs,U,ou,mu,dg,e⟩,zero⟩
  let L : ℝ → Euclidean 1 := fun r _ => r
  let s := {z : Euclidean 1 | z 0 ∈ T}
  let a : T → s := fun u => ⟨L u.val,u.property⟩
  have dl : DifferentiableAt ℝ L t.val := by unfold L; fun_prop
  have ca' : ContinuousAt a t := IsInducing.subtypeVal.continuousAt_iff.mpr
    (dl.continuousAt.comp continuousAt_subtype_val)
  let i : s → T := fun y => ⟨y.val 0,y.property⟩
  have p := plot s i (a t) rfl ⟨univ,isOpen_univ,mem_univ _,fun y => y 0,
      (contDiff_apply ℝ _ (0 : Fin 1)).contDiffOn,EventuallyEq.rfl⟩
  obtain ⟨V,o,m,G,dG,hG⟩ := p.2 c ca cs
  have et : (G ∘ L) t.val = (c (γ t)).val := hG.eq_of_nhds
  have d1 := (dg.contDiffAt (ou.mem_nhds mu)).differentiableAt (by simp)
  rw [← et] at d1 zero
  have d2 := ((dG.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)).comp t.val dl
  have D := d1.hasFDerivAt.comp_hasDerivAt t.val d2.hasDerivAt
  rw [zero,zero_apply] at D
  have agree : ∀ᶠ u in 𝓝 t, (g ∘ G ∘ L) u.val = φ u.val := by
    filter_upwards [ca'.eventually hG,ca'.eventually (p.1.eventually e)] with u hu hv
    exact (congrArg g hu).trans (hv.trans (eq u))
  have ae : (g ∘ G ∘ L) =ᶠ[𝓝[T] t.val] φ := by
    rw [← map_nhds_subtype_val t]
    exact agree
  exact ne (ht.eq_deriv _ der.hasDerivWithinAt
    (D.hasDerivWithinAt.congr_of_eventuallyEq ae.symm agree.self_of_nhds.symm))

theorem outerRegular (P : Piece H a b k q) (x : Base P) (t : Icc a b)
    {h : C.W.X → ℝ} {φ : ℝ → ℝ} (eq : ∀ s, h (P.outer (x,s)) = φ s.val)
    (sm : ContDiff ℝ ∞ φ) (pos : 0 < deriv φ t.val) :
    ¬ IsCritical C.W.smooth h (P.outer (x,t)) := by
  refine curveRegular (fun s => P.outer (x,s)) t
    (uniqueDiffOn_Icc P.interval.2.1 _ t.property) ?_ eq
    ((sm.differentiable (by simp) _).hasDerivAt) pos.ne'
  intro s u y _ hu
  apply (P.exterior.2 _ _ s (fun z => (x,u z)) y rfl).mp
  exact ⟨⟨continuousAt_const,fun c _ _ =>
    ⟨univ,isOpen_univ,mem_univ _,fun _ => (c x.val).val,contDiffOn_const,EventuallyEq.rfl⟩⟩,hu⟩

theorem accessible {z : Plane k q} (hz : z ≠ 0) : Can (r z) (f z) (f z) := by
  rcases lt_trichotomy (f z) 0 with h|h|h
  · exact .inr ⟨false,h,h⟩
  · left
    unfold f at h
    have ne : z.1 ≠ 0 := by
      intro e
      simp [e] at h
      exact hz (Prod.ext e h)
    have h₁ := pow_pos (norm_pos_iff.mpr ne) 2
    exact mul_pos h₁ (by linarith)
  exact .inr ⟨true,h,h⟩

theorem innerRegular (P : Piece H a b k q) (z : block k q P.size) (hz : z.val ≠ 0)
    {h : C.W.X → ℝ} {φ : ℝ → ℝ} (eq : ∀ w, h (P.inner w) = φ (H.h (P.inner w)))
    (sm : ContDiff ℝ ∞ φ) (pos : ∀ t, 0 < deriv φ t) :
    ¬ IsCritical C.W.smooth h (P.inner z) := by
  let V := (fun t : ℝ => (z.val,t)) ⁻¹' domain k q
  have ov : IsOpen V := domain_open.preimage (continuous_const.prodMk continuous_id)
  have m : f z.val ∈ V := accessible hz
  let T := Icc (-1:ℝ) 1 ∩ V
  let t : T := ⟨f z.val,z.property.1,m⟩
  let w : T → block k q P.size := fun s => ⟨shiftTo z.val s.val,by
    obtain ⟨e,d,_⟩ := shift_eq (z := z.val) (l := s.val) s.property.2
    exact ⟨e.symm ▸ s.property.1,d.trans_le z.property.2⟩⟩
  have ew : w t = z := Subtype.ext (shift_self (accessible hz))
  let τ := fun r : ℝ => a + (b-a)*((r+1)/2)
  have dt : HasDerivAt τ ((b-a)/2) t.val := by
    convert (((((hasDerivAt_id' t.val).add_const 1).div_const 2).const_mul
      (b-a)).const_add a) using 1
    ring
  have dφ := ((sm.differentiable (by simp) (τ t.val)).hasDerivAt).comp t.val dt
  rw [← ew]
  refine curveRegular (P.inner ∘ w) t
    ((uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1) _ z.property.1).inter (ov.mem_nhds m))
    ?_ (φ := φ ∘ τ) ?_ dφ (mul_pos (pos _) (half_pos (sub_pos.mpr P.interval.2.1))).ne'
  · intro s u x hx hu
    apply (P.smooth _ _ s (w ∘ u) x rfl).mp
    obtain ⟨U,o,mU,g,dg,eg⟩ := hu
    let ψ := fun y => (z.val,g y)
    have cp : ContDiffOn ℝ ∞ ψ U := contDiffOn_const.prodMk dg
    have hm : ψ x.val ∈ domain k q := by
      change (z.val,g x.val) ∈ _
      rw [show g x.val = (u x).val from eg.eq_of_nhds,hx]
      exact m
    refine ⟨U ∩ ψ ⁻¹' domain k q,cp.continuousOn.isOpen_inter_preimage o domain_open,
      ⟨mU,hm⟩,_,shift_smooth.comp (cp.mono inter_subset_left) (fun _ h => h.2),?_⟩
    filter_upwards [eg] with y hy
    exact congrArg (shiftTo z.val) hy
  · intro s
    change h (P.inner (w s)) = φ (τ s.val)
    rw [eq,P.time]
    have e : f (w s).val = s.val := (shift_eq (z := z.val) (l := s.val) s.property.2).1
    rw [e]

theorem regularOutsideCenter {w : C.W.X → ℝ × ℝ} {x y z v l m : ℝ}
    (F : Clock a c x y) (G : Clock a c z v) (B : Piece H l m k q)
    (along : Along B w) (val : ℝ × ℝ) (hv : Admissible val)
    (inner : ∀ p, w (B.inner p) = val) (valid : ∀ p ∈ slab H.h l m, Admissible (w p))
    {p} (hp : p ∈ slab H.h l m)
    (h : IsCritical C.W.smooth (fun t => F.mix G (w t) (H.h t)) p) :
    IsCritical C.W.smooth H.h p := by
  rw [← B.cover] at hp
  rcases hp with ⟨s,rfl⟩|⟨⟨u,t⟩,rfl⟩
  · by_cases hs : s.val = 0
    · obtain ⟨s',hs',⟨e,g,A,hg,_⟩,_⟩ := B.critical
      have : s = s' := Subtype.ext (hs.trans hs'.symm)
      subst s
      exact ⟨e,g,hg.1⟩
    exfalso
    refine innerRegular B s hs (φ := F.mix G val) ?_ ?_ (F.positive G hv) h
    · intro r
      rw [inner]
    exact (F.smoothMix G).comp (contDiff_const.prodMk contDiff_id)
  · exfalso
    have vu := valid (B.outer (u,t)) (by rw [← B.cover]; exact .inr (mem_range_self _))
    refine outerRegular B u t (φ := F.mix G (w (B.outer (u,t)))) ?_ ?_
      (F.positive G vu _) h
    · intro s
      rw [along u s t,B.height]
    exact (F.smoothMix G).comp (contDiff_const.prodMk contDiff_id)

namespace Schedule
variable (S : Schedule P Q)

theorem germ {x} (h : IsCritical C.W.smooth H.h x) :
    ∃ v : ℝ, ∀ᶠ t in 𝓝 x, S.read t = H.h t + v := by
  by_cases m : H.h x ∈ Ioo a c
  · rcases le_total (H.h x) b with l|l
    · obtain ⟨z,hz,_,e⟩ := P.critical
      rw [(e x ⟨m.1.le,l⟩).mp h]
      exact ⟨_,S.firstGerm hz⟩
    obtain ⟨z,hz,_,e⟩ := Q.critical
    rw [(e x ⟨l,m.2.le⟩).mp h]
    exact ⟨_,S.secondGerm hz⟩
  exact ⟨0,(S.unchanged m).mono fun _ h => h.trans (add_zero _).symm⟩

theorem critical (l : Along P S.weight) (r : Along Q S.weight) (x) :
    IsCritical C.W.smooth S.read x ↔ IsCritical C.W.smooth H.h x := by
  constructor
  · intro h
    by_cases m : H.h x ∈ Ioo a c
    · rcases le_total (H.h x) b with e|e
      · exact regularOutsideCenter S.later S.earlier P l (1,0) (by norm_num [Admissible])
          S.first (fun p hp => S.valid p ⟨hp.1,hp.2.trans Q.interval.2.1.le⟩) ⟨m.1.le,e⟩ h
      exact regularOutsideCenter S.later S.earlier Q r (0,1) (by norm_num [Admissible])
        S.second (fun p hp => S.valid p ⟨P.interval.2.1.le.trans hp.1,hp.2⟩) ⟨e,m.2.le⟩ h
    obtain ⟨e,g,hg⟩ := h
    exact ⟨_,_,(translate (H := H.h) (r := 0)
      ((S.unchanged m).symm.mono fun _ he => he.trans (add_zero _).symm) hg).1⟩
  · intro h
    obtain ⟨v,hv⟩ := S.germ h
    obtain ⟨e,g,hg⟩ := h
    exact ⟨_,_,(translate hv hg).1⟩

theorem nondegenerate (l : Along P S.weight) (r : Along Q S.weight) (x)
    (h : IsCritical C.W.smooth S.read x) :
    IsNondegenerateCritical C.W.smooth S.read x := by
  have old := (S.critical l r x).mp h
  obtain ⟨v,hv⟩ := S.germ old
  obtain ⟨e,g,A,⟨hg,hA⟩,ha⟩ := H.morse.2 x old
  obtain ⟨hg',he⟩ := translate hv hg
  exact ⟨_,_,A,⟨hg',hA.trans he.symm⟩,ha⟩

theorem distinct (l : Along P S.weight) (r : Along Q S.weight) :
    InjOn S.read {x | IsCritical C.W.smooth S.read x} := by
  intro x hx y hy eq
  have cx := (S.critical l r x).mp hx
  have cy := (S.critical l r y).mp hy
  by_cases m : H.h x ∈ Ioo a c
  · have n : H.h y ∈ Ioo a c := by
      by_contra h
      exact h (show H.h y ∈ Ioo a c by rw [← (S.unchanged h).eq_of_nhds,← eq]; exact S.inside m)
    obtain ⟨z,hz,_,ez⟩ := P.critical
    obtain ⟨w,hw,_,ew⟩ := Q.critical
    have pair (p) (hp : H.h p ∈ Ioo a c) (cp : IsCritical C.W.smooth H.h p) :
        p = P.inner z ∨ p = Q.inner w :=
      (le_total (H.h p) b).imp (fun e => (ez p ⟨hp.1.le,e⟩).mp cp)
        (fun e => (ew p ⟨e,hp.2.le⟩).mp cp)
    have ne : S.read (P.inner z) ≠ S.read (Q.inner w) := by
      rw [(S.firstGerm hz).self_of_nhds,(S.secondGerm hw).self_of_nhds,P.time,Q.time,hz,hw]
      simp [f]
      linarith [P.interval.2.1,Q.interval.2.1]
    rcases pair x m cx with e|e <;> rcases pair y n cy with d|d <;> subst x y
    · rfl
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    · rfl
  have n : H.h y ∉ Ioo a c := by
    intro hy'
    exact m (show H.h x ∈ Ioo a c by rw [← (S.unchanged m).eq_of_nhds,eq]; exact S.inside hy')
  exact H.distinct cx cy ((S.unchanged m).eq_of_nhds.symm.trans
    (eq.trans (S.unchanged n).eq_of_nhds))

end Schedule

/-- To keep an adjacent run, one needs the original levels, including
their full preimages, and the scalar germs there. No agreement of the
chosen product flows is required for this step. -/
def Preserved (H K : Height C) (a b : ℝ) :=
  ∀ t ∈ Icc a b, level K.h t = level H.h t ∧ ∀ x ∈ level H.h t, K.h =ᶠ[𝓝 x] H.h

namespace Preserved
variable {K : Height C}

theorem restrict {l m} (h : Preserved H K a b) (hl : a ≤ l) (hm : m ≤ b) :
    Preserved H K l m := fun _ e => h _ (Icc_subset_Icc hl hm e)

theorem slabs (h : Preserved H K a b) : slab K.h a b = slab H.h a b := by
  ext x
  change K.h x ∈ Icc a b ↔ H.h x ∈ Icc a b
  constructor
  · intro e
    have he : x ∈ level H.h (K.h x) := by rw [← (h _ e).1]; rfl
    rwa [show H.h x = K.h x from he]
  intro e
  rwa [((h _ e).2 x rfl).eq_of_nhds]

theorem copyPiece (h : Preserved H K a b) (B : Piece H a b k q) :
    ∃ D : Piece K a b k q, D.foot = B.foot ∧ D.free = B.free ∧ D.graph = B.graph := by
  have low := (h a ⟨le_rfl,B.interval.2.1.le⟩).1
  have high := (h b (last B).property).1
  have germ (x) (e : x ∈ slab H.h a b) : K.h =ᶠ[𝓝 x] H.h := (h _ e).2 x rfl
  have inner (z) := germ _ (innerSlab B (mem_range_self z))
  let e := (Homeomorph.setCongr (congrArg
    (fun U => U \ B.foot '' {p | ‖p.2.val‖ < 1}) low)).prodCongr (Homeomorph.refl (Icc a b))
  have crit : ∃ z, z.val = 0 ∧ HasIndex C.W.smooth K.h (B.inner z) k ∧
      ∀ x ∈ slab K.h a b, IsCritical C.W.smooth K.h x ↔ x = B.inner z := by
    obtain ⟨z,hz,iz,hc⟩ := B.critical
    rw [h.slabs]
    refine ⟨z,hz,indexTranslate (r := 0) ((inner z).mono fun _ he =>
      he.trans (add_zero _).symm) iz,?_⟩
    intro x hx
    rw [← hc x hx]
    constructor
    · rintro ⟨u,g,hg⟩
      exact ⟨_,_,(translate (H := H.h) (r := 0)
        ((germ x hx).symm.mono fun _ he => he.trans (add_zero _).symm) hg).1⟩
    rintro ⟨u,g,hg⟩
    exact ⟨_,_,(translate (H := K.h) (r := 0)
      ((germ x hx).mono fun _ he => he.trans (add_zero _).symm) hg).1⟩
  let D : Piece K a b k q := {
    dim := B.dim
    interval := B.interval
    size := B.size
    pos := B.pos
    inner := B.inner
    emb := B.emb
    smooth := B.smooth
    time := fun z => (inner z).eq_of_nhds.trans (B.time z)
    foot := B.foot
    free := B.free
    low := B.low
    high := B.high
    left := ⟨B.left.1,low.symm ▸ B.left.2.1,B.left.2.2⟩
    right := ⟨B.right.1,high.symm ▸ B.right.2.1,B.right.2.2⟩
    critical := crit
    outer := B.outer ∘ e
    exterior := ⟨B.exterior.1.comp e.isEmbedding,fun z n s g x hx =>
      B.exterior.2 _ n s (e ∘ g) x (congrArg e hx)⟩
    start := fun p => B.start (e p)
    height := fun p => (germ _ (by rw [← B.cover]; exact .inr (mem_range_self (e p)))).eq_of_nhds.trans
      (B.height (e p))
    cover := by rw [e.surjective.range_comp,h.slabs,B.cover]
    meet := fun z p => B.meet z (e p)
    fixed := by
      obtain ⟨r,hr⟩ := B.fixed
      refine ⟨r,fun u hu t ht => ?_⟩
      obtain ⟨m,p,hp,hs⟩ := hr u hu t ht
      exact ⟨m,e.symm p,by simpa using hp,hs⟩ }
  refine ⟨D,rfl,rfl,?_⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨l,r,p,hx,ht,hy⟩
    exact ⟨l,r,e p,hx,ht,hy⟩
  rintro ⟨l,r,p,hx,ht,hy⟩
  refine ⟨l,r,e.symm p,hx,ht,?_⟩
  change B.outer (e (e.symm p)) = y
  rw [e.apply_symm_apply,hy]

theorem batches {n g} (h : Preserved H K a b) (L : Batch H k a b n g) :
    a < b ∧ Batch K k a b n g := by
  have inc {a b n g} (M : Batch H k a b n g) : a < b := by
    induction M with
    | single B => exact B.interval.2.1
    | join _ _ _ hl hr => exact hl.trans hr
  refine ⟨inc L,?_⟩
  induction L with
  | single B =>
    obtain ⟨D,_,_,e⟩ := h.copyPiece B
    rw [← e]
    exact .single D
  | join l r d il ir =>
    refine .join (il (h.restrict le_rfl (inc r).le)) (ir (h.restrict (inc l).le le_rfl)) ?_
    rw [(h _ ⟨(inc l).le,(inc r).le⟩).1]
    exact d

theorem runs {xs} (h : Preserved H K a b) (L : Runs H a b xs) : Runs K a b xs := by
  have inc {a b xs} (M : Runs H a b xs) : a ≤ b := by
    induction M with
    | nil => exact le_rfl
    | cons l _ ih =>
      have same {s t} : Preserved H H s t := fun _ _ => ⟨rfl,fun _ _ => .rfl⟩
      exact (same.batches l).1.le.trans ih
  induction L with
  | nil => exact .nil _
  | cons l r ih =>
    obtain ⟨lt,L⟩ := (h.restrict le_rfl (inc r)).batches l
    exact .cons L (ih (h.restrict lt.le le_rfl))

end Preserved

theorem Schedule.retain (S : Schedule P Q) {K : Height C} (e : K.h = S.read) :
    (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧ (∀ ys, Runs H c 1 ys → Runs K c 1 ys) := by
  have keep {l m} (sep : m ≤ a ∨ c ≤ l) : Preserved H K l m := by
    intro t ht
    have out : t ∉ Ioo a c := fun h => sep.elim
      (fun le => h.1.not_ge (ht.2.trans le)) (fun le => h.2.not_ge (le.trans ht.1))
    rw [e]
    exact ⟨S.outsideLevel t out,fun x hx => S.unchanged
      (by rw [show H.h x = t from hx]; exact out)⟩
  exact ⟨fun _ => (keep (.inl le_rfl)).runs,fun _ => (keep (.inr le_rfl)).runs⟩

/-- Smooth transport on a noncritical half of the model block, with
the original wall parameters retained even at its closed rim. -/
theorem movePlot {n : ℕ} {s : Set (Euclidean n)} {β : ℝ}
    {g : s → block k q β} (x : s) {up : Bool} {t : ℝ}
    (h : Quadratic.regular up (f (g x).val)) (ht : Quadratic.regular up t)
    (hg : ambient Subtype.val s g x) :
    ambient id s (fun y => Quadratic.move up (g y).val t) x := by
  obtain ⟨U,o,m,G,dG,e⟩ := hg
  let ψ := fun y => (G y,t)
  have dψ : ContDiffOn ℝ ∞ ψ U := dG.prodMk contDiffOn_const
  have hm : ψ x.val ∈ Quadratic.moveDomain up k q := by
    change (G x.val,t) ∈ _
    rw [show G x.val = (g x).val from e.eq_of_nhds]
    exact ⟨h,ht⟩
  refine ⟨U ∩ ψ ⁻¹' Quadratic.moveDomain up k q,
    dψ.continuousOn.isOpen_inter_preimage o Quadratic.move_open,⟨m,hm⟩,_,
    Quadratic.move_smooth.comp (dψ.mono inter_subset_left) (fun _ h => h.2),?_⟩
  filter_upwards [e] with y hy
  exact congrArg (fun z => Quadratic.move up z t) hy

theorem moveWall (P : Piece H a b k q) (w : Wall i j → C.W.X)
    (emb : IsEmbedding w) (sm : ∀ z, matchesAt (wallPlots i j) (charts C.W.smooth) w z)
    {u : ℝ} (start : ∀ p, ∃ z, f z.val = u ∧ P.inner z = w p)
    {up : Bool} (hu : Quadratic.regular up u) (t : Time) (ht : Quadratic.regular up t.val) :
    ∃ v : Wall i j → block k q P.size,
      IsEmbedding (P.inner ∘ v) ∧
      (∀ z, matchesAt (wallPlots i j) (charts C.W.smooth) (P.inner ∘ v) z) ∧
      (∀ p, f (v p).val = t.val) ∧
      ∀ p, ∃ z, z.val = Quadratic.move up (v p).val u ∧ P.inner z = w p := by
  choose g fg eg using start
  have reg (p) : Quadratic.regular up (f (g p).val) := by rwa [fg]
  let v := fun p => Quadratic.translateBlock (g p) t (reg p) ht
  have fv (p) : f (v p).val = t.val := (Quadratic.move_eq (reg p) ht).1
  have inv (p) : Quadratic.move up (v p).val u = (g p).val := by
    change Quadratic.move up (Quadratic.move up (g p).val t.val) u = _
    rw [Quadratic.move_move (reg p) ht,← fg p,Quadratic.move_self (reg p)]
  have eq : P.inner ∘ g = w := funext eg
  have cg := P.emb.isInducing.continuous_iff.mpr
    (show Continuous (P.inner ∘ g) by rw [eq]; exact emb.continuous)
  have cv : Continuous v := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have ct : Continuous (fun p => ((g p).val,t.val)) :=
      (continuous_subtype_val.comp cg).prodMk continuous_const
    have out := (Quadratic.move_smooth (k := k) (q := q) (up := up)).continuousOn.comp_continuous
      ct (fun p => ⟨reg p,ht⟩)
    exact out
  have iv : Function.Injective v := by
    intro p q he
    have e : g p = g q := by
      apply Subtype.ext
      rw [← inv p,← inv q,he]
    exact emb.injective ((eg p).symm.trans ((congrArg P.inner e).trans (eg q)))
  let : CompactSpace (HandleData.Sphere i) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V i) 1
  let : CompactSpace (HandleData.Disk j) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V j) 1
  refine ⟨v,P.emb.comp (cv.isClosedEmbedding iv).toIsEmbedding,?_,fv,fun p =>
    ⟨g p,(inv p).symm,eg p⟩⟩
  intro p n s l x hx
  refine (sm _ n s l x hx).trans ?_
  rw [← eq]
  refine (P.smooth _ n s (g ∘ l) x rfl).symm.trans
    (Iff.trans ?_ (P.smooth _ n s (v ∘ l) x rfl))
  constructor
  · exact movePlot (g := g ∘ l) x (reg _) ht
  · intro hl
    have m : Quadratic.regular up (f (v (l x)).val) := by rwa [fv]
    have h := movePlot (g := v ∘ l) x m hu hl
    have e : (fun y => Quadratic.move up ((v ∘ l) y).val u) = Subtype.val ∘ (g ∘ l) :=
      funext fun y => inv (l y)
    rw [e] at h
    exact h

namespace Schedule
variable (S : Schedule P Q)

theorem lowerTime :
    ∃ t : Time, t.val ∈ Ioo (-1:ℝ) 0 ∧
      S.later.map (a + (b-a)*((t.val+1)/2)) = cut a b c := by
  let ψ := fun s : ℝ => S.later.map (a + (b-a)*((s+1)/2))
  have cp : Continuous ψ := S.later.smooth.continuous.comp (by fun_prop)
  have left : ψ (-1) = a := by
    simp [ψ,(S.later.fixed a (by simp)).eq_of_nhds]
  have right : ψ 0 = (cut a b c+c)/2 := by
    unfold ψ
    rw [show a + (b-a)*((0+1)/2) = (a+b)/2 by ring,S.later.atCenter]
  have m : cut a b c ∈ Ioo (ψ (-1)) (ψ 0) := by
    rw [left,right]
    unfold cut
    constructor <;> linarith [P.interval.2.1,Q.interval.2.1]
  obtain ⟨t,ht,e⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 0) cp.continuousOn m
  exact ⟨⟨t,ht.1.le,ht.2.le.trans zero_le_one⟩,ht,e⟩

theorem upperTime :
    ∃ t : Time, t.val ∈ Ioo (0:ℝ) 1 ∧
      S.earlier.map (b + (c-b)*((t.val+1)/2)) = cut a b c := by
  let ψ := fun s : ℝ => S.earlier.map (b + (c-b)*((s+1)/2))
  have cp : Continuous ψ := S.earlier.smooth.continuous.comp (by fun_prop)
  have left : ψ 0 = (a+cut a b c)/2 := by
    unfold ψ
    rw [show b + (c-b)*((0+1)/2) = (b+c)/2 by ring,S.earlier.atCenter]
  have right : ψ 1 = c := by
    unfold ψ
    rw [show b + (c-b)*((1+1)/2) = c by ring]
    exact (S.earlier.fixed c (by simp)).eq_of_nhds
  have m : cut a b c ∈ Ioo (ψ 0) (ψ 1) := by
    rw [left,right]
    unfold cut
    constructor <;> linarith [P.interval.2.1,Q.interval.2.1]
  obtain ⟨t,ht,e⟩ := intermediate_value_Ioo zero_le_one cp.continuousOn m
  exact ⟨⟨t,(by norm_num : (-1:ℝ) ≤ 0).trans ht.1.le,ht.2.le⟩,ht,e⟩

/-- The foot of the postponed handle on the new cut. Its backward transport
to the old incoming level is exactly the original foot. -/
theorem postponed :
    ∃ t : Time, t.val ∈ Ioo (-1:ℝ) 0 ∧
    ∃ v : Wall k q → block k q P.size,
      IsEmbedding (P.inner ∘ v) ∧
      (∀ z, matchesAt (wallPlots k q) (charts C.W.smooth) (P.inner ∘ v) z) ∧
      range (P.inner ∘ v) ⊆ level S.read (cut a b c) ∧
      (∀ p, f (v p).val = t.val) ∧
      ∀ p, ∃ z, z.val = Quadratic.move false (v p).val (-1) ∧ P.inner z = P.foot p := by
  obtain ⟨t,ht,e⟩ := S.lowerTime
  have start (p) : ∃ z, f z.val = -1 ∧ P.inner z = P.foot p := by
    obtain ⟨z,hz,ez⟩ := P.low p
    have m : z.val ∈ range (@bottom k q P.size) := ⟨p,hz.symm⟩
    rw [Quadratic.bottom_range P.pos] at m
    exact ⟨z,m.2,ez⟩
  obtain ⟨v,emb,sm,fv,inv⟩ := moveWall P P.foot P.left.1 P.left.2.2 start
    (up := false) (by norm_num [Quadratic.regular]) t ht.2
  refine ⟨t,ht,v,emb,sm,?_,fv,inv⟩
  rintro _ ⟨p,rfl⟩
  change S.read (P.inner (v p)) = _
  simp [read,Clock.mix,S.first,P.time,fv,e]

/-- The free wall of the advanced handle. Sending it to the original top
preserves the entire parametrization. -/
theorem advanced :
    ∃ t : Time, t.val ∈ Ioo (0:ℝ) 1 ∧
    ∃ v : Wall j i → block i j Q.size,
      IsEmbedding (Q.inner ∘ v) ∧
      (∀ z, matchesAt (wallPlots j i) (charts C.W.smooth) (Q.inner ∘ v) z) ∧
      range (Q.inner ∘ v) ⊆ level S.read (cut a b c) ∧
      (∀ p, f (v p).val = t.val) ∧
      ∀ p, ∃ z, z.val = Quadratic.move true (v p).val 1 ∧ Q.inner z = Q.free p := by
  obtain ⟨t,ht,e⟩ := S.upperTime
  have start (p) : ∃ z, f z.val = 1 ∧ Q.inner z = Q.free p := by
    obtain ⟨z,hz,ez⟩ := Q.high p
    have m : z.val ∈ range (fun w : Wall j i => (bottom Q.size w).swap) := ⟨p,hz.symm⟩
    rw [Quadratic.top_range Q.pos] at m
    exact ⟨z,m.2,ez⟩
  obtain ⟨v,emb,sm,fv,inv⟩ := moveWall Q Q.free Q.right.1 Q.right.2.2 start
    (up := true) (by norm_num [Quadratic.regular]) t ht.1
  refine ⟨t,ht,v,emb,sm,?_,fv,inv⟩
  rintro _ ⟨p,rfl⟩
  change S.read (Q.inner (v p)) = _
  simp [read,Clock.mix,S.second,Q.time,fv,e]

include S in
theorem apartBlocks : Disjoint (range P.inner) (range Q.inner) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨w,e⟩
  have h := (S.second w).symm.trans ((congrArg S.weight e).trans (S.first z))
  simpa using congrArg Prod.fst h

end Schedule

namespace Schedule
variable (S : Schedule P Q)

theorem cutBounds (P : Piece H a b k q) (Q : Piece H b c i j) :
    cut a b c ∈ Ioo a c := by
  unfold cut
  constructor <;> linarith [P.interval.2.1,Q.interval.2.1]

theorem wholeSlab : slab S.read a c = slab H.h a c := by
  ext x
  change S.read x ∈ Icc a c ↔ H.h x ∈ Icc a c
  by_cases h : H.h x ∈ Ioo a c
  · exact iff_of_true (Ioo_subset_Icc_self (S.inside h)) (Ioo_subset_Icc_self h)
  rw [(S.unchanged h).eq_of_nhds]

/-- Each half of the new slab has just its designated center. -/
theorem splitCritical (l : Along P S.weight) (r : Along Q S.weight) :
    ∃ z w, z.val = 0 ∧ w.val = 0 ∧
      HasIndex C.W.smooth S.read (P.inner z) k ∧ HasIndex C.W.smooth S.read (Q.inner w) i ∧
      (∀ x ∈ slab S.read a (cut a b c), IsCritical C.W.smooth S.read x ↔ x = Q.inner w) ∧
      ∀ x ∈ slab S.read (cut a b c) c, IsCritical C.W.smooth S.read x ↔ x = P.inner z := by
  obtain ⟨z,w,hz,hw,iz,iw,ez,ew⟩ := S.centers
  obtain ⟨z',hz',_,cp⟩ := P.critical
  obtain ⟨w',hw',_,cq⟩ := Q.critical
  have ze : z' = z := Subtype.ext (hz'.trans hz.symm)
  have we : w' = w := Subtype.ext (hw'.trans hw.symm)
  subst z' w'
  have pair (x) (m : S.read x ∈ Icc a c) (hx : IsCritical C.W.smooth S.read x) :
      x = P.inner z ∨ x = Q.inner w := by
    have old : x ∈ slab H.h a c := by rw [← S.wholeSlab]; exact m
    exact (le_total (H.h x) b).imp
      (fun h => (cp x ⟨old.1,h⟩).mp ((S.critical l r _).mp hx))
      (fun h => (cq x ⟨h,old.2⟩).mp ((S.critical l r _).mp hx))
  obtain ⟨lo,hi⟩ := cutBounds P Q
  refine ⟨z,w,hz,hw,iz,iw,?_,?_⟩
  · intro x hx
    constructor
    · intro h
      refine (pair x ⟨hx.1,hx.2.trans hi.le⟩ h).resolve_left ?_
      rintro rfl
      have m : S.read (P.inner z) ≤ cut a b c := hx.2
      linarith
    rintro rfl
    exact (S.critical l r _).mpr ((cq _ (innerSlab Q (mem_range_self w))).mpr rfl)
  intro x hx
  constructor
  · intro h
    refine (pair x ⟨lo.le.trans hx.1,hx.2⟩ h).resolve_right ?_
    rintro rfl
    have m : cut a b c ≤ S.read (Q.inner w) := hx.1
    linarith
  rintro rfl
  exact (S.critical l r _).mpr ((cp _ (innerSlab P (mem_range_self z))).mpr rfl)

theorem inactiveOutside (t : ℝ) (ht : t ∉ Ioo a c) : t ∈ S.inactive :=
  mem_interior_iff_mem_nhds.mpr (S.later.unchanged S.earlier t ht)

theorem inactiveRead {x : C.W.X} (h : H.h x ∈ S.inactive) : S.read x = H.h x :=
  (show ∀ w, S.later.mix S.earlier w (H.h x) = H.h x from interior_subset h) _

/-- It suffices for a new transport to match the old one on a neighborhood
of the diagonal at unchanged times and on a product side strip. -/
structure Agreement (J : Flow C S.read) where
  times : Set (ℝ × ℝ)
  openTimes : IsOpen times
  diag : ∀ t ∉ Ioo a c, (t,t) ∈ times
  eq : ∀ x t, (H.h x,t) ∈ times → J.move x t = H.flow.move x t
  side : ∃ w : Radius, ∀ p, p.1.2.val < w.val → ∀ t, J.move (C.side p) t = H.flow.move (C.side p) t

variable {J : Flow C S.read}

theorem relative (l : Along P S.weight) (r : Along Q S.weight)
    (sm : IsSmoothReal C.W.smooth S.read) (A : S.Agreement J) :
    ∃ K : Height C, K.h = S.read ∧ K.flow.move = J.move ∧ Fixed H K a c := by
  have zero : (0:ℝ) ∉ Ioo a c := fun h => h.1.not_ge P.interval.1
  have one : (1:ℝ) ∉ Ioo a c := fun h => h.2.not_ge Q.interval.2.2
  have endGerm : ∀ᶠ s : ℝ in 𝓝 0, s ∈ S.inactive ∧ 1-s ∈ S.inactive ∧
      (0,s) ∈ A.times ∧ (1,1-s) ∈ A.times := by
    have cs : Tendsto (fun s : ℝ => 1-s) (𝓝 0) (𝓝 1) := by
      simpa using (show Continuous (fun s : ℝ => 1-s) by fun_prop).continuousAt (x := 0)
        |>.tendsto
    exact (isOpen_interior.eventually_mem (S.inactiveOutside 0 zero)).and
      ((cs.eventually (isOpen_interior.eventually_mem (S.inactiveOutside 1 one))).and
        (((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
          (A.openTimes.eventually_mem (A.diag 0 zero))).and
          ((tendsto_const_nhds.prodMk_nhds cs).eventually
            (A.openTimes.eventually_mem (A.diag 1 one)))))
  obtain ⟨δ,hδ,dδ⟩ := Metric.eventually_nhds_iff.mp endGerm
  obtain ⟨w,sw⟩ := S.strip
  obtain ⟨u,su⟩ := A.side
  let R := min (min w u) H.width
  obtain ⟨ε,hε,bε⟩ := exists_between (lt_min hδ R.property.1)
  obtain ⟨δε,rε⟩ := lt_min_iff.mp bε
  let ρ : Radius := ⟨ε,hε,rε.trans R.property.2⟩
  have sub (s : ℝ) (h : s < ρ.val) :
      s < w.val ∧ s < u.val ∧ s < H.width.val := by
    have h' : s < min (min w.val u.val) H.width.val := h.trans rε
    simpa only [lt_min_iff,and_assoc] using h'
  let K : Height C := {
    h := S.read
    morse := ⟨sm,S.nondegenerate l r⟩
    bounds := S.bounds
    bottom := (S.outsideLevel _ zero).trans H.bottom
    top := (S.outsideLevel _ one).trans H.top
    finite := H.finite.subset (fun x h => (S.critical l r x).mp h)
    distinct := S.distinct l r
    interior := fun x hx => H.interior x ((S.critical l r x).mp hx)
    flow := J
    width := ρ
    ends := by
      intro t ht
      obtain ⟨h₁,h₂,h₃,h₄⟩ := dδ (y := t.val)
        (by rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]; exact ht.trans δε)
      obtain ⟨b₁,b₂⟩ := H.ends t (sub _ ht).2.2
      constructor
      · intro x s e
        obtain ⟨v,m⟩ := b₁ x s e
        have m₀ : H.h (C.lo x) = 0 := by
          change C.lo x ∈ level H.h 0
          rw [H.bottom]; exact mem_range_self _
        exact ⟨(S.inactiveRead (by rw [v,e]; exact h₁)).trans v,
          (A.eq _ _ (by rw [m₀,e]; exact h₃)).trans m⟩
      intro x s e
      obtain ⟨v,m⟩ := b₂ x s e
      have m₁ : H.h (C.hi x) = 1 := by
        change C.hi x ∈ level H.h 1
        rw [H.top]; exact mem_range_self _
      exact ⟨(S.inactiveRead (by rw [v,e]; exact h₂)).trans v,
        (A.eq _ _ (by rw [m₁,e]; exact h₄)).trans m⟩
    side := by
      intro p hp t
      obtain ⟨a₁,a₂,a₃⟩ := sub _ hp
      have h := H.side p a₃ t
      exact ⟨sw (p,t) a₁,fun m => h.2.1 ((S.critical l r _).mp m),
        fun s => (su (p,t) a₂ _).trans (h.2.2 s)⟩ }
  let U := {x | H.h x ∈ S.inactive ∧ (H.h x,H.h x) ∈ A.times}
  let V := C.side '' {p | p.1.2.val < ρ.val}
  have ou : IsOpen U := (isOpen_interior.preimage (heightContinuous H)).inter
    (A.openTimes.preimage ((heightContinuous H).prodMk (heightContinuous H)))
  have ov : IsOpen V := C.chart.1.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const)
  refine ⟨K,rfl,rfl,U ∪ V,ou.union ov,fun x h => .inl ⟨S.inactiveOutside _ h,A.diag _ h⟩,
    ⟨ρ,fun p hp => .inr ⟨p,hp,rfl⟩⟩,?_,?_⟩
  · rintro x (hx|⟨p,hp,rfl⟩)
    · exact S.inactiveRead hx.1
    exact (sw p (sub _ hp).1).trans (H.side p.1 (sub _ hp).2.2 p.2).1.symm
  rintro x (hx|⟨p,hp,rfl⟩)
  · have ev := (A.openTimes.preimage (continuous_const.prodMk continuous_id)).eventually_mem
      (show H.h x ∈ (fun t => (H.h x,t)) ⁻¹' A.times from hx.2)
    exact ev.mono fun t ht => A.eq _ t ht
  exact Eventually.of_forall (su p (sub _ hp).2.1)

end Schedule

open private JointTopology.TraceMorse.descend from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceJoin
open Quadratic (Germ)

theorem scalarPlot {n} {s : Set (Euclidean n)} {g : s → C.W.X} {x : s}
    {φ : C.W.X → ℝ} (sm : IsSmoothReal C.W.smooth φ) (hg : charts C.W.smooth s g x) :
    Germ (φ ∘ g) x := by
  obtain ⟨u,hu,hx⟩ := C.W.smooth.smoothStructure.property.1.1 (g x)
  obtain ⟨U,o,m,F,hF,e⟩ := (sm _).2 u hu hx
  have h : Germ (fun t => (u (g t)).val) x := hg.2 u hu hx
  apply (h.comp o m (contDiffOn_pi.mp hF 0)).congr
  exact (hg.1.eventually e).mono fun _ h => congrFun h 0

/-- All levels strictly between the two old centers are regular. -/
theorem regularGap (P : Piece H a b k q) (Q : Piece H b c i j)
    {l m : ℝ} (hl : (a+b)/2 < l) (hm : m < (b+c)/2) : regular C H.h l m := by
  intro x hx hc
  have h₁ := hl.trans_le hx.1
  have h₂ := hx.2.trans_lt hm
  rcases le_total (H.h x) b with e|e
  · obtain ⟨z,hz,_,crit⟩ := P.critical
    rw [(crit x ⟨by linarith [P.interval.2.1],e⟩).mp hc,P.time,hz] at h₁
    simp [f] at h₁
    linarith
  obtain ⟨z,hz,_,crit⟩ := Q.critical
  rw [(crit x ⟨e,by linarith [Q.interval.2.1]⟩).mp hc,Q.time,hz] at h₂
  simp [f] at h₂
  linarith

namespace Schedule

variable (S : Schedule P Q)

/-- Near the cut use the reference flow on both sides to evaluate the
weights. This formula need only be used in the regular band. -/
def middleRead (x : C.W.X) :=
  S.later.mix S.earlier (S.weight (H.flow.move x b)) (H.h x)

theorem middleSmooth {l m : ℝ} (hl : (a+b)/2 < l) (hm : m < (b+c)/2)
    (hb : b ∈ Icc l m) (x : C.W.X) (hx : H.h x ∈ Ioo l m) :
    SmoothManifolds.PartitionData.ScalarContDiffAt ⊤ C.W.smooth.smoothStructure.val
      S.middleRead x := by
  obtain ⟨f,g,sf,sg,eq,_⟩ := S.middle
  have travel := H.flow.travel l m (by linarith [P.interval.1,P.interval.2.1])
    (by linarith [Q.interval.2.1,Q.interval.2.2]) (regularGap P Q hl hm)
  obtain ⟨_,_,matchJ⟩ := travel.2 b hb
  let j := fun p : level H.h b × Icc l m => H.flow.move p.1.val p.2.val
  have e : openProduct (charts C.W.smooth) (charts C.W.smooth) id :=
    ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
  apply JointTopology.TraceMorse.descend e (x := x)
  intro n s v y hy hv
  change Germ (S.middleRead ∘ v) y
  have h : H.h (v y) ∈ Ioo l m := hy.symm ▸ hx
  let u : s → level H.h b × Icc l m := fun t : s => if ht : H.h (v t) ∈ Icc l m then
      (⟨H.flow.move (v t) b,(travel.1 _ ht _ hb).1⟩,⟨H.h (v t),ht⟩)
    else (⟨H.flow.move x b,(travel.1 _ (Ioo_subset_Icc_self hx) _ hb).1⟩,
      ⟨H.h x,Ioo_subset_Icc_self hx⟩)
  have ev : ∀ᶠ t in 𝓝 y, H.h (v t) ∈ Ioo l m := ((heightContinuous H).continuousAt.comp hv.1).eventually
    (isOpen_Ioo.eventually_mem h)
  have rep : j ∘ u =ᶠ[𝓝 y] v := by
    filter_upwards [ev] with t ht
    have m' : H.h (v t) ∈ Icc l m := Ioo_subset_Icc_self ht
    simp only [Function.comp_apply,u,dite_eq_left m',j]
    exact ((travel.1 _ m' _ hb).2 _ m').trans (H.flow.stay _)
  have plot := (matchJ _ n s u y rfl).mpr ((DGlue.chartsCongr _ rep).mpr hv)
  have base : charts C.W.smooth s (fun t => (u t).1.val) y := plot.1
  have φ := ((scalarPlot (C := C) sf base).pair (scalarPlot (C := C) sg base)).pair
    (scalarPlot (C := C) H.morse.1 hv)
  apply (φ.map (S.later.smoothMix S.earlier)).congr
  filter_upwards [ev] with t ht
  have m' : H.h (v t) ∈ Icc l m := Ioo_subset_Icc_self ht
  simp only [Function.comp_apply,middleRead,u,dite_eq_left m',eq (travel.1 _ m' _ hb).1]

theorem middleRegular {l m : ℝ} (hl : (a+b)/2 < l) (hm : m < (b+c)/2)
    (hb : b ∈ Icc l m) (lt : l < m) (x : C.W.X) (hx : H.h x ∈ Icc l m) :
    ¬ IsCritical C.W.smooth S.middleRead x := by
  have travel := H.flow.travel l m (by linarith [P.interval.1,P.interval.2.1])
    (by linarith [Q.interval.2.1,Q.interval.2.2]) (regularGap P Q hl hm)
  let t : Icc l m := ⟨H.h x,hx⟩
  let z : level H.h (H.h x) := ⟨x,rfl⟩
  let γ := fun s : Icc l m => H.flow.move x s.val
  let w := S.weight (H.flow.move x b)
  have hw : Admissible w := S.valid _ (show H.h (H.flow.move x b) ∈ Icc a c by
    rw [(travel.1 _ hx _ hb).1]
    exact ⟨P.interval.2.1.le,Q.interval.2.1.le⟩)
  have e : γ t = x := H.flow.stay x
  have sm : ContDiff ℝ ∞ (S.later.mix S.earlier w) :=
    (S.later.smoothMix S.earlier).comp (contDiff_const.prodMk contDiff_id)
  suffices h : ¬ IsCritical C.W.smooth S.middleRead (γ t) by rwa [e] at h
  refine curveRegular γ t (uniqueDiffOn_Icc lt _ hx) ?_ (φ := S.later.mix S.earlier w)
    ?_ ((sm.differentiable (by simp) _).hasDerivAt) (S.later.positive S.earlier hw _).ne'
  · intro s u y _ hu
    apply ((travel.2 _ hx).2.2 _ _ s (fun v => (z,u v)) y rfl).mp
    exact ⟨⟨continuousAt_const,fun c _ _ => ⟨univ,isOpen_univ,mem_univ _,
      fun _ => (c x).val,contDiffOn_const,EventuallyEq.rfl⟩⟩,hu⟩
  intro s
  obtain ⟨h₁,h₂⟩ := travel.1 _ hx _ s.property
  unfold middleRead γ
  rw [h₁,h₂ _ hb]

end Schedule

theorem seamPoint (P : Piece H a b k q) {z : block k q P.size}
    (hr : r z.val = P.size) : ∃ p, P.outer p = P.inner z := by
  obtain ⟨u,e,_⟩ := polar_form (z := z.val) (hr.symm ▸ P.pos)
  have m : P.foot (rim u) ∈ level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1} := by
    refine ⟨P.left.2.1 (mem_range_self _),?_⟩
    rintro ⟨p,hp,ep⟩
    have eq := P.left.1.injective ep
    subst p
    exact (not_lt_of_ge u.2.property.ge) hp
  let t : Icc a b := ⟨_,innerSlab P (mem_range_self z)⟩
  refine ⟨(⟨_,m⟩,t),((P.meet _ _).mpr ⟨u,?_,rfl⟩).symm⟩
  have ht : 2*(t.val-a)/(b-a)-1 = f z.val := by
    change 2*(H.h (P.inner z)-a)/(b-a)-1 = _
    rw [P.time]
    have := sub_ne_zero.mpr P.interval.2.1.ne'
    field_simp
    ring
  rw [hr] at e
  exact e.trans (by rw [← ht])

theorem innerPlateau (P : Piece H a b k q) {W : C.W.X → ℝ × ℝ} {v : ℝ × ℝ}
    (inside : ∀ z, W (P.inner z) = v)
    (edge : ∀ z p, P.inner z = P.outer p → ∀ᶠ q in 𝓝 p, W (P.outer q) = v)
    {x} (hx : H.h x ∈ Ioo a b) (m : x ∈ range P.inner) :
    ∀ᶠ y in 𝓝 x, W y = v := by
  obtain ⟨z,rfl⟩ := m
  rcases z.property.2.eq_or_lt with h|h
  · obtain ⟨p,e⟩ := seamPoint P h
    have he := edge z p e.symm
    rw [P.exterior.1.isInducing.nhds_eq_comap p,e,eventually_comap] at he
    filter_upwards [he,(heightContinuous H).continuousAt.eventually
      (isOpen_Ioo.eventually_mem hx)] with y ey hy
    have m : y ∈ slab H.h a b := Ioo_subset_Icc_self hy
    rw [← P.cover] at m
    rcases m with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact inside w
    exact ey w rfl
  have hf : f z.val ∈ Ioo (-1:ℝ) 1 := by
    rw [P.time] at hx
    constructor <;> nlinarith [hx.1,hx.2,P.interval.2.1]
  filter_upwards [innerInterior P hf h] with _ hy
  obtain ⟨w,rfl⟩ := hy
  exact inside w

theorem weightPlot (P : Piece H a b k q) {W : C.W.X → ℝ × ℝ} {v : ℝ × ℝ}
    (inside : ∀ z, W (P.inner z) = v) (along : Along P W)
    (t : Icc a b) {f g : C.W.X → ℝ} (sf : IsSmoothReal C.W.smooth f)
    (sg : IsSmoothReal C.W.smooth g)
    (eq : EqOn W (fun x => (f x,g x)) (level H.h t.val))
    (edge : ∀ u : Rim k q, ∀ p : Base P, p.val = P.foot (rim u) →
      ∀ᶠ y in 𝓝 (P.outer (p,t)), (f y,g y) = v)
    {n} {s : Set (Euclidean n)} {x : s} {l : s → C.W.X}
    (hl : charts C.W.smooth s l x) (hx : H.h (l x) ∈ Ioo a b) :
    Germ (W ∘ l) x := by
  classical
  let T := fun p : Base P × Icc a b => P.outer (p.1,t)
  have ct : Continuous T := P.exterior.1.continuous.comp (continuous_fst.prodMk continuous_const)
  have rep (p) : W (P.outer p) = (f (T p),g (T p)) :=
    (along p.1 p.2 t).trans (eq (P.height (p.1,t)))
  by_cases m : l x ∈ range P.inner
  · have h : ∀ᶠ y in 𝓝 (l x), W y = v := by
      refine innerPlateau P inside ?_ hx m
      intro z p e
      obtain ⟨u,_,hu⟩ := (P.meet _ _).mp e
      exact (ct.continuousAt.eventually (edge u p.1 hu)).mono fun q h => (rep q).trans h
    exact (Quadratic.germ_const v).congr ((hl.1.eventually h).mono fun _ he => he.symm)
  let := C.W.smooth.topologicalManifold.hausdorff
  have ev : ∀ᶠ y in 𝓝 x, l y ∈ range P.outer := by
    filter_upwards [hl.1.eventually ((innerCompact P).isClosed.isOpen_compl.eventually_mem m),
      ((heightContinuous H).continuousAt.comp hl.1).eventually
        (isOpen_Ioo.eventually_mem hx)] with y hn hy
    have h : l y ∈ slab H.h a b := Ioo_subset_Icc_self hy
    rw [← P.cover] at h
    exact h.resolve_left hn
  let p := fun y => if h : l y ∈ range P.outer then h.choose else ev.self_of_nhds.choose
  have e : P.outer ∘ p =ᶠ[𝓝 x] l := by
    filter_upwards [ev] with y hy
    simp only [Function.comp_apply,p,dite_eq_left hy]
    exact hy.choose_spec
  have hp := (P.exterior.2 _ _ s p x rfl).mpr ((DGlue.chartsCongr _ e).mpr hl)
  have ht : charts C.W.smooth s (T ∘ p) x :=
    (P.exterior.2 _ _ s (fun y => ((p y).1,t)) x rfl).mp
      ⟨hp.1,univ,isOpen_univ,mem_univ _,fun _ => t.val,contDiffOn_const,EventuallyEq.rfl⟩
  apply ((scalarPlot (C := C) sf ht).pair (scalarPlot (C := C) sg ht)).congr
  filter_upwards [e] with y hy
  exact (rep (p y)).symm.trans (congrArg W hy)

namespace Schedule
open SmoothManifolds
variable (S : Schedule P Q)

theorem smoothOff (l : Along P S.weight) (r : Along Q S.weight)
    (x : C.W.X) (hx : H.h x ≠ b) :
    PartitionData.ScalarContDiffAt ⊤ C.W.smooth.smoothStructure.val S.read x := by
  have e : openProduct (charts C.W.smooth) (charts C.W.smooth) id :=
    ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
  apply JointTopology.TraceMorse.descend e (x := x)
  intro n s v y hy hv
  change Germ (S.read ∘ v) y
  have ht := scalarPlot (C := C) H.morse.1 hv
  subst x
  by_cases m : H.h (v y) ∈ Ioo a c
  · obtain ⟨f,g,sf,sg,eq,fp,fq⟩ := S.middle
    have hw : Germ (S.weight ∘ v) y := by
      rcases lt_or_gt_of_ne hx with lt|gt
      · refine weightPlot P S.first l (last P) sf sg eq ?_ hv ⟨m.1,lt⟩
        intro u p hp
        change ∀ᶠ y in 𝓝 (finish P p), _
        rw [onSeam P p u hp]
        exact fp _
      let t : Icc b c := ⟨b,le_rfl,Q.interval.2.1.le⟩
      refine weightPlot Q S.second r t sf sg eq ?_ hv ⟨gt,m.2⟩
      intro u p hp
      rw [Q.start (p,t) rfl,hp]
      exact fq _
    exact (hw.pair ht).map (S.later.smoothMix S.earlier)
  exact ht.congr ((S.unchanged m).symm.comp_tendsto hv.1)

/-- The two products need only agree with reference transport on the
labels, and only as germs at the common level. -/
def Aligned :=
  ∀ x ∈ level H.h b, ∀ᶠ y in 𝓝 x, S.weight y = S.weight (H.flow.move y b)

theorem smooth (l : Along P S.weight) (r : Along Q S.weight)
    (al : S.Aligned) : IsSmoothReal C.W.smooth S.read := by
  intro x
  by_cases m : H.h x = b
  · obtain ⟨u,hu,ub⟩ := exists_between (show (a+b)/2 < b by linarith [P.interval.2.1])
    obtain ⟨v,bv,hv⟩ := exists_between (show b < (b+c)/2 by linarith [Q.interval.2.1])
    have sm := S.middleSmooth hu hv ⟨ub.le,bv.le⟩ x (by rw [m]; exact ⟨ub,bv⟩)
    apply ScalarContDiffAt.congr sm
    filter_upwards [al x m] with y hy
    simp only [read,middleRead,hy]
  exact S.smoothOff l r x m

theorem morse (l : Along P S.weight) (r : Along Q S.weight)
    (al : S.Aligned) : IsMorse C.W.smooth S.read :=
  ⟨S.smooth l r al,S.nondegenerate l r⟩

end Schedule

theorem labelTransport {X : Type*} {W : C.W.X → X} (B : Piece H a b k q)
    (t s : Icc a b) (move : ∀ p, B.outer (p,s) = H.flow.move (B.outer (p,t)) s.val)
    (along : Along B W) (v : X) (const : ∀ z, W (B.inner z) = v)
    (wall : C.W.X → Prop)
    (inWall : ∀ y, wall y → y ∈ range B.inner)
    (outside : ∀ y, H.h y = t.val → ¬ wall y →
      ∃ p : Base B, p.val ∉ range B.foot ∧ B.outer (p,t) = y)
    (x y : C.W.X) (hx : H.h x = s.val) (hy : H.h y = t.val)
    (fw : H.flow.move x t.val = y) (bw : H.flow.move y s.val = x)
    (undo : ∀ u, H.h u = t.val → H.flow.move (H.flow.move u s.val) t.val = u) :
    W x = W y := by
  have m : x ∈ range B.inner ∪ range B.outer := by
    rw [B.cover]
    exact show H.h x ∈ Icc a b by rw [hx]; exact s.property
  rcases m with h|⟨⟨p,r⟩,e⟩
  · by_cases w : wall y
    · obtain ⟨z,ez⟩ := h
      obtain ⟨u,eu⟩ := inWall y w
      rw [← ez,← eu,const,const]
    obtain ⟨p,hp,ep⟩ := outside y hy w
    obtain ⟨z,ez⟩ := h
    have he : B.inner z = B.outer (p,s) := by rw [move,ep,bw,ez]
    obtain ⟨u,_,hu⟩ := (B.meet _ _).mp he
    exact (hp ⟨_,hu.symm⟩).elim
  have er : r = s := Subtype.ext ((B.height (p,r)).symm.trans ((congrArg H.h e).trans hx))
  subst r
  have ey : y = B.outer (p,t) := by
    rw [← fw,← e,move,undo _ (B.height _)]
  rw [← e,ey]
  exact along p s t

theorem Schedule.aligned (S : Schedule P Q) (l : Along P S.weight) (r : Along Q S.weight)
    (lp : Follows P (last P)) (rq : Follows Q (firstTime Q)) : S.Aligned := by
  obtain ⟨u,hu,ub⟩ := exists_between (show (a+b)/2 < b by linarith [P.interval.2.1])
  obtain ⟨v,bv,hv⟩ := exists_between (show b < (b+c)/2 by linarith [Q.interval.2.1])
  have au : a ≤ u := by linarith [P.interval.2.1]
  have vc : v ≤ c := by linarith [Q.interval.2.1]
  have tr := (H.flow.travel u v (P.interval.1.trans au) (vc.trans Q.interval.2.2)
    (regularGap P Q hu hv)).1
  intro x hx
  have cont : Tendsto H.h (𝓝 x) (𝓝 b) := by
    rw [← (show H.h x = b from hx)]
    exact (heightContinuous H).continuousAt
  filter_upwards [cont.eventually lp,cont.eventually rq,
    cont.eventually (isOpen_Ioo.eventually_mem (show b ∈ Ioo u v from ⟨ub,bv⟩))]
    with y left right m
  have my : y ∈ slab H.h u v := Ioo_subset_Icc_self m
  have mb : b ∈ Icc u v := ⟨ub.le,bv.le⟩
  obtain ⟨hy,inv⟩ := tr y my b mb
  have back := (inv _ my).trans (H.flow.stay y)
  have undo (z) (h : H.h z = b) : H.flow.move (H.flow.move z (H.h y)) b = z := by
    have mz : z ∈ slab H.h u v := show H.h z ∈ Icc u v by rw [h]; exact mb
    exact ((tr z mz _ my).2 _ mb).trans ((congrArg (H.flow.move z) h.symm).trans (H.flow.stay _))
  rcases le_total (H.h y) b with h|h
  · let t : Icc a b := ⟨_,au.trans my.1,h⟩
    refine labelTransport P (last P) t (left t rfl) l (1,0) S.first (· ∈ range P.free)
      ?_ (fun _ => liftTop P) y _ rfl hy rfl back undo
    rintro _ ⟨p,rfl⟩
    obtain ⟨z,_,e⟩ := P.high p
    exact ⟨z,e⟩
  let t : Icc b c := ⟨_,h,my.2.trans vc⟩
  refine labelTransport Q (firstTime Q) t (right t rfl) r (0,1) S.second (· ∈ range Q.foot)
    ?_ ?_ y _ rfl hy rfl back undo
  · rintro _ ⟨p,rfl⟩
    obtain ⟨z,_,e⟩ := Q.low p
    exact ⟨z,e⟩
  intro z hz out
  let p : Base Q := ⟨z,hz,fun e => out (image_subset_range _ _ e)⟩
  exact ⟨p,out,Q.start (p,firstTime Q) rfl⟩

end IndexGeometry.TOP08.SideMorse.Exchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
universe u v
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

/-- A regular band and a smooth time substitution supported in its interior.
The substitution is allowed to be constant on a smaller band. -/
structure Fold (H : Height C) where
  l : ℝ
  m : ℝ
  lo : 0 ≤ l
  hi : m ≤ 1
  reg : regular C H.h l m
  ρ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ ρ
  active : Set ℝ
  op : IsOpen active
  away : ∀ t ∉ active, ρ =ᶠ[𝓝 t] id
  band : ∀ t ∈ active, t ∈ Icc (0:ℝ) 1 → t ∈ Icc l m ∧ ρ t ∈ Icc l m

namespace Fold
variable (D : Fold H)

theorem trip {x} (hx : x ∈ slab H.h D.l D.m) {t} (ht : t ∈ Icc D.l D.m) :
    H.h (H.flow.move x t) = t ∧
    ∀ s ∈ Icc D.l D.m, H.flow.move (H.flow.move x t) s = H.flow.move x s :=
  (H.flow.travel _ _ D.lo D.hi D.reg).1 x hx t ht

def linked (s t : ℝ) := s = t ∨ (s ∈ Icc D.l D.m ∧ t ∈ Icc D.l D.m)

theorem link (t) (ht : t ∈ Icc (0:ℝ) 1) : D.linked t (D.ρ t) := by
  by_cases h : t ∈ D.active
  · exact .inr (D.band _ h ht)
  exact .inl (D.away t h).eq_of_nhds.symm

theorem run {x} {s t} (h : D.linked s t) (hx : H.h x = s) :
    H.h (H.flow.move x t) = t ∧ H.flow.move (H.flow.move x t) s = x := by
  subst s
  rcases h with rfl | ⟨hs,ht⟩
  · simp only [H.flow.stay,and_self]
  obtain ⟨e,k⟩ := D.trip (x := x) hs ht
  exact ⟨e,(k _ hs).trans (H.flow.stay _)⟩

theorem symm {s t} (h : D.linked s t) : D.linked t s :=
  h.imp Eq.symm And.symm

/-- Local condition for applying the reference flow to variable times. -/
def usable {X : Type*} [TopologicalSpace X] (g : X → C.W.X) (t : X → ℝ) (x : X) :=
  (∀ᶠ y in 𝓝 x, H.h (g y) = t y) ∨
    ∀ᶠ y in 𝓝 x, H.h (g y) ∈ Icc D.l D.m ∧ t y ∈ Icc D.l D.m

theorem usableForward {X : Type*} [TopologicalSpace X] {g : X → C.W.X} {t : X → ℝ} {x}
    (ct : ContinuousAt t x) (ht : ∀ y, t y ∈ Icc (0:ℝ) 1) (e : ∀ y, H.h (g y) = D.ρ (t y)) : D.usable g t x := by
  by_cases h : t x ∈ D.active
  · right
    filter_upwards [ct.eventually (D.op.eventually_mem h)] with y hy
    rw [e]
    exact (D.band _ hy (ht y)).symm
  exact .inl ((ct.eventually (D.away _ h)).mono fun y hy => (e y).trans hy)

theorem usableBack {X : Type*} [TopologicalSpace X] {g : X → C.W.X} {x}
    (cg : ContinuousAt g x) : D.usable g (D.ρ ∘ H.h ∘ g) x := by
  have ct := (heightContinuous H).continuousAt.comp cg
  by_cases h : H.h (g x) ∈ D.active
  · right
    filter_upwards [ct.eventually (D.op.eventually_mem h)] with y hy
    exact D.band _ hy (H.bounds _)
  exact .inl ((ct.eventually (D.away _ h)).mono fun _ hy => hy.symm)

theorem represent {X : Type*} [TopologicalSpace X] {g : X → C.W.X} {t : X → ℝ} {x}
    (h : ∀ᶠ y in 𝓝 x, H.h (g y) ∈ Icc D.l D.m ∧ t y ∈ Icc D.l D.m) :
    ∃ (u : X → level H.h (t x) × Icc D.l D.m) (v : X → Icc D.l D.m),
      (∀ᶠ y in 𝓝 x, H.flow.move (u y).1.val (u y).2.val = g y) ∧
      (∀ᶠ y in 𝓝 x, (v y).val = t y) ∧
      ∀ᶠ y in 𝓝 x, H.flow.move (u y).1.val (v y).val = H.flow.move (g y) (t y) := by
  classical
  let A := fun y => H.h (g y) ∈ Icc D.l D.m ∧ t y ∈ Icc D.l D.m
  have hx : A x := h.self_of_nhds
  let p (y) (hy : A y) : level H.h (t x) × Icc D.l D.m :=
    (⟨_,(D.trip (x := g y) hy.1 hx.2).1⟩,⟨_,hy.1⟩)
  let u := fun y => if hy : A y then p y hy else p x hx
  let v := fun y => if hy : A y then (⟨t y,hy.2⟩ : Icc D.l D.m) else ⟨_,hx.2⟩
  refine ⟨u,v,?_,?_,?_⟩ <;> filter_upwards [h] with y hy <;>
    simp only [u,v,dite_eq_left (show A y from hy),p]
  · exact ((D.trip (x := g y) hy.1 hx.2).2 _ hy.1).trans (H.flow.stay _)
  · exact (D.trip (x := g y) hy.1 hx.2).2 _ hy.2

theorem continuousMove {X : Type*} [TopologicalSpace X] {g : X → C.W.X} {t : X → ℝ} {x}
    (h : D.usable g t x) (cg : ContinuousAt g x) (ct : ContinuousAt t x) :
    ContinuousAt (fun y => H.flow.move (g y) (t y)) x := by
  rcases h with e|h
  · apply cg.congr
    filter_upwards [e] with y hy
    rw [← hy,H.flow.stay]
  obtain ⟨u,v,e,f,r⟩ := D.represent h
  have emb := ((H.flow.travel _ _ D.lo D.hi D.reg).2 _ h.self_of_nhds.2).1
  have cu : ContinuousAt u x := emb.isInducing.continuousAt_iff.mpr (cg.congr (e.mono fun _ he => he.symm))
  have cv : ContinuousAt v x := IsInducing.subtypeVal.continuousAt_iff.mpr (ct.congr (f.mono fun _ he => he.symm))
  exact (emb.continuous.continuousAt.comp (cu.fst.prodMk cv)).congr r

theorem plotMove {n} {s : Set (Euclidean n)} {g : s → C.W.X} {t : s → ℝ} {x}
    (h : D.usable g t x) (cg : charts C.W.smooth s g x) (ct : Germ t x) :
    charts C.W.smooth s (fun y => H.flow.move (g y) (t y)) x := by
  rcases h with e|h
  · refine (DGlue.chartsCongr _ ?_).mp cg
    filter_upwards [e] with y hy
    rw [← hy,H.flow.stay]
  obtain ⟨u,v,e,f,r⟩ := D.represent h
  have mat := ((H.flow.travel _ _ D.lo D.hi D.reg).2 _ h.self_of_nhds.2).2.2
  have cu := (mat _ n s u x rfl).mpr ((DGlue.chartsCongr _ e).mpr cg)
  have cv : ambient Subtype.val s v x := ct.congr (h := fun y => (v y).val) (f.mono fun _ he => he.symm)
  exact (DGlue.chartsCongr _ r).mp ((mat _ n s (fun y => ((u y).1,v y)) x rfl).mp ⟨cu.1,cv⟩)

def back (x : C.W.X) := H.flow.move x (D.ρ (H.h x))

theorem continuousBack : Continuous D.back := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact D.continuousMove (D.usableBack (g := id) continuousAt_id) continuousAt_id
    (D.smooth.continuous.comp (heightContinuous H)).continuousAt

theorem plotBack {n} {s : Set (Euclidean n)} {g : s → C.W.X} {x}
    (h : charts C.W.smooth s g x) : charts C.W.smooth s (D.back ∘ g) x :=
  D.plotMove (D.usableBack h.1) h ((scalarPlot (C := C) H.morse.1 h).map D.smooth)

end Fold

theorem relative_absolute (h : a < b) (s : ℝ) :
    relativeTime a b (absoluteTime a b s) = s := by
  unfold relativeTime absoluteTime
  have := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem absolute_relative (h : a < b) (s : ℝ) :
    absoluteTime a b (relativeTime a b s) = s := by
  unfold relativeTime absoluteTime
  have := sub_ne_zero.mpr h.ne'
  field_simp
  ring

theorem rel_mem (h : a < b) {t} (ht : t ∈ Icc a b) : relativeTime a b t ∈ Time := by
  have pos := sub_pos.mpr h
  unfold relativeTime
  constructor
  · have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr ht.1)) pos.le
    linarith
  · have : 2*(t-a)/(b-a) ≤ 2 := (div_le_iff₀ pos).mpr (by linarith [ht.2])
    linarith

structure Adjustment (P : Piece H a b k q) extends Fold H where
  interval : MapsTo ρ (Icc a b) (Icc a b)
  start : ρ a = a
  finish : ρ b = b
  sign : ∀ t ∈ Icc a b, ρ =ᶠ[𝓝 t] id ∨ ∃ up,
    Quadratic.regular up (relativeTime a b t) ∧ Quadratic.regular up (relativeTime a b (ρ t))

namespace Adjustment
variable {P : Piece H a b k q} (D : Adjustment P)

theorem unitTime (P : Piece H a b k q) (t : Icc a b) : t.val ∈ Icc (0:ℝ) 1 :=
  Icc_subset_Icc P.interval.1 P.interval.2.2 t.property

def time (t : Icc a b) : Icc a b := ⟨_,D.interval t.property⟩
def outer (p : Base P × Icc a b) := H.flow.move (P.outer (p.1,D.time p.2)) p.2.val

theorem outerHeight (p) : H.h (D.outer p) = p.2.val :=
  (D.toFold.run (D.toFold.symm (D.toFold.link _ (unitTime P p.2))) (P.height (p.1,D.time p.2))).1

theorem backOuter (p) : D.back (D.outer p) = P.outer (p.1,D.time p.2) := by
  unfold Fold.back
  rw [D.outerHeight]
  exact (D.toFold.run (D.toFold.symm (D.toFold.link _ (unitTime P p.2))) (P.height (p.1,D.time p.2))).2

theorem outerFixed (p) (h : D.ρ p.2.val = p.2.val) : D.outer p = P.outer p := by
  have e : D.time p.2 = p.2 := Subtype.ext h
  unfold outer
  rw [e,Prod.mk.eta]
  exact (congrArg (H.flow.move (P.outer p)) (P.height p).symm).trans (H.flow.stay _)

theorem outerContinuous : Continuous D.outer := by
  have ct : Continuous D.time := (D.smooth.continuous.comp continuous_subtype_val).subtype_mk _
  apply continuous_iff_continuousAt.mpr
  intro p
  have cg : Continuous (fun p : Base P × Icc a b => P.outer (p.1,D.time p.2)) :=
    P.exterior.1.continuous.comp (continuous_fst.prodMk (ct.comp continuous_snd))
  have cs : Continuous (fun p : Base P × Icc a b => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact D.toFold.continuousMove (D.toFold.usableForward cs.continuousAt (fun z => unitTime P z.2)
    (fun z => P.height (z.1,D.time z.2))) cg.continuousAt cs.continuousAt

theorem outerEmbedding : IsEmbedding D.outer := by
  let B := fun x => (D.back x,H.h x)
  have cb : Continuous B := D.toFold.continuousBack.prodMk (heightContinuous H)
  refine IsEmbedding.of_comp D.outerContinuous cb ?_
  let E := Prod.map P.outer (id : ℝ → ℝ)
  let F := fun p : Base P × Icc a b => ((p.1,D.time p.2),p.2.val)
  have e : B ∘ D.outer = E ∘ F :=
    funext fun p => Prod.ext (D.backOuter p) (D.outerHeight p)
  rw [e]
  have ct : Continuous D.time := (D.smooth.continuous.comp continuous_subtype_val).subtype_mk _
  have cf : Continuous F := (continuous_fst.prodMk (ct.comp continuous_snd)).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have r : Continuous (fun p : (Base P × Icc a b) × ℝ => (p.1.1,p.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  exact (P.exterior.1.prodMap IsEmbedding.id).comp
    (IsEmbedding.of_comp cf r (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))

theorem outerPlot (z) : matchesAt (pair (plotsOn C _) (ambient Subtype.val))
    (charts C.W.smooth) D.outer z := by
  intro n s g x _
  let w := fun t => ((g t).1,D.time (g t).2)
  constructor
  · rintro ⟨h₁,h₂⟩
    have ct : Germ (fun y => (g y).2.val) x := h₂
    have cg : charts C.W.smooth s (P.outer ∘ w) x :=
      (P.exterior.2 _ n s w x rfl).mp ⟨h₁,ct.map D.smooth⟩
    exact D.toFold.plotMove (D.toFold.usableForward ct.cont (fun y => unitTime P (g y).2) (fun y => P.height (w y))) cg ct
  · intro h
    have eq : D.back ∘ (D.outer ∘ g) = P.outer ∘ w := funext fun y => D.backOuter (g y)
    have cg := D.toFold.plotBack h
    rw [eq] at cg
    have t := scalarPlot (C := C) H.morse.1 h
    have et : H.h ∘ (D.outer ∘ g) = fun y => (g y).2.val := funext fun _ => D.outerHeight _
    rw [et] at t
    exact ⟨((P.exterior.2 _ n s w x rfl).mpr cg).1,t⟩

end Adjustment

open JointTopology.TraceMorse.Shell

theorem resizeSame (z : Plane k q) : resize z (f z) = z := ite_eq_left rfl

theorem resizeEq {z : Plane k q} {t : ℝ} (h : Can (r z) (f z) t) :
    resize z t = shiftTo z t := by
  unfold resize
  split
  · subst t; exact (shift_self h).symm
  rfl

theorem resizeRim (u : Rim k q) {β : ℝ} (h : 0 < β) (s t : ℝ) :
    resize (recover (dirs u,s,β)) t = recover (dirs u,t,β) := by
  apply Eq.trans _ (shift_side u h s t)
  apply resizeEq
  exact .inl (h.trans_eq (congrArg (fun p => p.2.2) (Quadratic.coords_recover u s β h)).symm)

def compatible (s t : ℝ) := s = t ∨ ∃ up, Quadratic.regular up s ∧ Quadratic.regular up t

theorem compatible.symm {s t} (h : compatible s t) : compatible t s := by
  rcases h with e|⟨u,h,k⟩
  · exact .inl e.symm
  exact .inr ⟨u,k,h⟩

theorem resized {z : Plane k q} {t} (h : compatible (f z) t) :
    f (resize z t) = t ∧ r (resize z t) = r z ∧ resize (resize z t) (f z) = z := by
  rcases h with rfl|h
  · simp [resizeSame]
  have hc : Can (r z) (f z) t := .inr h
  rw [resizeEq hc]
  obtain ⟨e,g,k⟩ := shift_eq hc
  have inv : Can (r (shiftTo z t)) (f (shiftTo z t)) (f z) := by
    rw [e,g]
    obtain ⟨u,v,w⟩ := h
    exact .inr ⟨u,w,v⟩
  rw [resizeEq inv,k,shift_self hc]
  exact ⟨e,g,rfl⟩

theorem resizePlot {n} {s : Set (Euclidean n)} {x : s} {g : s → Plane k q} {t : s → ℝ}
    (h : (∀ᶠ y in 𝓝 x, t y = f (g y)) ∨ Can (r (g x)) (f (g x)) (t x))
    (hg : Germ g x) (ht : Germ t x) : Germ (fun y => resize (g y) (t y)) x := by
  rcases h with e|h
  · apply hg.congr
    filter_upwards [e] with y hy
    rw [hy,resizeSame]
  have hp := hg.pair ht
  have m : (g x,t x) ∈ domain k q := h
  apply (hp.comp domain_open m shift_smooth).congr
  filter_upwards [hp.cont.eventually (domain_open.eventually_mem m)] with y hy
  exact (resizeEq hy).symm

namespace Adjustment
variable {P : Piece H a b k q} (D : Adjustment P)

def stamp (P : Piece H a b k q) (z : block k q P.size) := H.h (P.inner z)

theorem stampEq (P : Piece H a b k q) (z) :
    stamp P z = absoluteTime a b (f z.val) := P.time z

theorem normStamp (P : Piece H a b k q) (z) :
    relativeTime a b (stamp P z) = f z.val := by
  rw [stampEq,relative_absolute P.interval.2.1]

theorem stampMem (P : Piece H a b k q) (z) : stamp P z ∈ Icc a b :=
  innerSlab P (mem_range_self z)

theorem compatibleTime (t) (ht : t ∈ Icc a b) :
    compatible (relativeTime a b t) (relativeTime a b (D.ρ t)) :=
  (D.sign t ht).imp_left fun h => congrArg (relativeTime a b) h.eq_of_nhds.symm

theorem compatibleStamp (z) :
    compatible (f z.val) (relativeTime a b (D.ρ (stamp P z))) := by
  rw [← normStamp P z]
  exact D.compatibleTime _ (stampMem P z)

def sample (z : block k q P.size) : block k q P.size :=
  ⟨resize z.val (relativeTime a b (D.ρ (stamp P z))),by
    obtain ⟨e,h,_⟩ := resized (D.compatibleStamp z)
    exact ⟨by rw [e]; exact rel_mem P.interval.2.1 (D.interval (stampMem P z)),
      h.trans_le z.property.2⟩⟩

theorem sampleTime (z) : H.h (P.inner (D.sample z)) = D.ρ (stamp P z) := by
  rw [P.time]
  change absoluteTime a b (f (resize _ _)) = _
  rw [(resized (D.compatibleStamp z)).1,absolute_relative P.interval.2.1]

theorem undo (z) : resize (D.sample z).val (relativeTime a b (stamp P z)) = z.val := by
  rw [normStamp]
  exact (resized (D.compatibleStamp z)).2.2

theorem sampleFixed (z) (h : D.ρ (stamp P z) = stamp P z) : D.sample z = z := by
  apply Subtype.ext
  change resize z.val (relativeTime a b (D.ρ (stamp P z))) = z.val
  rw [h,normStamp,resizeSame]

theorem sampleOnto {t} (ht : t ∈ Icc a b) (z) (hz : stamp P z = D.ρ t) :
    ∃ w, stamp P w = t ∧ D.sample w = z := by
  have h : compatible (f z.val) (relativeTime a b t) := by
    rw [← normStamp P z,hz]
    exact (D.compatibleTime _ ht).symm
  obtain ⟨e,u,r⟩ := resized h
  let w : block k q P.size := ⟨resize z.val (relativeTime a b t),
    by exact ⟨by rw [e]; exact rel_mem P.interval.2.1 ht,u.trans_le z.property.2⟩⟩
  have st : stamp P w = t := by
    rw [stampEq,show f w.val = relativeTime a b t from e,absolute_relative P.interval.2.1]
  refine ⟨w,st,Subtype.ext ?_⟩
  change resize w.val (relativeTime a b (D.ρ (stamp P w))) = z.val
  rw [st,← hz,normStamp]
  exact r

theorem stampContinuous (P : Piece H a b k q) : Continuous (stamp P) :=
  (heightContinuous H).comp P.emb.continuous

theorem sampleContinuous : Continuous D.sample := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases D.sign _ (stampMem P z) with h|h
  · refine continuousAt_id.congr ?_
    filter_upwards [(stampContinuous P).continuousAt.eventually h] with y hy
    exact (D.sampleFixed y hy).symm
  have m : (z.val,relativeTime a b (D.ρ (stamp P z))) ∈ domain k q := by
    change Can _ _ _
    rw [← normStamp P z]
    exact .inr h
  let g := fun y => (y.val,relativeTime a b (D.ρ (stamp P y)))
  have cg : Continuous g := by
    have := D.smooth.continuous
    have := stampContinuous P
    unfold g relativeTime
    fun_prop
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply ((shift_smooth.continuousOn.continuousAt (domain_open.mem_nhds m)).comp
    (f := g) cg.continuousAt).congr
  filter_upwards [cg.continuousAt.eventually (domain_open.eventually_mem m)] with y hy
  exact (resizeEq hy).symm

variable {n : ℕ} {s : Set (Euclidean n)} {x : s} {g : s → block k q P.size}

theorem relativeSmooth (a b) : ContDiff ℝ ∞ (relativeTime a b) := by
  unfold relativeTime
  fun_prop

theorem samplePlot (hg : ambient Subtype.val s g x) :
    ambient Subtype.val s (D.sample ∘ g) x := by
  have hs : Germ (stamp P ∘ g) x := scalarPlot (C := C) H.morse.1
    ((P.smooth _ n s g x rfl).mp hg)
  refine resizePlot (g := fun y => (g y).val) ?_ hg
    ((hs.map D.smooth).map (relativeSmooth a b))
  rcases D.sign _ (stampMem P (g x)) with h|h
  · left
    filter_upwards [hs.cont.eventually h] with y hy
    exact (congrArg (relativeTime a b) hy).trans (normStamp P _)
  right
  exact .inr (by rw [← normStamp P (g x)]; exact h)

theorem recoverPlot (hg : ambient Subtype.val s (D.sample ∘ g) x)
    (hs : Germ (stamp P ∘ g) x) : ambient Subtype.val s g x := by
  have h : (∀ᶠ y in 𝓝 x, relativeTime a b (stamp P (g y)) = f (D.sample (g y)).val) ∨
      Can (r (D.sample (g x)).val) (f (D.sample (g x)).val) (relativeTime a b (stamp P (g x))) := by
    rcases D.sign _ (stampMem P (g x)) with e|⟨u,m,t⟩
    · left
      filter_upwards [hs.cont.eventually e] with y hy
      rw [D.sampleFixed (g y) hy,normStamp]
    right
    have he : f (D.sample (g x)).val = relativeTime a b (D.ρ (stamp P (g x))) :=
      (resized (D.compatibleStamp _)).1
    rw [he]
    exact .inr ⟨u,t,m⟩
  have he := resizePlot (g := fun y => (D.sample (g y)).val) h hg (hs.map (relativeSmooth a b))
  exact he.congr (h := fun y => (g y).val) (Eventually.of_forall fun _ => D.undo _)

def inner (z : block k q P.size) := H.flow.move (P.inner (D.sample z)) (stamp P z)

theorem innerHeight (z) : H.h (D.inner z) = stamp P z :=
  (D.toFold.run (D.toFold.symm (D.toFold.link _ (H.bounds (P.inner z)))) (D.sampleTime z)).1

theorem backInner (z) : D.back (D.inner z) = P.inner (D.sample z) := by
  unfold Fold.back
  rw [D.innerHeight]
  exact (D.toFold.run (D.toFold.symm (D.toFold.link _ (H.bounds (P.inner z)))) (D.sampleTime z)).2

theorem innerFixed (z) (h : D.ρ (stamp P z) = stamp P z) : D.inner z = P.inner z := by
  unfold inner
  rw [D.sampleFixed _ h]
  exact H.flow.stay _

theorem innerEmbedding : IsEmbedding D.inner := by
  let := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q P.size)
  let := C.W.smooth.topologicalManifold.hausdorff
  have c : Continuous D.inner := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact D.toFold.continuousMove
      (D.toFold.usableForward (stampContinuous P).continuousAt (fun z => H.bounds (P.inner z)) D.sampleTime)
      (P.emb.continuous.comp D.sampleContinuous).continuousAt (stampContinuous P).continuousAt
  refine (c.isClosedEmbedding ?_).toIsEmbedding
  intro z w e
  have h : D.sample z = D.sample w :=
    P.emb.injective (by rw [← D.backInner,← D.backInner,e])
  have t : stamp P z = stamp P w := by rw [← D.innerHeight,← D.innerHeight,e]
  exact Subtype.ext ((D.undo z).symm.trans (by rw [h,t,D.undo]))

theorem innerPlot (z) : matchesAt (ambient Subtype.val) (charts C.W.smooth) D.inner z := by
  intro n s g x _
  constructor
  · intro hg
    have hs : Germ (stamp P ∘ g) x :=
      scalarPlot (C := C) H.morse.1 ((P.smooth _ n s g x rfl).mp hg)
    have hp := (P.smooth _ n s (D.sample ∘ g) x rfl).mp (D.samplePlot hg)
    exact D.toFold.plotMove
      (D.toFold.usableForward hs.cont (fun y => H.bounds (P.inner (g y))) (fun y => D.sampleTime (g y))) hp hs
  intro hg
  have e : D.back ∘ (D.inner ∘ g) = P.inner ∘ (D.sample ∘ g) := funext fun _ => D.backInner _
  have h := D.toFold.plotBack hg
  rw [e] at h
  have hs := scalarPlot (C := C) H.morse.1 hg
  have et : H.h ∘ (D.inner ∘ g) = stamp P ∘ g := funext fun _ => D.innerHeight _
  rw [et] at hs
  exact D.recoverPlot ((P.smooth _ n s _ x rfl).mpr h) hs

theorem covers : range D.inner ∪ range D.outer = slab H.h a b := by
  ext x
  constructor
  · rintro (⟨z,rfl⟩|⟨p,rfl⟩)
    · exact show H.h (D.inner z) ∈ Icc a b by rw [D.innerHeight]; exact stampMem P z
    exact show H.h (D.outer p) ∈ Icc a b by rw [D.outerHeight]; exact p.2.property
  intro hx
  obtain ⟨e,back⟩ := D.toFold.run (D.toFold.link _ (H.bounds x)) (rfl : H.h x = H.h x)
  have m : D.back x ∈ range P.inner ∪ range P.outer := by
    rw [P.cover]
    exact show H.h (D.back x) ∈ Icc a b by unfold Fold.back; rw [e]; exact D.interval hx
  rcases m with ⟨z,hz⟩|⟨⟨y,s⟩,hy⟩
  · have h : stamp P z = D.ρ (H.h x) := (congrArg H.h hz).trans e
    obtain ⟨w,hw,ew⟩ := D.sampleOnto hx z h
    left
    refine ⟨w,?_⟩
    unfold inner
    rw [hw,ew,hz]
    exact back
  right
  let t : Icc a b := ⟨_,hx⟩
  have h : s = D.time t := Subtype.ext ((P.height (y,s)).symm.trans ((congrArg H.h hy).trans e))
  refine ⟨(y,t),?_⟩
  change H.flow.move (P.outer (y,D.time t)) (H.h x) = _
  rw [← h,hy]
  exact back

theorem meet (z p) : D.inner z = D.outer p ↔ ∃ u : Rim k q,
    z.val = recover (dirs u,2*(p.2.val-a)/(b-a)-1,P.size) ∧ p.1.val = P.foot (rim u) := by
  constructor
  · intro h
    have e : stamp P z = p.2.val := by rw [← D.innerHeight,h,D.outerHeight]
    have he : P.inner (D.sample z) = P.outer (p.1,D.time p.2) := by
      rw [← D.backInner,← D.backOuter p,h]
    obtain ⟨u,hu,hp⟩ := (P.meet _ _).mp he
    refine ⟨u,?_,hp⟩
    rw [← D.undo z,hu,resizeRim u P.pos,e]
    rfl
  · rintro ⟨u,hz,hp⟩
    have e : stamp P z = p.2.val := by
      have ee : f z.val = relativeTime a b p.2.val := by
        rw [hz]
        exact congrArg (fun c => c.2.1) (Quadratic.coords_recover u _ _ P.pos)
      rw [stampEq,ee,absolute_relative P.interval.2.1]
    have he : P.inner (D.sample z) = P.outer (p.1,D.time p.2) := by
      refine (P.meet _ _).mpr ⟨u,?_,hp⟩
      change resize z.val (relativeTime a b (D.ρ (stamp P z))) = _
      rw [hz,resizeRim u P.pos,e]
      rfl
    unfold inner outer
    rw [e,he]

end Adjustment

namespace Adjustment
variable {P : Piece H a b k q} (D : Adjustment P)

theorem center {z : block k q P.size} (hz : z.val = 0) : D.inner z = P.inner z := by
  apply D.innerFixed
  rcases D.sign _ (stampMem P z) with e|⟨u,h,_⟩
  · exact e.eq_of_nhds
  rw [normStamp,hz] at h
  cases u <;> simp [Quadratic.regular,f] at h

theorem fixedSide : ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
    ∀ t : unitInterval, t.val ∈ Icc a b →
      C.side (p,t) ∉ range D.inner ∧ ∃ z, D.outer z = C.side (p,t) ∧
        ∀ s : unitInterval, s.val = a → z.1.val = C.side (p,s) := by
  obtain ⟨w,hw⟩ := P.fixed
  refine ⟨min w H.width,?_⟩
  intro p hp t ht
  obtain ⟨pw,ph⟩ := lt_min_iff.mp (show p.2.val < min w.val H.width.val from hp)
  let u : unitInterval := ⟨D.ρ t.val,Icc_subset_Icc P.interval.1 P.interval.2.2 (D.interval ht)⟩
  obtain ⟨ne,⟨y,s⟩,hs,hy⟩ := hw p pw u (D.interval ht)
  have bt : D.back (C.side (p,t)) = C.side (p,u) := by
    unfold Fold.back
    rw [(H.side p ph t).1]
    exact (H.side p ph t).2.2 u
  constructor
  · rintro ⟨z,hz⟩
    exact ne ⟨D.sample z,by rw [← D.backInner,hz,bt]⟩
  let v : Icc a b := ⟨_,ht⟩
  have es : s = D.time v :=
    Subtype.ext ((P.height (y,s)).symm.trans ((congrArg H.h hs).trans (H.side p ph u).1))
  refine ⟨(y,v),?_,hy⟩
  change H.flow.move (P.outer (y,D.time v)) t.val = _
  rw [← es,hs]
  exact (H.side p ph u).2.2 t

def piece : Piece H a b k q where
  dim := P.dim
  interval := P.interval
  size := P.size
  pos := P.pos
  inner := D.inner
  emb := D.innerEmbedding
  smooth := D.innerPlot
  time z := (D.innerHeight z).trans (P.time _)
  foot := P.foot
  free := P.free
  low p := by
    obtain ⟨z,hz,e⟩ := P.low p
    refine ⟨z,hz,(D.innerFixed _ ?_).trans e⟩
    have m : stamp P z = a := (congrArg H.h e).trans (P.left.2.1 (mem_range_self _))
    rw [m,D.start]
  high p := by
    obtain ⟨z,hz,e⟩ := P.high p
    refine ⟨z,hz,(D.innerFixed _ ?_).trans e⟩
    have m : stamp P z = b := (congrArg H.h e).trans (P.right.2.1 (mem_range_self _))
    rw [m,D.finish]
  left := P.left
  right := P.right
  critical := by
    obtain ⟨z,hz,i,h⟩ := P.critical
    refine ⟨z,hz,?_⟩
    rw [D.center hz]
    exact ⟨i,h⟩
  outer := D.outer
  exterior := ⟨D.outerEmbedding,D.outerPlot⟩
  start p h := (D.outerFixed _ (by rw [h,D.start])).trans (P.start p h)
  height := D.outerHeight
  cover := D.covers
  meet := D.meet
  fixed := D.fixedSide

theorem graph : D.piece.graph = P.graph := by
  funext x y
  apply propext
  constructor
  · rintro ⟨l,r,z,hx,ht,hy⟩
    exact ⟨l,r,z,hx,ht,(D.outerFixed z (by rw [ht,D.finish])).symm.trans hy⟩
  rintro ⟨l,r,z,hx,ht,hy⟩
  exact ⟨l,r,z,hx,ht,(D.outerFixed z (by rw [ht,D.finish])).trans hy⟩

theorem straight (t : Icc a b) (e : ∀ᶠ s in 𝓝 t.val, D.ρ s = t.val) : Straight D.piece t := by
  constructor
  · filter_upwards [e] with s hs
    intro u hu p
    have et : D.time u = t := Subtype.ext (show D.ρ u.val = t.val by rw [hu,hs])
    change D.outer (p,u) = H.flow.move (D.outer (p,t)) s
    rw [D.outerFixed (p,t) e.self_of_nhds]
    change H.flow.move (P.outer (p,D.time u)) u.val = _
    rw [et,hu]
  filter_upwards [e] with s hs
  intro z hz
  have st : stamp P z = s := (D.innerHeight z).symm.trans hz
  have h : stamp P (D.sample z) = t.val := by
    exact (D.sampleTime z).trans (by rw [st,hs])
  refine ⟨D.sample z,?_,(D.innerHeight _).trans h,?_⟩
  · change resize z.val (relativeTime a b (D.ρ (stamp P z))) = _
    rw [st,hs]
  change D.inner z = H.flow.move (D.inner (D.sample z)) s
  rw [D.innerFixed _ (by rw [h,e.self_of_nhds])]
  unfold inner
  rw [st]

end Adjustment

/-- Collapse the time coordinate in a neighborhood of the common level.
The two sides of the level stay on their respective sides. -/
theorem commonFold (P : Piece H a b k q) (Q : Piece H b c i j) :
    ∃ D : Fold H, D.active = Ioo D.l D.m ∧ (a+b)/2 < D.l ∧ D.m < (b+c)/2 ∧
      (∀ᶠ t in 𝓝 b, D.ρ t = b) ∧
      (∀ t ≤ b, D.ρ t ∈ Icc t b) ∧ (∀ t ≥ b, D.ρ t ∈ Icc b t) := by
  obtain ⟨l,hl,lb⟩ := exists_between (show (a+b)/2 < b by linarith [P.interval.2.1])
  obtain ⟨m,bm,hm⟩ := exists_between (show b < (b+c)/2 by linarith [Q.interval.2.1])
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_Ioo.mem_nhds (show b ∈ Ioo l m from ⟨lb,bm⟩))
  let B : ContDiffBump b := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ρ : ℝ → ℝ := fun t => t + B t * (b-t)
  have left (t) (h : t ≤ b) : ρ t ∈ Icc t b := by
    unfold ρ
    constructor <;> nlinarith [B.nonneg' t,B.le_one (x := t)]
  have right (t) (h : b ≤ t) : ρ t ∈ Icc b t := by
    unfold ρ
    constructor <;> nlinarith [B.nonneg' t,B.le_one (x := t)]
  have lo : 0 ≤ l := by linarith [P.interval.1,P.interval.2.1]
  have hi : m ≤ 1 := by linarith [Q.interval.2.1,Q.interval.2.2]
  refine ⟨⟨l,m,lo,hi,regularGap P Q hl hm,ρ,
    contDiff_id.add (B.contDiff.mul (contDiff_const.sub contDiff_id)),Ioo l m,isOpen_Ioo,?_,?_⟩,rfl,hl,hm,?_,left,right⟩
  · intro t ht
    have n : t ∉ tsupport B := by rw [B.tsupport_eq]; exact fun e => ht (sub e)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp n] with s hs
    change B s = 0 at hs
    simp [ρ,hs]
  · intro t ht _
    refine ⟨Ioo_subset_Icc_self ht,Ioo_subset_Icc_self ?_⟩
    rcases le_total t b with e|e
    · exact ⟨ht.1.trans_le (left t e).1,(left t e).2.trans_lt bm⟩
    exact ⟨lb.trans_le (right t e).1,(right t e).2.trans_lt ht.2⟩
  · filter_upwards [B.eventuallyEq_one] with s hs
    change B s = 1 at hs
    simp [ρ,hs]

theorem straighten (P : Piece H a b k q) (Q : Piece H b c i j) :
    ∃ (P' : Piece H a b k q) (Q' : Piece H b c i j),
      P'.foot = P.foot ∧ P'.free = P.free ∧ P'.graph = P.graph ∧
      Q'.foot = Q.foot ∧ Q'.free = Q.free ∧ Q'.graph = Q.graph ∧
      Straight P' (last P') ∧ Straight Q' (firstTime Q') := by
  obtain ⟨D,act,hl,hm,e,left,right⟩ := commonFold P Q
  have away : ∀ t ∉ Ioo D.l D.m, D.ρ =ᶠ[𝓝 t] id := by rw [← act]; exact D.away
  have ab := P.interval.2.1
  have bc := Q.interval.2.1
  have ha : D.ρ a = a := (away a (fun h => by linarith [h.1])).eq_of_nhds
  have hc : D.ρ c = c := (away c (fun h => by linarith [h.2])).eq_of_nhds
  have pos (t) (h : t ∈ Icc D.l D.m) : Quadratic.regular true (relativeTime a b t) := by
    change 0 < 2*(t-a)/(b-a)-1
    exact sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith [h.1]))
  have neg (t) (h : t ∈ Icc D.l D.m) : Quadratic.regular false (relativeTime b c t) := by
    change 2*(t-b)/(c-b)-1 < 0
    exact sub_neg.mpr ((div_lt_iff₀ (sub_pos.mpr bc)).mpr (by linarith [h.2]))
  let L : Adjustment P := {
    toFold := D
    interval := fun t ht => ⟨ht.1.trans (left t ht.2).1,(left t ht.2).2⟩
    start := ha
    finish := e.self_of_nhds
    sign := fun t ht => by
      by_cases h : t ∈ Ioo D.l D.m
      · exact .inr ⟨true,pos t (Ioo_subset_Icc_self h),pos _ (D.band t (by rwa [act]) (Icc_subset_Icc P.interval.1 P.interval.2.2 ht)).2⟩
      exact .inl (away _ h) }
  let R : Adjustment Q := {
    toFold := D
    interval := fun t ht => ⟨(right t ht.1).1,(right t ht.1).2.trans ht.2⟩
    start := e.self_of_nhds
    finish := hc
    sign := fun t ht => by
      by_cases h : t ∈ Ioo D.l D.m
      · exact .inr ⟨false,neg t (Ioo_subset_Icc_self h),neg _ (D.band t (by rwa [act]) (Icc_subset_Icc Q.interval.1 Q.interval.2.2 ht)).2⟩
      exact .inl (away _ h) }
  exact ⟨L.piece,R.piece,rfl,rfl,L.graph,rfl,rfl,R.graph,
    L.straight (last P) e,R.straight (firstTime Q) e⟩

/-- Rearrangement of the scalar Morse data on the same manifold, with
straightened parametrizations for extending the blocks. -/
theorem rearrange (P : Piece H a b k q) (Q : Piece H b c i j)
    (apart : Disjoint (range P.free) (range Q.foot)) :
    ∃ (P' : Piece H a b k q) (Q' : Piece H b c i j) (S : Schedule P' Q'),
      P'.foot = P.foot ∧ P'.free = P.free ∧ P'.graph = P.graph ∧
      Q'.foot = Q.foot ∧ Q'.free = Q.free ∧ Q'.graph = Q.graph ∧
      Straight P' (last P') ∧ Straight Q' (firstTime Q') ∧
      Along P' S.weight ∧ Along Q' S.weight ∧ IsMorse C.W.smooth S.read := by
  obtain ⟨L,R,p₁,p₂,p₃,q₁,q₂,q₃,ls,rs⟩ := straighten P Q
  have d : Disjoint (range L.free) (range R.foot) := by rwa [p₂,q₁]
  obtain ⟨S,h,k⟩ := Schedule.construct d
  exact ⟨L,R,S,p₁,p₂,p₃,q₁,q₂,q₃,ls,rs,h,k,S.morse h k (S.aligned h k ls.1 rs.1)⟩

end IndexGeometry.TOP08.SideMorse.Exchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

namespace Clock
variable {x y z v : ℝ} (F : Clock a c x y) (G : Clock a c z v)

theorem onto (w) : Function.Surjective (F.mix G w) := by
  intro t
  by_cases h : t ∈ Ioo a c
  · have ct : Continuous (F.mix G w) :=
      (F.smoothMix G).continuous.comp (continuous_const.prodMk continuous_id)
    have m : t ∈ Ioo (F.mix G w a) (F.mix G w c) := by
      rw [(F.unchanged G a (by simp)).self_of_nhds w,
          (F.unchanged G c (by simp)).self_of_nhds w]
      exact h
    obtain ⟨s,_,e⟩ := intermediate_value_Ioo (h.1.trans h.2).le ct.continuousOn m
    exact ⟨s,e⟩
  exact ⟨_,(F.unchanged G t h).self_of_nhds w⟩

def unmix (w : ℝ × ℝ) := Function.invFun (F.mix G w)

theorem right (w t) : F.mix G w (F.unmix G w t) = t :=
  Function.rightInverse_invFun (F.onto G w) t

theorem mono {w} (h : Admissible w) : StrictMono (F.mix G w) :=
  strictMono_of_deriv_pos (F.positive G h)

theorem left {w} (h : Admissible w) (t) : F.unmix G w (F.mix G w t) = t :=
  (F.mono G h).injective (F.right G _ _)

theorem invMono {w} (h : Admissible w) : StrictMono (F.unmix G w) := by
  intro s t e
  rw [← (F.mono G h).lt_iff_lt,F.right,F.right]
  exact e

theorem invFixed {w} (h : Admissible w) (t) (ht : t ∉ Ioo a c) : F.unmix G w t = t := by
  apply (F.mono G h).injective
  rw [F.right,(F.unchanged G t ht).self_of_nhds w]

theorem invCont {X : Type*} [TopologicalSpace X] {w : X → ℝ × ℝ} {t : X → ℝ} {p : X}
    (hw : ∀ᶠ s in 𝓝 p, Admissible (w s)) (cw : ContinuousAt w p) (ct : ContinuousAt t p) :
    ContinuousAt (fun s => F.unmix G (w s) (t s)) p := by
  have cont (r : ℝ) : ContinuousAt (fun s => F.mix G (w s) r) p :=
    (F.smoothMix G).continuous.continuousAt.comp (cw.prodMk continuousAt_const)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have e : F.mix G (w p) r < t p :=
      ((F.mono G hw.self_of_nhds) hr).trans_eq (F.right G _ _)
    filter_upwards [hw,(cont r).eventually_lt ct e] with s h hs
    exact (F.mono G h).lt_iff_lt.mp (hs.trans_eq (F.right G _ _).symm)
  intro r hr
  have e : t p < F.mix G (w p) r :=
    (F.right G _ _).symm.trans_lt ((F.mono G hw.self_of_nhds) hr)
  filter_upwards [hw,ct.eventually_lt (cont r) e] with s h hs
  exact (F.mono G h).lt_iff_lt.mp ((F.right G _ _).trans_lt hs)

open private JointTopology.Shell.localRoot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSlabFlow

/-- The inverse time is jointly smooth on admissible plots even at
the boundary of the parameter simplex. -/
theorem invPlot {n} {s : Set (Euclidean n)} {p : s} {w : s → ℝ × ℝ} {t : s → ℝ}
    (hw : ∀ᶠ y in 𝓝 p, Admissible (w y)) (cw : Germ w p) (ct : Germ t p) :
    Germ (fun y => F.unmix G (w y) (t y)) p := by
  let r := fun y => F.unmix G (w y) (t y)
  have cr : ContinuousAt r p := F.invCont G hw cw.cont ct.cont
  obtain ⟨U,o,m,W,dW,eW⟩ := cw
  obtain ⟨V,i,l,T,dT,eT⟩ := ct
  let L := fun x : Euclidean n × ℝ => F.mix G (W x.1) x.2 - T x.1
  have dL : ∀ᶠ z in 𝓝 (p.val,r p), ContDiffAt ℝ ∞ L z := by
    filter_upwards [continuous_fst.continuousAt.eventually (o.eventually_mem m),
      continuous_fst.continuousAt.eventually (i.eventually_mem l)] with y hy hz
    have d := (dW.contDiffAt (o.mem_nhds hy)).comp y contDiffAt_fst
    exact ((F.smoothMix G).contDiffAt.comp y (d.prodMk contDiffAt_snd)).sub
      ((dT.contDiffAt (i.mem_nhds hz)).comp y contDiffAt_fst)
  have sm : ContDiff ℝ ∞ (F.mix G (W p.val)) :=
    (F.smoothMix G).comp (contDiff_const.prodMk contDiff_id)
  have pos : 0 < deriv (F.mix G (W p.val)) (r p) := by
    rw [show W p.val = w p from eW.eq_of_nhds]
    exact F.positive G hw.self_of_nhds _
  obtain ⟨g,A,op,mem,dg,eg⟩ := JointTopology.Shell.localRoot (G := L) dL
    (((sm.differentiable (by simp) _).hasDerivAt).sub_const (T p.val)) pos
  have root : ∀ᶠ y in 𝓝 p, L (y.val,r y) = 0 := by
    filter_upwards [eW,eT] with y hy ht
    change F.mix G (W y.val) (r y) - T y.val = 0
    rw [show W y.val = w y from hy,show T y.val = t y from ht]
    exact sub_eq_zero.mpr (F.right G _ _)
  refine ⟨A,op,mem,g,dg,?_⟩
  filter_upwards [(continuousAt_subtype_val.prodMk cr).eventually eg,root] with y hy h
  exact hy (h.trans root.self_of_nhds.symm)

end Clock
end IndexGeometry.TOP08.SideMorse.Exchange

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds.ModelData
open Quadratic (Germ)
open scoped ContDiff
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

/-- A fold supported in any prescribed open set of regular times,
constant over a given compact interval. The band may touch 0 or 1. -/
theorem intervalFold (H : Height C) {U : Set ℝ} (o : IsOpen U)
    {x y e : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (he : e ∈ Icc x y)
    (sub : Icc x y ⊆ U) (reg : regular C H.h x y) :
    ∃ D : Fold H, D.active ⊆ U ∧
      (∀ t ∈ Icc x y, ∀ᶠ s in 𝓝 t, D.ρ s = e) ∧
      (∀ t ≤ e, D.ρ t ∈ Icc t e) ∧ (∀ t ≥ e, D.ρ t ∈ Icc e t) := by
  let V := U \ H.h '' {z | IsCritical C.W.smooth H.h z}
  have op : IsOpen V := o.sdiff (H.finite.image H.h).isClosed
  have sv : Icc x y ⊆ V := by
    intro t ht
    refine ⟨sub ht,?_⟩
    rintro ⟨z,h,rfl⟩
    exact reg z ht h
  have xy := he.1.trans he.2
  obtain ⟨u,v,⟨ux,xv⟩,su⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (op.mem_nhds (sv (left_mem_Icc.mpr xy)))
  obtain ⟨p,q,⟨py,yq⟩,sq⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (op.mem_nhds (sv (right_mem_Icc.mpr xy)))
  obtain ⟨l,ul,lx⟩ := exists_between ux
  obtain ⟨m,ym,mq⟩ := exists_between yq
  have whole : Icc l m ⊆ V := by
    intro t ht
    rcases le_total t x with h|h
    · exact su ⟨ul.trans_le ht.1,h.trans_lt xv⟩
    rcases le_total t y with k|k
    · exact sv ⟨h,k⟩
    exact sq ⟨py.trans_le k,ht.2.trans_lt mq⟩
  let center := (x+y)/2
  have hgap : (y-x)/2 < min (center-l) (m-center) := by
    unfold center
    exact lt_min (by linarith) (by linarith)
  obtain ⟨r,hr,rh⟩ := exists_between hgap
  obtain ⟨R,hR,Rh⟩ := exists_between rh
  let B : ContDiffBump center := ⟨r,R,by linarith,hR⟩
  have supp : tsupport B ⊆ Ioo l m := by
    rw [B.tsupport_eq]
    intro t ht
    have h : |t-center| ≤ R := by simpa [Metric.mem_closedBall,Real.dist_eq,B] using ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    obtain ⟨r₁,r₂⟩ := lt_min_iff.mp Rh
    constructor <;> linarith
  let ρ := fun t => t + B t * (e-t)
  have left (t) (h : t ≤ e) : ρ t ∈ Icc t e := by
    unfold ρ
    constructor <;> nlinarith [B.nonneg' t,B.le_one (x := t)]
  have right (t) (h : e ≤ t) : ρ t ∈ Icc e t := by
    unfold ρ
    constructor <;> nlinarith [B.nonneg' t,B.le_one (x := t)]
  have band : regular C H.h (max 0 l) (min 1 m) := by
    intro z hz h
    exact (whole ⟨(le_max_right _ _).trans hz.1,hz.2.trans (min_le_right _ _)⟩).2 ⟨z,h,rfl⟩
  refine ⟨⟨_,_,le_max_left _ _,min_le_left _ _,band,ρ,
    contDiff_id.add (B.contDiff.mul (contDiff_const.sub contDiff_id)),
    Ioo l m,isOpen_Ioo,?_,?_⟩,
    fun t ht => (whole (Ioo_subset_Icc_self ht)).1,?_,left,right⟩
  · intro t ht
    have n : t ∉ tsupport B := fun m => ht (supp m)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp n] with s hs
    change B s = 0 at hs
    simp [ρ,hs]
  · intro t ht h
    have mt : t ∈ Icc (max 0 l) (min 1 m) :=
      ⟨max_le h.1 ht.1.le,le_min h.2 ht.2.le⟩
    have me : e ∈ Icc (max 0 l) (min 1 m) :=
      ⟨max_le (hx.trans he.1) (lx.le.trans he.1),le_min (he.2.trans hy) (he.2.trans ym.le)⟩
    refine ⟨mt,?_⟩
    rcases le_total t e with h'|h'
    · exact Icc_subset_Icc mt.1 me.2 (left _ h')
    exact Icc_subset_Icc me.1 mt.2 (right _ h')
  intro t ht
  have m : t ∈ Metric.ball center B.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    change -r < t-center ∧ t-center < r
    unfold center
    constructor <;> linarith [ht.1,ht.2]
  filter_upwards [B.eventuallyEq_one_of_mem_ball m] with s hs
  change B s = 1 at hs
  simp [ρ,hs]

theorem regularSide (P : Piece H a b k q) {x y} (hx : a ≤ x) (hy : y ≤ b)
    (h : (a+b)/2 ∉ Icc x y) : regular C H.h x y := by
  intro z hz c
  obtain ⟨w,hw,_,crit⟩ := P.critical
  have eq := (crit z ⟨hx.trans hz.1,hz.2.trans hy⟩).mp c
  have e : H.h z = (a+b)/2 := by rw [eq,P.time,hw]; simp [f]; ring
  exact h (e ▸ (show H.h z ∈ Icc x y from hz))

theorem lowerFold (P : Piece H a b k q) {t} (ht : t ∈ Ico a ((a+b)/2)) :
    ∃ D : Adjustment P, (∀ r ∈ Icc a t, ∀ᶠ s in 𝓝 r, D.ρ s = a) ∧
      D.ρ =ᶠ[𝓝 b] id := by
  have ab := P.interval.2.1
  have hc : t ≤ b := by linarith [ht.2]
  have m : Icc a t ⊆ Iio ((a+b)/2) := fun _ h => h.2.trans_lt ht.2
  obtain ⟨D,act,flat,_,right⟩ := intervalFold H isOpen_Iio P.interval.1
    (hc.trans P.interval.2.2) (left_mem_Icc.mpr ht.1) m
    (regularSide P le_rfl hc (fun h => ht.2.not_ge h.2))
  have eq := D.away b (fun h => (show b < (a+b)/2 from act h).not_ge (by linarith))
  have neg (s) (h : s < (a+b)/2) : Quadratic.regular false (relativeTime a b s) := by
    change 2*(s-a)/(b-a)-1 < 0
    exact sub_neg.mpr ((div_lt_iff₀ (sub_pos.mpr ab)).mpr (by linarith))
  refine ⟨⟨D,fun s hs => ⟨(right s hs.1).1,(right s hs.1).2.trans hs.2⟩,
    (flat _ (left_mem_Icc.mpr ht.1)).self_of_nhds,eq.eq_of_nhds,?_⟩,flat,eq⟩
  intro s hs
  by_cases h : s ∈ D.active
  · exact .inr ⟨false,neg _ (act h),neg _ ((right _ hs.1).2.trans_lt (act h))⟩
  exact .inl (D.away _ h)

theorem upperFold (P : Piece H a b k q) {t} (ht : t ∈ Ioc ((a+b)/2) b) :
    ∃ D : Adjustment P, (∀ r ∈ Icc t b, ∀ᶠ s in 𝓝 r, D.ρ s = b) ∧
      D.ρ =ᶠ[𝓝 a] id := by
  have ab := P.interval.2.1
  have hc : a ≤ t := by linarith [ht.1]
  have m : Icc t b ⊆ Ioi ((a+b)/2) := fun _ h => ht.1.trans_le h.1
  obtain ⟨D,act,flat,left,_⟩ := intervalFold H isOpen_Ioi (P.interval.1.trans hc)
    P.interval.2.2 (right_mem_Icc.mpr ht.2) m
    (regularSide P hc le_rfl (fun h => ht.1.not_ge h.1))
  have eq := D.away a (fun h => (show (a+b)/2 < a from act h).not_ge (by linarith))
  have pos (s) (h : (a+b)/2 < s) : Quadratic.regular true (relativeTime a b s) := by
    change 0 < 2*(s-a)/(b-a)-1
    exact sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr ab)).mpr (by linarith))
  refine ⟨⟨D,fun s hs => ⟨hs.1.trans (left s hs.2).1,(left s hs.2).2⟩,
    eq.eq_of_nhds,(flat _ (right_mem_Icc.mpr ht.2)).self_of_nhds,?_⟩,flat,eq⟩
  intro s hs
  by_cases h : s ∈ D.active
  · exact .inr ⟨true,pos _ (act h),pos _ ((show (a+b)/2 < s from act h).trans_le (left _ hs.2).1)⟩
  exact .inl (D.away _ h)

namespace Adjustment
variable {P : Piece H a b k q} (D : Adjustment P)

theorem straightOn (t : Icc a b) {I : Set ℝ} (m : t.val ∈ I) (flat : ∀ s ∈ I, D.ρ s = t.val) :
    StraightOn D.piece t I := by
  have et := flat _ m
  constructor
  · intro u hu p
    have he : D.time u = t := Subtype.ext (flat _ hu)
    change D.outer (p,u) = H.flow.move (D.outer (p,t)) u.val
    rw [D.outerFixed (p,t) et]
    change H.flow.move (P.outer (p,D.time u)) u.val = _
    rw [he]
  intro z hz
  have st : stamp P z ∈ I := (D.innerHeight z) ▸ (show H.h (D.inner z) ∈ I from hz)
  have h : stamp P (D.sample z) = t.val := (D.sampleTime z).trans (flat _ st)
  refine ⟨D.sample z,?_,(D.innerHeight _).trans h,?_⟩
  · change resize z.val (relativeTime a b (D.ρ (stamp P z))) = _
    rw [flat _ st]
  change D.inner z = H.flow.move (D.inner (D.sample z)) (H.h (D.inner z))
  erw [D.innerHeight,D.innerFixed (D.sample z) (by erw [h,et])]
  rfl

theorem keepStraight {t : Icc a b} (ht : Straight P t) (eq : D.ρ =ᶠ[𝓝 t.val] id) :
    Straight D.piece t := by
  constructor
  · filter_upwards [ht.1,eq] with s hs e
    intro u hu p
    change D.outer (p,u) = H.flow.move (D.outer (p,t)) s
    rw [D.outerFixed (p,t) eq.eq_of_nhds,D.outerFixed (p,u) (by change D.ρ u.val = u.val; rw [hu]; exact e)]
    exact hs _ hu p
  filter_upwards [ht.2,eq] with s hs e
  intro z hz
  have st : stamp P z = s := (D.innerHeight z).symm.trans hz
  obtain ⟨w,hw,m,he⟩ := hs z st
  refine ⟨w,hw,(D.innerHeight _).trans m,?_⟩
  change D.inner z = H.flow.move (D.inner w) s
  rw [D.innerFixed z (by rw [st]; exact e),
    D.innerFixed w (by rw [show stamp P w = t.val from m]; exact eq.eq_of_nhds)]
  exact he

end Adjustment

theorem prepare (P : Piece H a b k q) (Q : Piece H b c i j)
    (apart : Disjoint (range P.free) (range Q.foot)) :
    ∃ (P' : Piece H a b k q) (Q' : Piece H b c i j) (S : Schedule P' Q'),
      P'.foot = P.foot ∧ P'.free = P.free ∧ P'.graph = P.graph ∧
      Q'.foot = Q.foot ∧ Q'.free = Q.free ∧ Q'.graph = Q.graph ∧
      Prepared P' Q' S := by
  obtain ⟨L,R,S,p₁,p₂,p₃,q₁,q₂,q₃,ls,rs,_⟩ := rearrange P Q apart
  obtain ⟨s,hs,es⟩ := S.lowerTime
  obtain ⟨t,ht,et⟩ := S.upperTime
  have m : absoluteTime a b s.val ∈ Ioo a ((a+b)/2) := by
    unfold absoluteTime
    constructor <;> nlinarith [P.interval.2.1,hs.1,hs.2]
  have n : absoluteTime b c t.val ∈ Ioo ((b+c)/2) c := by
    unfold absoluteTime
    constructor <;> nlinarith [Q.interval.2.1,ht.1,ht.2]
  obtain ⟨D,flat,ed⟩ := lowerFold L (Ioo_subset_Ico_self m)
  obtain ⟨E,flat',ee⟩ := upperFold R (Ioo_subset_Ioc_self n)
  have h : Disjoint (range D.piece.free) (range E.piece.foot) := by
    change Disjoint (range L.free) (range R.foot)
    rwa [p₂,q₁]
  obtain ⟨T,l,r⟩ := Schedule.construct h
  let U : Schedule D.piece E.piece := {T with later := S.later, earlier := S.earlier}
  refine ⟨D.piece,E.piece,U,p₁,p₂,D.graph.trans p₃,q₁,q₂,E.graph.trans q₃,
    l,r,D.keepStraight ls ed,E.keepStraight rs ee,⟨_,m,es,?_⟩,⟨_,n,et,?_⟩⟩
  · exact D.straightOn (firstTime L) (left_mem_Icc.mpr m.1.le)
      (fun _ h => (flat _ h).self_of_nhds)
  exact E.straightOn (last R) (right_mem_Icc.mpr n.2.le)
    (fun _ h => (flat' _ h).self_of_nhds)

theorem Prepared.morse {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q}
    (p : Prepared P Q S) : IsMorse C.W.smooth S.read :=
  S.morse p.left p.right (S.aligned p.left p.right p.lower.1 p.upper.1)

end IndexGeometry.TOP08.SideMorse.Exchange

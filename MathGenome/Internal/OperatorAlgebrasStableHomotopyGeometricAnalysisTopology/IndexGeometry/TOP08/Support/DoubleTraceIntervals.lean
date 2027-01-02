import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.HadamardLocal
import Mathlib.Tactic.Module
import Mathlib.Topology.Subpath
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTraceIntervals
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCover
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.DoubleTraceIntervals
open DoubleTraceSpec IntersectionSpec Quadratic IndexGeometry.TOP08.Geometry
open Set Filter JointTopology.Homotopy.HCover.Spec
open scoped Topology ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (d : Data)
open private same from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
theorem reverseTerm (a : P202Specs.Topology.Pi1 d.M d.b) (z : ℤ) :
    term d a⁻¹ (-z) = term d a z := by
  let x := MonoidAlgebra.single a z
  have eq : project d.P.dim (x - epsilon _ d.P.dim * bar x) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨x,rfl⟩)
  rw [map_sub,sub_eq_zero,epsilon,d.odd.neg_one_pow,neg_one_mul] at eq
  simpa only [term,MonoidAlgebra.single_neg,x,bar_single] using eq.symm
open P202Specs.Topology P202.Topology.SubgroupCoverConstruction

theorem sheetNeighborhood {M : Space} (y : M) :
    ∃ U : Set M, y ∈ U ∧ CoverNeighborhood U := by
  let e := chartAt (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) y
  have hy : y ∈ e.source := mem_chart_source _ _
  have emb := M.model.isClosedEmbedding.isEmbedding
  obtain ⟨r,hr,hsub⟩ := (emb.isInducing.basis_nhds
    (Metric.nhds_basis_ball (x := M.model (e y)))).mem_iff.mp
      (e.open_target.mem_nhds (e.map_source hy))
  let V := M.model ⁻¹' Metric.ball (M.model (e y)) r
  have hv : V ⊆ e.symm.source := hsub
  have hsc : IsSimplyConnected V := by
    rw [← emb.isSimplyConnected_image,image_preimage_eq_inter_range]
    let := ((convex_ball (M.model (e y)) r).inter M.model.convex_range).contractibleSpace
      ⟨M.model (e y),Metric.mem_ball_self hr,mem_range_self _⟩
    exact inferInstanceAs (SimplyConnectedSpace _)
  let := hsc.simplyConnectedSpace
  let hU := e.symm.homeomorphOfImageSubsetSource hv rfl
  have hs : IsSimplyConnected (e.symm '' V) := hU.symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨e.symm '' V,⟨e y,Metric.mem_ball_self hr,e.left_inv hy⟩,
    e.symm.isOpen_image_of_subset_source (Metric.isOpen_ball.preimage M.model.continuous) hv,
    hs.isPathConnected,?_⟩
  intro x hx a ha
  obtain ⟨F,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hs).2 x a ha
  exact congrArg ofClass (Path.Homotopic.Quotient.eq.mpr ⟨F⟩)

theorem localLabel (p : d.X × d.X) (a : Pi1 d.M d.b)
    (ha : prepend a (d.lift p.2) = d.lift p.1) :
    ∀ᶠ q in 𝓝 p, d.f q.1 = d.f q.2 → prepend a (d.lift q.2) = d.lift q.1 := by
  have key (z : Total d.b) : ∃ U ∈ 𝓝 z, InjOn (@down d.M d.b) U := by
    obtain ⟨⟨y,c⟩,rfl⟩ := (JointTopology.Homotopy.HCover.identification d.b).2 z
    obtain ⟨U,hy,hU⟩ := sheetNeighborhood (M := d.M) y
    exact ⟨_,(sheet_isOpen ⊥ c hU hy).mem_nhds (center_mem_sheet ⊥ c hy),
      (sheet_bijOn ⊥ c hU hy).2.1⟩
  obtain ⟨U,hU,h⟩ := key (d.lift p.1)
  have h1 : Continuous (fun q : d.X × d.X => prepend a (d.lift q.2)) :=
    ((JointTopology.Homotopy.HCover.action (b := d.b)).2.2.2 a).comp
      (d.lift.continuous.comp continuous_snd)
  have h2 : Continuous (fun q : d.X × d.X => d.lift q.1) := d.lift.continuous.comp continuous_fst
  have hU' : U ∈ 𝓝 (prepend a (d.lift p.2)) := ha.symm ▸ hU
  filter_upwards [h1.continuousAt.preimage_mem_nhds hU',h2.continuousAt.preimage_mem_nhds hU]
    with q hq hr eq
  exact h hq hr ((d.covers q.2).trans (eq.symm.trans (d.covers q.1).symm))


theorem commonLabel {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (c : T → d.X × d.X) (hc : Continuous c) (he : ∀ t, d.f (c t).1 = d.f (c t).2)
    (s t : T) :
    ∃ a : Pi1 d.M d.b, prepend a (d.lift (c s).2) = d.lift (c s).1 ∧
      prepend a (d.lift (c t).2) = d.lift (c t).1 := by
  have aux (x : T) : ∃! a : Pi1 d.M d.b, prepend a (d.lift (c x).2) = d.lift (c x).1 := by
    apply JointTopology.Homotopy.HCover.simplyTransitive
    change down (d.lift _) = down (d.lift _)
    rw [d.covers,d.covers,he]
  choose a ha using fun x => (aux x).exists
  have loc : IsLocallyConstant a := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(hc.tendsto x).eventually (localLabel d _ _ (ha x))] with y hy
    exact (aux y).unique (ha y) (hy (he y))
  exact ⟨a s,ha s,by rw [loc.apply_eq_of_preconnectedSpace s t]; exact ha t⟩

abbrev Mark := (d.P × d.P) ⊕ d.X
def mark : Mark d → Pair d.X :=
  Sum.elim (fun p => pair (d.j.incl p.1,d.j.incl p.2)) (fun x => pair (x,x))

variable {d} {r : Finset (d.P × d.P)} {a : d.P × d.P → Pi1 d.M d.b}

theorem marking (fin : (drops d).Finite) (hr : Represents d r a) :
    BijOn (mark d) (↑(r.disjSum fin.toFinset)) (terminals d) := by
  have inj := d.j.embedding.2.injective
  have ne (p) (hp : p ∈ r) : d.j.incl p.1 ≠ d.j.incl p.2 :=
    fun e => (hr.1 p hp).1.1 (inj e)
  constructor
  · rintro (p|x) h
    · exact Or.inr ⟨p,(hr.1 p (by simpa using h)).1,rfl⟩
    · exact Or.inl ⟨x,by simpa using h,rfl⟩
  constructor
  · rintro (p|x) hp (q|y) hq eq <;>
      simp only [mark,Sum.elim_inl,Sum.elim_inr,same,Prod.ext_iff,
        Prod.fst_swap,Prod.snd_swap,inj.eq_iff] at eq <;> simp at hp hq
    · rcases eq with h|h
      · exact congrArg Sum.inl (Prod.ext h.1 h.2)
      · exact ((hr.2 p (hr.1 p hp).1).mp hp
          ((show p.swap = q from Prod.ext h.2 h.1).symm ▸ hq)).elim
    · exact (ne p hp (eq.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))).elim
    · exact (ne q hq (eq.elim (fun h => h.1.symm.trans h.2) (fun h => h.2.symm.trans h.1))).elim
    · exact congrArg Sum.inr (eq.elim And.left And.left)
  · rintro _ (⟨x,hx,rfl⟩|⟨p,hp,rfl⟩)
    · exact ⟨Sum.inr x,by simp [hx],rfl⟩
    by_cases h : p ∈ r
    · exact ⟨Sum.inl p,by simp [h],rfl⟩
    have hs := not_not.mp (mt (hr.2 p hp).mpr h)
    exact ⟨Sum.inl p.swap,by simp [hs],same.mpr (.inr rfl)⟩

def contribution (d : Data) (a : d.P × d.P → Pi1 d.M d.b) : Mark d → Count d :=
  Sum.elim (fun p => term d (a p) (weight d p)) (fun _ => term d 1 1)

def signedEnd (d : Data) (u : d.X × d.X) (n : ℤ) : Prop :=
  (n = 1 ∨ n = -1) ∧ (u.1 = u.2 ∨
    ∃ p ∈ ends d, (d.j.incl p.1,d.j.incl p.2) = u ∧ weight d p = n)

theorem signedValue (rev : reversal) (hd : Generic d)
    (fin : (drops d).Finite) (hr : Represents d r a)
    {m : Mark d} (hm : m ∈ r.disjSum fin.toFinset)
    {u : d.X × d.X} (hu : mark d m = pair u)
    {n : ℤ} (hs : signedEnd d u n)
    {g : Pi1 d.M d.b} (hg : prepend g (d.lift u.2) = d.lift u.1) :
    contribution d a m = term d g n := by
  have unique {b : Pi1 d.M d.b} (hb : prepend b (d.lift u.2) = d.lift u.1) : g = b :=
    (JointTopology.Homotopy.HCover.simplyTransitive (d.lift u.2) (d.lift u.1)
      (by have h := congrArg (@down d.M d.b) hg; exact h)).unique hg hb
  have inj := d.j.embedding.2.injective
  cases m with
  | inr x =>
    have h : u = (x,x) := by
      rcases same.mp hu.symm with h|h <;> exact h
    have e : u.1 = u.2 := by rw [h]
    have eg := unique (b := 1) (by rw [e]; exact JointTopology.Homotopy.HCover.prepend_one _)
    rw [eg]
    rcases hs.1 with rfl|rfl
    · rfl
    · simpa only [inv_one,contribution,Sum.elim_inr] using (reverseTerm d 1 1).symm
  | inl p =>
    have hp : p ∈ r := by simpa using hm
    obtain ⟨he,hl⟩ := hr.1 p hp
    have ord (q : d.P × d.P) (hq : q ∈ ends d)
        (eq : u = (d.j.incl q.1,d.j.incl q.2)) : weight d q = n := by
      rcases hs.2 with h|⟨k,_,hk,hn⟩
      · rw [eq] at h
        exact (hq.1 (inj h)).elim
      · have e := hk.trans eq
        have h : k = q := Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
        exact h ▸ hn
    change term d (a p) (weight d p) = _
    rcases same.mp hu.symm with h|h
    · rw [unique (b := a p) (by rw [h]; exact hl),ord p he h]
    · obtain ⟨hl',_,hv⟩ := rev d hd p he _ hl
      rw [unique (b := (a p)⁻¹) (by rw [h]; exact hl'),← ord p.swap ⟨he.1.symm,he.2.symm⟩ h]
      exact hv.symm

section UnitArcs
open scoped unitInterval

/-- A continuous path in the unordered trace has a continuous ordering.
Even at the diagonal, consecutive local lifts can be matched by a swap. -/
theorem orderPath (chart : ∀ z ∈ trace d, Chart d z)
    (c : I → Pair d.X) (hc : Continuous c) (hm : ∀ t, c t ∈ trace d) :
    ∃ b : I → d.X × d.X, Continuous b ∧ ∀ t, pair (b t) = c t := by
  have localOrder (t : I) : ∃ V : Set I, IsOpen V ∧ t ∈ V ∧
      ∃ b : I → d.X × d.X, ContinuousOn b V ∧ ∀ s ∈ V, pair (b s) = c s := by
    obtain ⟨a,_,U,_,ha,emb,hn,_⟩ := chart _ (hm t)
    obtain ⟨W,hW,op,sub⟩ := mem_nhdsWithin.mp hn
    let V := c ⁻¹' W
    have aux (s) (hs : s ∈ V) : ∃ u : U, pair (a u) = c s := by
      obtain ⟨x,hx,e⟩ := sub (show c s ∈ W ∩ trace d from ⟨hs,hm s⟩)
      exact ⟨⟨x,hx⟩,e⟩
    let : Nonempty U := (aux t op).nonempty
    choose! f hf using fun s hs => aux s hs
    have cf : ContinuousOn f V := emb.isInducing.continuousOn_iff.mpr
      (hc.continuousOn.congr fun s hs => hf s hs)
    exact ⟨V,hW.preimage hc,op,fun s => a (f s),ha.domRestrict.comp_continuousOn cf,hf⟩
  choose V op hV b cb hb using localOrder
  obtain ⟨t,ht,mono,⟨N,hN⟩,cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op (fun s _ => mem_iUnion.mpr ⟨s,hV s⟩)
  suffices ∀ n, ∃ f : I → d.X × d.X, ContinuousOn f (Icc 0 (t n)) ∧
      ∀ s ∈ Icc 0 (t n), pair (f s) = c s by
    obtain ⟨f,cf,hf⟩ := this N
    rw [hN _ le_rfl] at cf hf
    exact ⟨f,continuousOn_univ.mp (cf.mono fun _ _ => ⟨bot_le,le_top⟩),
      fun s => hf s ⟨bot_le,le_top⟩⟩
  intro n
  induction n with
  | zero =>
    rw [ht,Icc_self]
    exact ⟨b 0,(cb 0).mono (singleton_subset_iff.mpr (hV 0)),
      fun s hs => hb 0 s (singleton_subset_iff.mpr (hV 0) hs)⟩
  | succ n ih =>
    obtain ⟨f,cf,hf⟩ := ih
    obtain ⟨x,hx⟩ := cover n
    have e := (hf (t n) ⟨bot_le,le_rfl⟩).trans
      (hb x _ (hx ⟨le_rfl,mono n.le_succ⟩)).symm
    have link : ∃ g : I → d.X × d.X, ContinuousOn g (V x) ∧
        (∀ s ∈ V x, pair (g s) = c s) ∧ f (t n) = g (t n) := by
      rcases same.mp e with h|h
      · exact ⟨b x,cb x,hb x,h⟩
      · exact ⟨Prod.swap ∘ b x,continuous_swap.comp_continuousOn (cb x),
          fun s hs => (same.mpr (.inr rfl)).trans (hb x s hs),h⟩
    obtain ⟨g,cg,hg,hfg⟩ := link
    refine ⟨fun s => if s ≤ t n then f s else g s,
      .if (fun s hs => ?_) (cf.mono fun s h => ?_) (cg.mono fun s h => ?_),fun s hs => ?_⟩
    · cases frontier_Iic_subset _ hs.2
      exact hfg
    · rw [closure_le_eq continuous_id' continuous_const] at h
      exact ⟨h.1.1,h.2⟩
    · simp only [not_le] at h
      exact hx ⟨closure_lt_subset_le continuous_const continuous_subtype_val h.2,h.1.2⟩
    · dsimp only; split_ifs with h
      · exact hf s ⟨hs.1,h⟩
      · exact hg s (hx ⟨le_of_not_ge h,hs.2⟩)

theorem traceEquality (comp : compactification) (hd : Generic d)
    {u : d.X × d.X} (hu : pair u ∈ trace d) : d.f u.1 = d.f u.2 := by
  rw [(comp d hd).2.2.2.1] at hu
  rcases hu with ⟨v,hv,e⟩|⟨x,_,e⟩
  · rcases same.mp e.symm with h|h
    · rw [h]; exact hv.2
    · rw [h]; exact hv.2.symm
  · rcases same.mp e.symm with h|h <;> simp [h]

/-- The geometric information needed for a component meeting a terminal. -/
structure Segment (d : Data) (z : Pair d.X) where
  c : I → Pair d.X
  emb : Topology.IsEmbedding c
  start : c 0 = z
  stop : c 1 ∈ terminals d
  component : range c = connectedComponentIn (trace d) z
  only : ∀ t, c t ∈ terminals d → t = 0 ∨ t = 1

def OrientedEnds (d : Data) : Prop :=
  ∀ z ∈ terminals d, ∀ (s : Segment d z) (b : I → d.X × d.X),
    Continuous b → (∀ t, pair (b t) = s.c t) →
    ∃ n, signedEnd d (b 0) n ∧ signedEnd d (b 1) (-n)

theorem ofSegments
    (segments : compactification → ∀ d : Data, Generic d → ∀ z ∈ terminals d, Nonempty (Segment d z))
    (orient : compactification → ∀ d : Data, Generic d → OrientedEnds d) :
    DoubleTraceIntervalsSpec.intervals := by
  intro comp rev d hd fin r a hr
  let S := r.disjSum fin.toFinset
  let C := fun m => connectedComponentIn (trace d) (mark d m)
  have bij := marking fin hr
  have step (m) (hm : m ∈ S) : ∃ k ∈ S, k ≠ m ∧ C m = C k ∧
      contribution d a k = -contribution d a m ∧
      ∀ j ∈ S, C j = C m → j = m ∨ j = k := by
    have hz := bij.mapsTo hm
    obtain ⟨s⟩ := segments comp d hd _ hz
    obtain ⟨k,hk,ek⟩ := bij.surjOn s.stop
    have mem (t) : s.c t ∈ C m := by unfold C; rw [← s.component]; exact mem_range_self t
    have sub (t) : s.c t ∈ trace d := connectedComponentIn_subset _ _ (mem t)
    refine ⟨k,hk,fun e => one_ne_zero (s.emb.injective
      (ek.symm.trans ((congrArg (mark d) e).trans s.start.symm))),
      connectedComponentIn_eq (ek.symm ▸ mem 1),?_,?_⟩
    · obtain ⟨b,cb,hb⟩ := orderPath (comp d hd).2.2.2.2 s.c s.emb.continuous sub
      obtain ⟨n,h0,h1⟩ := orient comp d hd _ hz s b cb hb
      obtain ⟨g,hg,hg'⟩ := commonLabel d b cb (fun t =>
        traceEquality comp hd (by rw [hb]; exact sub t)) 0 1
      rw [signedValue rev hd fin hr hk (ek.trans (hb 1).symm) h1 hg',
        signedValue rev hd fin hr hm (s.start.symm.trans (hb 0).symm) h0 hg]
      simp only [term,MonoidAlgebra.single_neg,map_neg]
    · intro j hj hC
      have non : (C j).Nonempty := hC.symm ▸ (show (C m).Nonempty from ⟨_,mem 0⟩)
      have hjc : mark d j ∈ C j := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp non)
      rw [hC] at hjc
      obtain ⟨t,ht⟩ := (show mark d j ∈ range s.c by rw [s.component]; exact hjc)
      rcases s.only t (ht.symm ▸ bij.mapsTo hj) with rfl|rfl
      · exact .inl (bij.injOn hj hm (ht.symm.trans s.start))
      · exact .inr (bij.injOn hj hk (ht.symm.trans ek.symm))
  choose! τ ht using step
  refine ⟨τ,fun m hm => ?_⟩
  obtain ⟨hk,ne,e,w,uniq⟩ := ht m hm
  obtain ⟨hl,nl,el,_⟩ := ht _ hk
  exact ⟨hk,(uniq _ hl (e.trans el).symm).resolve_right nl,ne,w⟩


def face (d : Data) (p : d.P × d.P) : d.X × d.X :=
  (d.j.incl p.1,d.j.incl p.2)

theorem terminalCases {u : d.X × d.X} (hu : pair u ∈ terminals d) :
    u.1 = u.2 ∨ ∃ p ∈ ends d, face d p = u := by
  rcases hu with ⟨x,_,e⟩|⟨p,hp,e⟩
  · left
    rcases same.mp e.symm with h|h <;> simp [h]
  · right
    rcases same.mp e.symm with h|h
    · exact ⟨p,hp,h.symm⟩
    · exact ⟨p.swap,⟨hp.1.symm,hp.2.symm⟩,h.symm⟩

theorem weightUnit (p : d.P × d.P) : weight d p = 1 ∨ weight d p = -1 := by
  unfold weight chartSign IntersectionSpec.sign
  split_ifs <;> norm_num

/-- Only intervals between two marked boundary doubles require a sign comparison. -/
def FaceComparison (d : Data) : Prop :=
  ∀ z ∈ terminals d, ∀ (s : Segment d z) (b : I → d.X × d.X),
    Continuous b → (∀ t, pair (b t) = s.c t) →
    ∀ p ∈ ends d, ∀ q ∈ ends d, face d p = b 0 → face d q = b 1 →
      weight d q = -weight d p

theorem orientOfFaceComparison (h : FaceComparison d) : OrientedEnds d := by
  intro z hz s b cb hb
  have h0 : pair (b 0) ∈ terminals d := by rw [hb,s.start]; exact hz
  have h1 : pair (b 1) ∈ terminals d := by rw [hb]; exact s.stop
  have negUnit (p : d.P × d.P) : -weight d p = 1 ∨ -weight d p = -1 := by
    rcases weightUnit (d := d) p with e|e <;> simp [e]
  rcases terminalCases h0 with e|⟨p,hp,ep⟩
  · rcases terminalCases h1 with f|⟨q,hq,eq⟩
    · exact ⟨1,⟨.inl rfl,.inl e⟩,⟨.inr rfl,.inl f⟩⟩
    · refine ⟨-weight d q,⟨negUnit q,.inl e⟩,?_⟩
      rw [neg_neg]
      exact ⟨weightUnit q,.inr ⟨q,hq,eq,rfl⟩⟩
  · refine ⟨weight d p,⟨weightUnit p,.inr ⟨p,hp,ep,rfl⟩⟩,negUnit p,?_⟩
    rcases terminalCases h1 with f|⟨q,hq,eq⟩
    · exact .inl f
    · exact .inr ⟨q,hq,eq,h z hz s b cb hb p hp q hq ep eq⟩

/-- Sign comparison restricted to an injective ordered path in the regular locus. -/
def RegularComparison (d : Data) : Prop :=
  ∀ b : I → d.X × d.X, Continuous b → Function.Injective b →
    (∀ t, b t ∈ doubles d) →
    ∀ p ∈ ends d, ∀ q ∈ ends d, face d p = b 0 → face d q = b 1 →
      weight d q = -weight d p

theorem faceOfRegular (comp : compactification) (hd : Generic d)
    (h : RegularComparison d) : FaceComparison d := by
  intro z _ s b cb hb p hp q hq ep eq
  have inj : Function.Injective b := by
    intro u v e
    exact s.emb.injective ((hb u).symm.trans ((congrArg pair e).trans (hb v)))
  refine h b cb inj (fun t => ?_) p hp q hq ep eq
  have mem : pair (b t) ∈ trace d := by
    rw [hb]
    apply connectedComponentIn_subset _ z
    rw [← s.component]
    exact mem_range_self t
  refine ⟨?_,traceEquality comp hd mem⟩
  intro e
  have terminal : s.c t ∈ terminals d := by
    rw [← hb]
    rw [(comp d hd).2.2.2.1] at mem
    rcases mem with ⟨u,hu,eu⟩|hdiag
    · rcases same.mp eu.symm with et|et
      · rw [et] at e
        exact (hu.1 e).elim
      · rw [et] at e
        exact (hu.1 e.symm).elim
    · exact Or.inl hdiag
  rcases s.only t terminal with rfl|rfl
  · rw [← ep] at e
    exact hp.1 (d.j.embedding.2.injective e)
  · rw [← eq] at e
    exact hq.1 (d.j.embedding.2.injective e)


section Arcs
variable {Y : Type} [TopologicalSpace Y] {x y z : Y}

theorem joinSimple (p : Path x y) (q : Path y z)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hd : ∀ t : I, 0 < t → q t ∉ range p) :
    Function.Injective (p.trans q) ∧ range (p.trans q) = range p ∪ range q := by
  constructor
  · intro a b e
    rw [Path.trans_apply,Path.trans_apply] at e
    split_ifs at e with ha hb hb
    · have h := congrArg (fun t : I => (t : ℝ)) (hp e)
      exact Subtype.ext (by dsimp at h; linarith)
    · exact (hd _ (show (0 : ℝ) < 2 * (b : ℝ) - 1 by linarith) ⟨_,e⟩).elim
    · exact (hd _ (show (0 : ℝ) < 2 * (a : ℝ) - 1 by linarith) ⟨_,e.symm⟩).elim
    · have h := congrArg (fun t : I => (t : ℝ)) (hq e)
      exact Subtype.ext (by dsimp at h; linarith)
  ext w
  constructor
  · rintro ⟨t,rfl⟩
    rw [Path.trans_apply]
    split
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
    · have ht := t.property
      refine ⟨⟨t / (2:ℝ),by constructor <;> linarith [ht.1,ht.2]⟩,?_⟩
      rw [Path.trans_apply,dite_eq_left (by dsimp; linarith [ht.2])]
      exact congrArg p (Subtype.ext (by dsimp; ring))
    · rcases eq_or_lt_of_le (show (0 : I) ≤ t from bot_le) with h|h
      · rw [← h,q.source]
        refine ⟨⟨1/2,by constructor <;> norm_num⟩,?_⟩
        rw [Path.trans_apply,dite_eq_left (by simp)]
        exact (congrArg p (show (⟨_,_⟩ : I) = 1 from Subtype.ext (by norm_num))).trans p.target
      · have ht : (0 : ℝ) < t := h
        refine ⟨⟨((t : ℝ)+1)/2,by constructor <;> linarith [t.property.2]⟩,?_⟩
        rw [Path.trans_apply,dite_eq_right (by dsimp; linarith)]
        exact congrArg q (Subtype.ext (by dsimp; ring))

/-- An arc that starts at a terminal fills its component as soon as
it is a relative neighborhood of each of its points. -/
theorem fills [T2Space Y] {T : Set Y} (p : I → Y) (hp : Continuous p)
    (hsub : range p ⊆ T) (hn : ∀ w ∈ range p, range p ∈ 𝓝[T] w) :
    range p = connectedComponentIn T (p 0) := by
  refine Subset.antisymm ((isPreconnected_range hp).subset_connectedComponentIn
    (mem_range_self _) hsub) ?_
  let U := interior (range p ∪ Tᶜ)
  have hU (w) (hw : w ∈ range p) : w ∈ U := by
    obtain ⟨V,hv,op,h⟩ := mem_nhdsWithin.mp (hn _ hw)
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (hv.mem_nhds op)
      (fun u hu => or_iff_not_imp_right.mpr fun h' => h ⟨hu,not_not.mp h'⟩))
  intro w hw
  by_contra h
  have conn : IsPreconnected (connectedComponentIn T (p 0)) := isPreconnected_connectedComponentIn
  obtain ⟨u,hu,hu1,hu2⟩ := conn U (range p)ᶜ isOpen_interior
    (isCompact_range hp).isClosed.isOpen_compl
    (fun v _ => or_iff_not_imp_right.mpr fun h' => hU v (not_not.mp h'))
    ⟨p 0,mem_connectedComponentIn (hsub (mem_range_self _)),hU _ (mem_range_self _)⟩
    ⟨w,hw,h⟩
  exact (interior_subset hu1).elim hu2 (fun he => he (connectedComponentIn_subset _ _ hu))

/-- The finite cut set bounds the number of strict extensions. -/
theorem maximalArc {T : Set Y} (F : Finset Y)
    (start : ∃ y, ∃ p : Path x y, Function.Injective p ∧ range p ⊆ T) :
    ∃ y, ∃ p : Path x y, Function.Injective p ∧ range p ⊆ T ∧
      ∀ z ∈ F, ∀ q : Path y z, Function.Injective q → range q ⊆ T →
        ¬ (∀ t : I, 0 < t → q t ∉ range p) := by
  let A : Finset (Finset Y) := F.powerset.filter fun (K : Finset Y) =>
    ∃ y, ∃ p : Path x y, Function.Injective p ∧ range p ⊆ T ∧ (↑K : Set Y) ⊆ range p
  have an : A.Nonempty := by
    obtain ⟨y,p,hp,ht⟩ := start
    exact ⟨∅,Finset.mem_filter.mpr ⟨by simp, y,p,hp,ht,by simp⟩⟩
  obtain ⟨K,hK,maxi⟩ := Finset.exists_max_image A Finset.card an
  obtain ⟨sub,y,p,hp,ht,hk⟩ := Finset.mem_filter.mp hK
  refine ⟨y,p,hp,ht,?_⟩
  intro z hz q hq hs hd
  obtain ⟨inj,ran⟩ := joinSimple p q hp hq hd
  have nz : z ∉ K := fun h => hd 1 zero_lt_one (q.target.symm ▸ hk h)
  have big : insert z K ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hz (Finset.mem_powerset.mp sub)),z,p.trans q,inj,?_,?_⟩
    · rw [ran]
      exact union_subset ht hs
    · rw [ran,Finset.coe_insert]
      exact insert_subset (Or.inr ⟨1,q.target⟩) (hk.trans subset_union_left)
  have e := maxi _ big
  rw [Finset.card_insert_of_notMem nz] at e
  exact Nat.not_succ_le_self _ e

/-- An outgoing arm cannot re-enter the arc. Away from the join the
arc is relatively open, and compactness makes it closed. -/
theorem noReturn [T2Space Y] {T : Set Y} (p : Path x y) (q : Path y z)
    (hn : ∀ w ∈ range p, w ≠ y → range p ∈ 𝓝[T] w)
    (hq : Function.Injective q) (hs : range q ⊆ T)
    (ha : ∃ t : I, 0 < t ∧ q t ∉ range p) :
    ∀ t : I, 0 < t → q t ∉ range p := by
  let U := interior (range p ∪ Tᶜ)
  have aux (t : I) (ht : 0 < t) (h : q t ∈ range p) : q t ∈ U := by
    have ne : q t ≠ y := fun e => ht.ne' (hq (e.trans q.source.symm))
    obtain ⟨V,hv,op,sub⟩ := mem_nhdsWithin.mp (hn _ h ne)
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (hv.mem_nhds op)
      (fun u hu => or_iff_not_imp_right.mpr fun h' => sub ⟨hu,not_not.mp h'⟩))
  obtain ⟨a,ha,na⟩ := ha
  intro t ht h
  have conn : IsPreconnected (q '' Ioi (0 : I)) :=
    isPreconnected_Ioi.image _ q.continuous.continuousOn
  obtain ⟨w,⟨b,_,rfl⟩,hu,hc⟩ := conn U (range p)ᶜ isOpen_interior
    (isCompact_range p.continuous).isClosed.isOpen_compl
    (by rintro _ ⟨u,hu,rfl⟩; exact or_iff_not_imp_right.mpr fun h' => aux u hu (not_not.mp h'))
    ⟨q t,⟨t,ht,rfl⟩,aux t ht h⟩ ⟨q a,⟨a,ha,rfl⟩,na⟩
  exact (interior_subset hu).elim hc (fun he => he (hs (mem_range_self _)))

end Arcs

open private quotientOpen from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular

/-- Local conditions for the finite extension argument. The last condition
asks only for one point outside the previous arc on an outgoing arm. -/
theorem segmentOfLocal {x : Pair d.X} (F : Finset (Pair d.X))
    (start : ∃ y, ∃ p : Path x y, Function.Injective p ∧ range p ⊆ trace d)
    (localArc : ∀ y, ∀ p : Path x y, Function.Injective p → range p ⊆ trace d →
      (∀ t, p t ∈ terminals d → t = 0 ∨ t = 1) ∧
      (∀ w ∈ range p, w ≠ y → range p ∈ 𝓝[trace d] w) ∧
      (y ∈ terminals d → range p ∈ 𝓝[trace d] y) ∧
      (y ∉ terminals d → ∃ z ∈ F, ∃ q : Path y z, Function.Injective q ∧
        range q ⊆ trace d ∧ ∃ t : I, 0 < t ∧ q t ∉ range p)) :
    Nonempty (Segment d x) := by
  let : T2Space (Pair d.X) := by
    apply (t2Space_iff_of_isOpenQuotientMap quotientOpen).mpr
    simp only [same, ofPred_or]
    exact (isClosed_eq continuous_fst continuous_snd).union
      (isClosed_eq continuous_fst (continuous_swap.comp continuous_snd))
  obtain ⟨y,p,hi,ht,hm⟩ := maximalArc F start
  obtain ⟨only,hn,he,extend⟩ := localArc y p hi ht
  have hy : y ∈ terminals d := by
    by_contra h
    obtain ⟨z,hz,q,hq,hs,ha⟩ := extend h
    exact hm z hz q hq hs (noReturn p q hn hq hs ha)
  refine ⟨p,(p.continuous.isClosedEmbedding hi).isEmbedding,p.source,
    p.target.symm ▸ hy,?_,only⟩
  have hr := fills p p.continuous ht (fun w hw => by
    by_cases h : w = y
    · rw [h]; exact he hy
    · exact hn w hw h)
  rwa [p.source] at hr

section LocalArcs

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  {T : Set Y} {p q : I → Y} {t u : I}

private theorem arcOverlap (hp : Continuous p) (ip : Function.Injective p)
    (hq : Continuous q) (iq : Function.Injective q)
    (ps : range p ⊆ T) (eq : p t = q u) (hn : range q ∈ 𝓝[T] (p t)) :
    (0 < t → t < 1 → 0 < u ∧ u < 1 ∧ range p ∈ 𝓝[T] (p t)) ∧
    (u = 0 → range p ∈ 𝓝[T] (p t)) := by
  let g := Function.invFun q ∘ p
  have near : p ⁻¹' range q ∈ 𝓝 t :=
    (hp.continuousWithinAt (s := univ) |>.tendsto_nhdsWithin
      (show MapsTo p univ T from fun a _ => ps (mem_range_self _)) |>.eventually
      (show ∀ᶠ x in 𝓝[T] (p t), x ∈ range q from hn)) |>.filter_mono
        (by rw [nhdsWithin_univ])
  obtain ⟨a,b,ht,hab,sub⟩ := exists_Icc_mem_subset_of_mem_nhds near
  have eg (s) (hs : s ∈ Icc a b) : q (g s) = p s :=
    Function.invFun_eq (sub hs)
  have gt : g t = u := iq ((eg t ht).trans eq)
  have cg : ContinuousOn g (Icc a b) :=
    (hq.isClosedEmbedding iq).isEmbedding.isInducing.continuousOn_iff.mpr
      (hp.continuousOn.congr fun s hs => eg s hs)
  have ig : InjOn g (Icc a b) := fun x hx y hy e =>
    ip ((eg x hx).symm.trans ((congrArg q e).trans (eg y hy)))
  have liftN (h : g '' Icc a b ∈ 𝓝 u) : range p ∈ 𝓝[T] (p t) := by
    have h' := (hq.isClosedEmbedding iq).isEmbedding.isInducing.image_mem_nhdsWithin h
    rw [← eq] at h'
    apply nhdsWithin_le_of_mem hn
    apply mem_of_superset h'
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨s,(eg s hs).symm⟩
  have left (h : 0 < t) : a < t := by
    letI := nhdsLT_neBot_of_exists_lt ⟨0,h⟩
    obtain ⟨s,hs,hs'⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds hab) (self_mem_nhdsWithin (s := Iio t)))
    exact hs.1.trans_lt hs'
  have right (h : t < 1) : t < b := by
    letI := nhdsGT_neBot_of_exists_gt ⟨1,h⟩
    obtain ⟨s,hs,hs'⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds hab) (self_mem_nhdsWithin (s := Ioi t)))
    exact lt_of_lt_of_le hs' hs.2
  have ab := ht.1.trans ht.2
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  constructor
  · intro h0 h1
    have bounds : ∃ l r, l < u ∧ u < r ∧ Icc l r ⊆ g '' Icc a b := by
      rw [← gt]
      rcases cg.strictMonoOn_of_injOn_Icc' ab ig with h|h
      · exact ⟨_,_,h ha ht (left h0),h ht hb (right h1),intermediate_value_Icc ab cg⟩
      · exact ⟨_,_,h ht hb (right h1),h ha ht (left h0),intermediate_value_Icc' ab cg⟩
    obtain ⟨l,r,hl,hr,sub'⟩ := bounds
    exact ⟨lt_of_le_of_lt bot_le hl,lt_of_lt_of_le hr le_top,
      liftN (mem_of_superset (Icc_mem_nhds hl hr) sub')⟩
  · intro hu
    have other : ∃ s ∈ Icc a b, s ≠ t := by
      rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e|e
      · exact ⟨b,hb,(right (e ▸ zero_lt_one)).ne'⟩
      · exact ⟨a,ha,(left e).ne⟩
    obtain ⟨s,hs,ne⟩ := other
    have hpos : u < g s := lt_of_le_of_ne (hu.symm ▸ (show 0 ≤ g s from bot_le))
      (fun e => ne (ig hs ht (e.symm.trans gt.symm)))
    apply liftN
    apply mem_of_superset (Iio_mem_nhds hpos)
    intro w hw
    exact (isPreconnected_Icc.image g cg).ordConnected.out
      (mem_image_of_mem g ht) (mem_image_of_mem g hs)
      ⟨by rw [gt,hu]; exact bot_le,le_of_lt hw⟩

private theorem outgoing (hp : Continuous p) (ip : Function.Injective p)
    (hq : Continuous q) (iq : Function.Injective q)
    (qs : range q ⊆ T) (eq : p 1 = q u) (hu : 0 < u) (hu' : u < 1) :
    ∃ z ∈ ({q 0,q 1} : Finset Y), ∃ r : Path (p 1) z, Function.Injective r ∧
      range r ⊆ T ∧ ∃ t : I, 0 < t ∧ r t ∉ range p := by
  have outside : ¬ range q ⊆ range p := by
    intro h
    have hh := (arcOverlap hq iq hp ip h eq.symm self_mem_nhdsWithin).1 hu hu'
    exact lt_irrefl _ hh.2.1
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := Set.not_subset.mp outside
  have dir : ∃ v : I, (v = 0 ∨ v = 1) ∧ u ≠ v ∧ w ∈ uIcc u v := by
    rcases le_total w u with e|e
    · exact ⟨0,.inl rfl,hu.ne',by rw [uIcc_of_ge hu.le]; exact ⟨bot_le,e⟩⟩
    · exact ⟨1,.inr rfl,hu'.ne,by rw [uIcc_of_le hu'.le]; exact ⟨e,le_top⟩⟩
  obtain ⟨v,hv,ne,mem⟩ := dir
  let Q : Path (q 0) (q 1) := ⟨⟨q,hq⟩,rfl,rfl⟩
  let r : Path (p 1) (q v) := (Q.subpath u v).cast eq rfl
  have ran : range r = q '' uIcc u v := Q.range_subpath u v
  refine ⟨q v,by rcases hv with rfl|rfl <;> simp,r,?_,?_,?_⟩
  · intro i j e
    have he : Icc.convexComb u v i = Icc.convexComb u v j := iq e
    have h := congrArg (fun a : I => (a : ℝ)) he
    simp only [Icc.coe_convexComb] at h
    have h' : ((i : ℝ) - j) * ((v : ℝ) - u) = 0 := by linarith
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right
      (fun e => ne (Subtype.ext (sub_eq_zero.mp e).symm))))
  · rw [ran]
    exact (image_subset_range _ _).trans qs
  · obtain ⟨t,ht⟩ := (show q w ∈ range r by rw [ran]; exact mem_image_of_mem _ mem)
    have n : r t ∉ range p := ht.symm ▸ hw
    exact ⟨t,lt_of_le_of_ne bot_le (fun h => n ⟨1,by rw [← h,r.source]⟩),n⟩

def ArcChart (T B : Set Y) (x : Y) : Prop :=
  ∃ q : I → Y, Continuous q ∧ Function.Injective q ∧ range q ⊆ T ∧
    range q ∈ 𝓝[T] x ∧ (x ∈ B → q 0 = x) ∧
      (x ∉ B → x ≠ q 0 ∧ x ≠ q 1)

private theorem cutPoints {B : Set Y} (hc : IsCompact T)
    (charts : ∀ x ∈ T, ArcChart T B x) :
    ∃ F : Finset Y, ∀ y ∈ T, y ∉ B →
      ∃ q : I → Y, Continuous q ∧ Function.Injective q ∧ range q ⊆ T ∧
        ({q 0,q 1} : Finset Y) ⊆ F ∧ ∃ u : I, 0 < u ∧ u < 1 ∧ y = q u := by
  choose q cq iq sq nq ez en using charts
  let K (x : T) : Finset Y := {q x x.2 0,q x x.2 1}
  let V (x) (hx : x ∈ T) := range (q x hx) ∩ ((↑(K ⟨x,hx⟩) : Set Y) \ B)ᶜ
  have nh (x) (hx : x ∈ T) : V x hx ∈ 𝓝[T] x := by
    refine inter_mem (nq x hx) (mem_nhdsWithin_of_mem_nhds
      (((K ⟨x,hx⟩).finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds ?_))
    rintro ⟨h,h'⟩
    simpa [K,(en x hx h').1,(en x hx h').2] using h
  obtain ⟨L,hL⟩ := hc.elim_nhdsWithin_subcover' V nh
  refine ⟨L.biUnion K,?_⟩
  intro y hy hn
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hL hy)
  obtain ⟨hx',⟨⟨t,ht⟩,he⟩⟩ := mem_iUnion.mp hx
  refine ⟨q x x.2,cq _ _,iq _ _,sq _ _,fun w hw =>
    Finset.mem_biUnion.mpr ⟨x,hx',hw⟩,t,?_,?_,ht.symm⟩
  · exact lt_of_le_of_ne bot_le (fun e => he ⟨by rw [← ht,← e]; simp [K],hn⟩)
  · exact lt_of_le_of_ne le_top (fun e => he ⟨by rw [← ht,e]; simp [K],hn⟩)

end LocalArcs

private theorem pairT2 (X : Type) [TopologicalSpace X] [T2Space X] : T2Space (Pair X) := by
  apply (t2Space_iff_of_isOpenQuotientMap quotientOpen).mpr
  simp only [same, ofPred_or]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (continuous_swap.comp continuous_snd))

theorem segmentOfArcCharts (hc : IsCompact (trace d))
    (charts : ∀ z ∈ trace d, ArcChart (trace d) (terminals d) z)
    {x : Pair d.X} (hx : x ∈ terminals d) (hs : x ∈ trace d) :
    Nonempty (Segment d x) := by
  let : T2Space (Pair d.X) := pairT2 _
  obtain ⟨F,hF⟩ := cutPoints hc charts
  apply segmentOfLocal F
  · obtain ⟨p,cp,ip,sp,_,hp,_⟩ := charts x hs
    exact ⟨p 1,⟨⟨p,cp⟩,hp hx,rfl⟩,ip,sp⟩
  intro y p ip sp
  have interiorArc (t : I) (h0 : 0 < t) (h1 : t < 1) :
      p t ∉ terminals d ∧ range p ∈ 𝓝[trace d] (p t) := by
    have ht := sp (mem_range_self t)
    obtain ⟨q,cq,iq,_,nq,eq,_⟩ := charts (p t) ht
    obtain ⟨u,hu⟩ := mem_of_mem_nhdsWithin ht nq
    obtain ⟨pos,_,nh⟩ := (arcOverlap p.continuous ip cq iq sp hu.symm nq).1 h0 h1
    exact ⟨fun h => pos.ne (iq ((eq h).trans hu.symm)),nh⟩
  have terminalArc (t : I) (h : p t ∈ terminals d) :
      range p ∈ 𝓝[trace d] (p t) := by
    obtain ⟨q,cq,iq,_,nq,eq,_⟩ := charts (p t) (sp (mem_range_self t))
    exact (arcOverlap p.continuous ip cq iq sp (eq h).symm nq).2 rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro t h
    by_contra! hn
    exact (interiorArc t (lt_of_le_of_ne bot_le hn.1.symm)
      (lt_of_le_of_ne le_top hn.2)).1 h
  · rintro _ ⟨t,rfl⟩ ne
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e|e
    · rw [← e]
      exact terminalArc 0 (by rw [p.source]; exact hx)
    exact (interiorArc t e (lt_of_le_of_ne le_top
      (fun h => ne (by rw [h,p.target])))).2
  · intro h
    have he := terminalArc 1 (by rw [p.target]; exact h)
    rwa [p.target] at he
  · intro h
    have hy : y ∈ trace d := sp ⟨1,p.target⟩
    obtain ⟨q,cq,iq,sq,hq,t,h0,h1,eq⟩ := hF y hy h
    obtain ⟨z,hz,r,hr⟩ := outgoing p.continuous ip cq iq sq (p.target.trans eq) h0 h1
    exact ⟨z,hq hz,r.cast p.target.symm rfl,hr⟩


private theorem intervalChart {Y : Type} [TopologicalSpace Y] {T B : Set Y}
    {c : ℝ → Y} {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b)
    (h0 : c 0 ∈ B ↔ a = 0)
    (hc : ContinuousOn c (Icc a b)) (hi : InjOn c (Icc a b))
    (hs : c '' Icc a b ⊆ T) (hn : c '' Icc a b ∈ 𝓝[T] (c 0)) :
    ArcChart T B (c 0) := by
  let g : I → ℝ := fun t => (1 - (t : ℝ)) * a + t * b
  have r : range g = Icc a b := by
    rw [← uIcc_of_le (ha.trans hb.le),← segment_eq_uIcc,segment_eq_image]
    ext y
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨t,t.property,rfl⟩
    · rintro ⟨t,ht,rfl⟩; exact ⟨⟨t,ht⟩,rfl⟩
  have mg (t) : g t ∈ Icc a b := r ▸ mem_range_self t
  have ig : Function.Injective g := by
    intro s t e
    unfold g at e
    have h : ((s : ℝ) - t) * (b - a) = 0 := by linarith
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
      (sub_ne_zero.mpr (ha.trans_lt hb).ne')))
  have eq : range (c ∘ g) = c '' Icc a b := by rw [range_comp,r]
  refine ⟨c ∘ g,hc.comp_continuous (by unfold g; fun_prop) mg,
    fun s t e => ig (hi (mg s) (mg t) e),by rw [eq]; exact hs,by rw [eq]; exact hn,?_,?_⟩
  · intro h
    simp [g,h0.mp h]
  · intro h
    have hz : (0 : ℝ) ∈ Icc a b := ⟨ha,hb.le⟩
    constructor
    · intro e
      exact h (h0.mpr (by simpa [g] using (hi hz (mg 0) e).symm))
    · intro e
      exact hb.ne (by simpa [g] using hi hz (mg 1) e)

theorem traceNhds {p : d.X × d.X} {K : Set (Pair d.X)}
    (hk : IsClosed K) (hn : ∀ᶠ q in 𝓝 p, q ∈ doubles d → pair q ∈ K) :
    K ∈ 𝓝[trace d] (pair p) := by
  obtain ⟨W,hw,ow,pw⟩ := mem_nhds_iff.mp hn
  have o := quotientOpen.isOpenMap W ow
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨_,o.mem_nhds (mem_image_of_mem _ pw),o.inter_closure.trans (closure_minimal ?_ hk)⟩
  rintro _ ⟨⟨q,hq,rfl⟩,⟨s,hs,eq⟩⟩
  apply hw hq
  rcases same.mp eq with rfl|rfl
  · exact hs
  · exact ⟨hs.1.symm,hs.2.symm⟩

open DoubleTraceRegularSpec

theorem regularArcChart (hd : Generic d) {p : d.X × d.X} (hp : p ∈ doubles d) :
    ArcChart (trace d) (terminals d) (pair p) := by
  let : T2Space (Pair d.X) := pairT2 _
  obtain ⟨a,γ,r,h0,hc,_,ha,he⟩ := DoubleTraceRegular.ordered d hd p hp
  obtain ⟨A,B,ho,hb,hx,hy,hdis⟩ := t2_separation hp.1
  have hz : (0 : ℝ) ∈ domain d p := by unfold domain; split <;> simp
  have ca := (ha.self_of_nhdsWithin hz).1
  have mem := ca.preimage_mem_nhdsWithin ((ho.prod hb).mem_nhds
    (show a 0 ∈ A ×ˢ B by rw [h0]; exact ⟨hx,hy⟩))
  obtain ⟨V,hV,op,hv⟩ := mem_nhdsWithin.mp (inter_mem ha mem)
  obtain ⟨l,b,hb0,hn,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (hV.mem_nhds op)
  have hlt := Icc_mem_nhds_iff.mp hn
  let k := if pair p ∈ terminals d then (0 : ℝ) else l
  have k0 : k ≤ 0 := by unfold k; split; exacts [le_rfl,hb0.1]
  have ks : Icc k b = Icc l b ∩ domain d p := by
    unfold k domain
    split
    · ext t
      simp only [mem_inter_iff,mem_Icc,mem_Ici]
      grind
    · simp
  have H (t) (ht : t ∈ Icc k b) := hv (show t ∈ V ∩ domain d p from
    ⟨sub ((ks ▸ ht : t ∈ Icc l b ∩ domain d p).1),(ks ▸ ht : t ∈ Icc l b ∩ domain d p).2⟩)
  have co : ContinuousOn a (Icc k b) := fun t ht =>
    (H t ht).1.1.mono (by rw [ks]; exact inter_subset_right)
  have cp := (show Continuous (@pair d.X) from continuous_quotient_mk').comp_continuousOn co
  have e : (pair ∘ a) 0 = pair p := by simp [h0]
  rw [← e]
  refine intervalChart k0 hlt.2 ?_ cp ?_ ?_ ?_
  rotate_left
  · intro t ht u hu eq
    rcases same.mp eq with h|h
    · exact ((H t ht).1.2.2.2.symm.trans ((congrArg r h).trans (H u hu).1.2.2.2))
    · exact (Set.disjoint_left.mp hdis (H t ht).2.1
        (show (a t).1 ∈ B by rw [h]; exact (H u hu).2.2)).elim
  · rintro _ ⟨t,ht,rfl⟩
    exact subset_closure ⟨_,(H t ht).1.2.2.1,rfl⟩
  · rw [e]
    apply traceNhds (isCompact_Icc.image_of_continuousOn cp).isClosed
    have hr : r p = 0 := by rw [← h0]; exact (ha.self_of_nhdsWithin hz).2.2.2
    filter_upwards [he,hc.preimage_mem_nhds (show Icc l b ∈ 𝓝 (r p) by rw [hr]; exact hn)]
      with q hq hq' hm
    exact ⟨r q,by rw [ks]; exact ⟨hq',(hq hm).1⟩,congrArg pair (hq hm).2⟩
  · rw [e]
    unfold k
    split <;> simp [*,hlt.1.ne]

/-- Only local uniqueness for fixed positive separation is needed.
Existence of a ray comes from the given compactification. -/
def Separation (d : Data) (x : d.X) : Prop :=
  ∃ V ∈ 𝓝 (x,x), ∃ h : d.X × d.X → ℝ,
    ContinuousOn h V ∧ h (x,x) = 0 ∧
    (∀ p ∈ V, p ∈ doubles d → 0 < h p) ∧
    ∀ p ∈ V, p ∈ doubles d → ∀ q ∈ V, q ∈ doubles d → h p = h q → pair p = pair q

theorem dropArcChart {x : d.X} (hx : x ∈ drops d)
    (chart : Chart d (pair (x,x))) (sep : Separation d x) :
    ArcChart (trace d) (terminals d) (pair (x,x)) := by
  let : T2Space (Pair d.X) := pairT2 _
  obtain ⟨V,hV,h,ch,h0,pos,unique⟩ := sep
  have ht : pair (x,x) ∈ terminals d := Or.inl ⟨x,hx,rfl⟩
  obtain ⟨a,eq,U,hu,ca,emb,_,sub,hd,_⟩ := chart
  have a0 : a 0 = (x,x) := by rcases same.mp eq with he|he <;> exact he
  simp only [ite_eq_left ht] at hu
  have hz : (0 : ℝ) ∈ U := mem_of_mem_nhdsWithin self_mem_Ici hu
  have near := (ca _ hz).preimage_mem_nhdsWithin (show V ∈ 𝓝 (a 0) by rwa [a0])
  obtain ⟨b,hb,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem hu (nhdsWithin_le_of_mem hu near))
  have inc : Icc 0 b ⊆ U := hs.trans inter_subset_left
  have mapV : MapsTo a (Icc 0 b) V := fun _ h' => (hs h').2
  have cp := (show Continuous (@pair d.X) from continuous_quotient_mk').comp_continuousOn
    (ca.mono inc)
  have e : (pair ∘ a) 0 = pair (x,x) := eq
  rw [← e]
  refine intervalChart (le_refl _) hb (by rw [e]; simp [ht]) cp ?_
    ((image_mono inc).trans sub) ?_
  · intro s h' t k' hst
    exact congrArg Subtype.val (show (⟨s,inc h'⟩ : U) = ⟨t,inc k'⟩ from emb.injective hst)
  rw [e]
  apply traceNhds (isCompact_Icc.image_of_continuousOn cp).isClosed
  have hp := pos (a b) (mapV (right_mem_Icc.mpr hb.le))
    (hd b (inc (right_mem_Icc.mpr hb.le)) hb.ne')
  have nh := (ch.continuousAt hV).preimage_mem_nhds
    (Iio_mem_nhds (show h (x,x) < h (a b) by rwa [h0]))
  filter_upwards [hV,nh] with p hv hlt hdp
  have hh := pos p hv hdp
  obtain ⟨t,ht',het⟩ := intermediate_value_Icc hb.le (ch.comp (ca.mono inc) mapV)
    (show h p ∈ Icc ((h ∘ a) 0) ((h ∘ a) b) from
      ⟨by simpa only [Function.comp_apply,a0,h0] using hh.le,le_of_lt hlt⟩)
  have ne : t ≠ 0 := by
    intro et
    rw [Function.comp_apply,et,a0,h0] at het
    exact hh.ne het
  exact ⟨t,ht',unique _ (mapV ht') (hd _ (inc ht') ne) _ hv hdp het⟩

theorem segmentsOfSeparation (comp : compactification) (hd : Generic d)
    (sep : ∀ x ∈ drops d, Separation d x)
    {z : Pair d.X} (hz : z ∈ terminals d) : Nonempty (Segment d z) := by
  obtain ⟨_,_,hc,eq,charts⟩ := comp d hd
  refine segmentOfArcCharts hc ?_ hz ?_
  · intro w hw
    have h := charts w hw
    rw [eq] at hw
    rcases hw with ⟨p,hp,rfl⟩|⟨x,hx,rfl⟩
    · exact regularArcChart hd hp
    · exact dropArcChart hx h (sep _ hx)
  · rw [eq]
    rcases hz with h|⟨p,hp,rfl⟩
    · exact Or.inr h
    exact Or.inl ⟨(d.j.incl p.1,d.j.incl p.2),
      ⟨fun e => hp.1 (d.j.embedding.2.injective e),by simp only [d.edge,hp.2]⟩,rfl⟩

theorem ofSeparationAndComparison
    (sep : ∀ d : Data, Generic d → ∀ x ∈ drops d, Separation d x)
    (signs : ∀ d : Data, Generic d → RegularComparison d) :
    DoubleTraceIntervalsSpec.intervals :=
  ofSegments (fun comp d hd _ hz => segmentsOfSeparation comp hd (sep d hd) hz)
    (fun comp d hd => orientOfFaceComparison (faceOfRegular comp hd (signs d hd)))


end UnitArcs
section Secants
variable {n m : ℕ} {A : E n → E m} {c v : E n} {l : E n →L[ℝ] ℝ}

private theorem secantExtension (v : E n)
    (ha : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ A z) :
    ∃ F : (E n × E n) × ℝ → E m, ContDiffAt ℝ ∞ F ((c,v),0) ∧
      (∀ x : E n × E n, F (x,0) = fderiv ℝ A x.1 x.2) ∧
      ∀ᶠ p in 𝓝 ((c,v),(0 : ℝ)), p.2 • F p =
        A (p.1.1 + p.2 • p.1.2) - A p.1.1 := by
  obtain ⟨U,sub,hu,hc⟩ := mem_nhds_iff.mp ha
  have hA : ContDiffOn ℝ ∞ A U := by
    intro z hz
    have h : ContDiffAt ℝ ∞ A z := sub hz
    exact h.contDiffWithinAt
  let S : ((E n × E n) × ℝ) × ℝ → E n := fun q =>
    q.1.1.1 + q.2 • (q.1.2 • q.1.1.2)
  have hs : ContDiff ℝ ∞ S := by unfold S; fun_prop
  let W := S ⁻¹' U
  have hw : IsOpen W := hu.preimage hs.continuous
  have incl : {((c,v),(0 : ℝ))} ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    rintro ⟨x,t⟩ ⟨rfl : x = _,_⟩
    simpa [W,S]
  obtain ⟨V,T,hV,_,hcV,ht,hvt⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hw incl
  have seg (p) (hp : p ∈ V) (t) (h : t ∈ Icc (0 : ℝ) 1) : S (p,t) ∈ U :=
    hvt ⟨hp,ht h⟩
  let K := fun q => fderiv ℝ A (S q) q.1.1.2
  have hk : ContDiffOn ℝ ∞ K W :=
    ((hA.fderiv_of_isOpen hu (by simp)).comp hs.contDiffOn
      (show MapsTo S W U from fun _ h => h)).clm_apply (by fun_prop)
  let F : (E n × E n) × ℝ → E m := fun p i => ∫ t in (0 : ℝ)..1, K (p,t) i
  have hF : ContDiffOn ℝ ∞ F V := by
    apply contDiffOn_pi.mpr
    intro i
    exact SmoothManifolds.Hadamard.contDiffOn_integral W hw (fun q => K q i)
      (contDiffOn_pi.mp hk i) V hV seg
  have hv := hV.mem_nhds (hcV (mem_singleton ((c,v),(0 : ℝ))))
  refine ⟨F,hF.contDiffAt hv,?_,?_⟩
  · intro x
    ext i
    simp [F,K,S]
  filter_upwards [hv] with p hp
  have hdc : ContinuousOn (fun t => K (p,t)) (Icc (0 : ℝ) 1) :=
    hk.continuousOn.comp (by fun_prop) (seg p hp)
  have hd (t) (ht' : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => A (S (p,t))) (p.2 • K (p,t)) t := by
    have h := ((hA.contDiffAt (hu.mem_nhds (seg p hp t ht'))).differentiableAt
      (by simp)).hasFDerivAt
    convert h.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const (p.2 • p.1.2)).const_add p.1.1) using 1 <;>
      simp [K,S,Function.comp_def]
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t h => hd t (by simpa [uIcc_of_le zero_le_one] using h))
    ((hdc.intervalIntegrable_of_Icc zero_le_one).smul p.2)
  simp only [S,one_smul,zero_smul,add_zero,intervalIntegral.integral_smul] at eq
  rw [← eq]
  congr 1
  ext i
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).intervalIntegral_comp_comm
    (hdc.intervalIntegrable_of_Icc zero_le_one)

private theorem localInjection {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : V → W} {x : V} (hg : ContDiffAt ℝ ∞ G x)
    (hi : Function.Injective (fderiv ℝ G x)) :
    ∃ S ∈ 𝓝 x, InjOn G S := by
  obtain ⟨L,hL⟩ := (fderiv ℝ G x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let B := L.toContinuousLinearMap
  have hc := B.contDiff.contDiffAt.comp x hg
  have e : B.comp (fderiv ℝ G x) = (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) := by
    ext u : 1
    exact DFunLike.congr_fun hL u
  have hd := B.hasFDerivAt.comp x (hg.differentiableAt (by simp)).hasFDerivAt
  rw [e] at hd
  have he := (hc.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
  exact ⟨_,he,fun u hu w hw h => (show _ = u from hu).symm.trans
    ((congrArg _ (congrArg B h)).trans hw)⟩

private theorem secantUnique
    (ha : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ A z)
    (test : ∀ u w, l w = 0 →
      fderiv ℝ A c w + fderiv ℝ (fderiv ℝ A) c u v = 0 → u = 0 ∧ w = 0) :
    ∃ S ∈ 𝓝 ((c,v),(0 : ℝ)), ∀ x w y z : E n, ∀ t : ℝ,
      ((x,w),t) ∈ S → ((y,z),t) ∈ S → t ≠ 0 → l w = 1 → l z = 1 →
      A (x + t • w) = A x → A (y + t • z) = A y → x = y ∧ w = z := by
  obtain ⟨F,hF,h0,he⟩ := secantExtension v ha
  let a := ((c,v),(0 : ℝ))
  let G : (E n × E n) × ℝ → E m × ℝ × ℝ := fun p => (F p,l p.1.2,p.2)
  have hg : ContDiffAt ℝ ∞ G a := hF.prodMk
    ((l.contDiff.contDiffAt.comp a contDiffAt_fst.snd).prodMk contDiffAt_snd)
  have dh : DifferentiableAt ℝ (fderiv ℝ A) c :=
    (ha.self_of_nhds.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have inj : Function.Injective (fderiv ℝ G a) := by
    apply (injective_iff_map_eq_zero (fderiv ℝ G a)).mpr
    rintro ⟨⟨u,w⟩,t⟩ h
    have hd := (hg.differentiableAt (by simp)).hasFDerivAt
    have ht := hd.snd.snd.fderiv
    change fderiv ℝ (@Prod.snd (E n × E n) ℝ) a = _ at ht
    rw [hasFDerivAt_snd.fderiv] at ht
    have e : t = 0 := by
      change ContinuousLinearMap.snd ℝ (E n × E n) ℝ ((u,w),t) = 0
      rw [ht]
      exact congrArg (fun q : E m × ℝ × ℝ => q.2.2) h
    subst t
    let i := ContinuousLinearMap.inl ℝ (E n × E n) ℝ
    have hr := hd.comp (c,v) i.hasFDerivAt
    let P : E n × E n → E m × ℝ × ℝ := fun x => (fderiv ℝ A x.1 x.2,l x.2,0)
    have eq : G ∘ i = P := by ext x : 1; exact Prod.ext (h0 x) rfl
    rw [eq] at hr
    have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (c,v))
    have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (c,v))
    have hh : HasFDerivAt (fun y : E n × E n => fderiv ℝ A y.1)
        ((fderiv ℝ (fderiv ℝ A) c).comp (ContinuousLinearMap.fst ℝ _ _)) (c,v) :=
      HasFDerivAt.comp (c,v) (g := fderiv ℝ A) (f := Prod.fst) dh.hasFDerivAt hf
    have hp := (hh.clm_apply hs).prodMk ((l.hasFDerivAt.comp (c,v) hs).prodMk
        (hasFDerivAt_const (0 : ℝ) (c,v) (𝕜 := ℝ)))
    have h' : fderiv ℝ P (c,v) (u,w) = 0 := by rw [hr.fderiv]; exact h
    rw [show fderiv ℝ P (c,v) = _ from hp.fderiv] at h'
    have ht' := test u w (congrArg (fun q : E m × ℝ × ℝ => q.2.1) h') (congrArg Prod.fst h')
    exact Prod.ext (Prod.ext ht'.1 ht'.2) rfl
  obtain ⟨U,hu,hi⟩ := localInjection hg inj
  refine ⟨_,inter_mem hu he,?_⟩
  intro x w y z t hx hy ht hw hz ex ey
  have fx : F ((x,w),t) = 0 :=
    (smul_eq_zero.mp (hx.2.trans (sub_eq_zero.mpr ex))).resolve_left ht
  have fy : F ((y,z),t) = 0 :=
    (smul_eq_zero.mp (hy.2.trans (sub_eq_zero.mpr ey))).resolve_left ht
  exact Prod.mk.inj (congrArg Prod.fst (hi hx.1 hy.1 (by simp [G,fx,fy,hw,hz])))

private theorem normalizedDirection (ha : ContDiffAt ℝ ∞ A c)
    (hv : fderiv ℝ A c v = 0) (hl : l v = 1)
    (hi : Function.Injective ((fderiv ℝ A c).prod l))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : E n × E n in 𝓝 (c,c), p.1 ≠ p.2 → A p.1 = A p.2 →
      l (p.1 - p.2) ≠ 0 ∧ dist ((l (p.1 - p.2))⁻¹ • (p.1 - p.2)) v < ε := by
  obtain ⟨L,hL⟩ := ((fderiv ℝ A c).prod l).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let B := L.toContinuousLinearMap
  have ev : B (0,1) = v := by
    have h : B (fderiv ℝ A c v,l v) = v := DFunLike.congr_fun hL v
    rwa [hv,hl] at h
  have hd := B.hasStrictFDerivAt.comp c
    ((ha.hasStrictFDerivAt' (ha.differentiableAt (by simp)).hasFDerivAt (by simp)).prodMk
      l.hasStrictFDerivAt)
  have iden : B.comp ((fderiv ℝ A c).prod l) = ContinuousLinearMap.id ℝ (E n) := by
    ext u : 1
    exact DFunLike.congr_fun hL u
  rw [iden] at hd
  have he := hd.isLittleO.def (show 0 < ε / (2 * (ε + ‖v‖)) by positivity)
  filter_upwards [he] with p hp ne eq
  let z := p.1 - p.2
  let t := l z
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have e : B (A p.1,l p.1) - B (A p.2,l p.2) = t • v := by
    rw [← map_sub,eq,← ev,← map_smul]
    simp [t,z]
  change ‖B (A p.1,l p.1) - B (A p.2,l p.2) - z‖ ≤ ε / (2 * (ε + ‖v‖)) * ‖z‖ at hp
  rw [e,norm_sub_rev,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hp
  have small : ‖z - t • v‖ < |t| * ε := by
    have h := norm_sub_norm_le z (t • v)
    rw [norm_smul,Real.norm_eq_abs] at h
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_right h hε.le,
      mul_le_mul_of_nonneg_right hn (norm_nonneg v), mul_pos hε hz]
  have nt : t ≠ 0 := by
    intro h
    rw [h,abs_zero,zero_mul] at small
    exact (norm_nonneg _).not_gt small
  refine ⟨nt,?_⟩
  change dist (t⁻¹ • z) v < ε
  rw [dist_eq_norm,show t⁻¹ • z - v = t⁻¹ • (z - t • v) by rw [smul_sub _ z (t • v),inv_smul_smul₀ nt],
    norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_lt_iff₀ (abs_pos.mpr nt)]
  exact small

private theorem euclideanSeparation
    (ha : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ A z)
    (hv : fderiv ℝ A c v = 0) (hl : l v = 1)
    (hi : Function.Injective ((fderiv ℝ A c).prod l))
    (test : ∀ u w, l w = 0 →
      fderiv ℝ A c w + fderiv ℝ (fderiv ℝ A) c u v = 0 → u = 0 ∧ w = 0) :
    ∃ V ∈ 𝓝 c, (∀ x ∈ V, ∀ y ∈ V, x ≠ y → A x = A y → l (x - y) ≠ 0) ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → A x = A y →
      ∀ z ∈ V, ∀ w ∈ V, z ≠ w → A z = A w →
        l (x - y) = l (z - w) → x = z ∧ y = w := by
  obtain ⟨S,hS,uniq⟩ := secantUnique ha test
  rw [nhds_prod_eq] at hS
  obtain ⟨U,hU,R,hR,sub⟩ := mem_prod_iff.mp hS
  rw [nhds_prod_eq] at hU
  obtain ⟨Y,hY,Z,hZ,sub'⟩ := mem_prod_iff.mp hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hZ
  let g := fun p : E n × E n => l (p.1 - p.2)
  have hg : Continuous g := by unfold g; fun_prop
  have nh : g ⁻¹' R ∈ 𝓝 (c,c) := hg.continuousAt.preimage_mem_nhds (by simpa [g])
  have h := inter_mem (normalizedDirection ha.self_of_nhds hv hl hi hε)
    (inter_mem nh (show Prod.snd ⁻¹' Y ∈ 𝓝 (c,c) from continuous_snd.continuousAt.preimage_mem_nhds hY))
  rw [nhds_prod_eq,mem_prod_same_iff] at h
  obtain ⟨V,hV,hs⟩ := h
  let r := fun x y => (l (x-y))⁻¹ • (x-y)
  have good (x) (hx : x ∈ V) (y) (hy : y ∈ V) (ne : x ≠ y) (eq : A x = A y) :
      l (x-y) ≠ 0 ∧ ((y,r x y),l (x-y)) ∈ S ∧ l (r x y) = 1 ∧
      y + l (x-y) • r x y = x := by
    have H := hs (show (x,y) ∈ V ×ˢ V from ⟨hx,hy⟩)
    obtain ⟨nt,close⟩ := H.1 ne eq
    refine ⟨nt,sub ⟨sub' ⟨H.2.2,hball close⟩,H.2.1⟩,?_,?_⟩
    · unfold r; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nt]
    · unfold r; rw [smul_inv_smul₀ nt,add_sub_cancel]
  refine ⟨V,hV,fun x hx y hy ne e => (good x hx y hy ne e).1,?_⟩
  intro x hx y hy ne e z hz w hw ne' e' ht
  obtain ⟨nt,mx,lx,ex⟩ := good x hx y hy ne e
  obtain ⟨_,mz,lz,ez⟩ := good z hz w hw ne' e'
  rw [← ht] at mz ez
  obtain ⟨ey,er⟩ := uniq _ _ _ _ _ mx mz nt lx lz (by rw [ex,e]) (by rw [ez,e'])
  exact ⟨ex.symm.trans ((congrArg₂ (· + ·) ey (congrArg (l (x-y) • ·) er)).trans ez),ey⟩

end Secants

open scoped Manifold
open private extend from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular

private abbrev jet (d : Data) (x : d.X) :=
  JetSpec.rankD (P := fun _ : Fin 1 => d.X) (M := d.M)
    (b := false) (fun _ p => d.f p.2) 0 0 x

private theorem jetInjective (hd : Generic d) {x : d.X} (hx : x ∈ drops d) :
    Function.Injective (jet d x) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mpr (hd.2.2 x hx).2
  let L := (D d x).toLinearMap
  have ker : Module.finrank ℝ (LinearMap.ker L) = 1 := (hd.2.2 x hx).1
  have dim := L.finrank_range_add_finrank_ker
  rw [ker] at dim
  change Module.finrank ℝ (LinearMap.range L) + 1 = Module.finrank ℝ (E d.X.dim) at dim
  change Module.finrank ℝ (JetSpec.Time false × E d.X.dim) =
    Module.finrank ℝ (JetSpec.Normal (X := d.X) (Y := d.M) L)
  rw [MultiJet.normalDimension (X := d.X) (M := d.M)]
  simp only [JetSpec.Time,Bool.toNat_false,E,Module.finrank_prod,Module.finrank_pi,
    Fintype.card_fin] at dim ⊢
  have dr : Module.finrank ℝ (LinearMap.range L) = d.P.dim :=
    Nat.add_right_cancel (dim.trans d.j.dim)
  rw [dr,d.j.dim,d.l.dim,← d.dim,Nat.add_sub_cancel_left,one_mul]
  omega

private theorem jetFormula (x : d.X) (H : E d.X.dim → E d.M.dim)
    (hs : ∀ᶠ z in 𝓝 (extChartAt d.X.model x x), ContDiffAt ℝ ∞ H z)
    (he : ∀ᶠ y in 𝓝 x, H (extChartAt d.X.model x y) =
      extChartAt d.M.model (d.f x) (d.f y))
    (u : E d.X.dim) (v : LinearMap.ker (D d x).toLinearMap) :
    jet d x (0,u) v = (LinearMap.range (D d x).toLinearMap).mkQ
      (fderiv ℝ (fderiv ℝ H) (extChartAt d.X.model x x) u v) := by
  let e := extChartAt d.X.model x
  let c := e x
  let S := range d.X.model
  let f := fun z => extChartAt d.M.model (d.f x) (d.f (e.symm z))
  have co : H =ᶠ[𝓝[S] c] f := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := d.X.model) x] at he
    filter_upwards [eventually_map.mp he,extChartAt_target_mem_nhdsWithin (I := d.X.model) x]
      with z hz hz'
    change H (e (e.symm z)) = f z at hz
    rwa [e.right_inv hz'] at hz
  have der : fderivWithin ℝ f S =ᶠ[𝓝[S] c] fderiv ℝ H := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr co,
      hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hd hm
    exact (((hd.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (EventuallyEq.symm hz) (hz.self_of_nhdsWithin hm).symm).fderivWithin
        (d.X.model.uniqueDiffOn z hm))
  let T := JetSpec.cube false ×ˢ S
  let a : JetSpec.Time false × E d.X.dim := (0,c)
  have ma : a ∈ T := ⟨⟨le_rfl,fun i => Fin.elim0 i⟩,mem_range_self _⟩
  have cg : (fun p : JetSpec.Time false × E d.X.dim => fderivWithin ℝ f S p.2) =ᶠ[𝓝[T] a]
      fderiv ℝ H ∘ Prod.snd :=
    der.comp_tendsto (show Tendsto Prod.snd (𝓝[T] a) (𝓝[S] c) from
      continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.2))
  have dh : DifferentiableAt ℝ (fderiv ℝ H) c :=
    (hs.self_of_nhds.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have dh' := HasFDerivAt.comp a (g := fderiv ℝ H) (f := Prod.snd) dh.hasFDerivAt hasFDerivAt_snd
  change (LinearMap.range (D d x).toLinearMap).mkQ
    (fderivWithin ℝ (fun p : JetSpec.Time false × E d.X.dim => fderivWithin ℝ f S p.2) T a (0,u) v) = _
  rw [cg.fderivWithin_eq (cg.eq_of_nhdsWithin ma),
    dh'.hasFDerivWithinAt.fderivWithin (((MultiJet.cube_unique false).prod d.X.model.uniqueDiffOn) a ma)]
  rfl

theorem separation (hd : Generic d) {x : d.X} (hx : x ∈ drops d) :
    Separation d x := by
  let D₀ := D d x
  let K := LinearMap.ker D₀.toLinearMap
  have non : ∃ v : K, v ≠ 0 := by
    by_contra! h
    apply hx
    apply (injective_iff_map_eq_zero D₀).mpr
    intro w hw
    exact congrArg Subtype.val (h ⟨w,hw⟩)
  obtain ⟨v,hv⟩ := non
  have nz : ∃ i, (v.val i) ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (funext h))
  obtain ⟨i,hi⟩ := nz
  let l : E d.X.dim →L[ℝ] ℝ := (v.val i)⁻¹ • ContinuousLinearMap.proj i
  have hl : l v = 1 := inv_mul_cancel₀ hi
  have span : ∀ w : K, ∃ t : ℝ, t • v = w :=
    (finrank_eq_one_iff_of_nonzero' v hv).mp (hd.2.2 x hx).1
  have inj : Function.Injective (D₀.prod l) := by
    apply (injective_iff_map_eq_zero (D₀.prod l)).mpr
    intro w hw
    obtain ⟨t,ht⟩ := span ⟨w,congrArg Prod.fst hw⟩
    have e : t • v.val = w := congrArg Subtype.val ht
    have h : l w = 0 := congrArg Prod.snd hw
    rw [← e,map_smul,hl,smul_eq_mul,mul_one] at h
    rw [← e,h,zero_smul]
  let e := extChartAt d.X.model x
  let c := e x
  obtain ⟨H,hs,dh,he⟩ := extend d.smooth x
  have dh' : fderiv ℝ H c = D₀ := dh.fderiv
  have test (u w : E d.X.dim) (hw : l w = 0)
      (eq : fderiv ℝ H c w + fderiv ℝ (fderiv ℝ H) c u v = 0) :
      u = 0 ∧ w = 0 := by
    rw [dh'] at eq
    have ev : jet d x (0,u) v = 0 := by
      rw [jetFormula x H hs he]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨-w,by change D₀ (-w) = _; rw [map_neg]; exact (neg_eq_iff_add_eq_zero.mpr eq)⟩
    have ju : jet d x (0,u) = 0 := by
      apply LinearMap.ext
      intro z
      obtain ⟨t,rfl⟩ := span z
      rw [map_smul,ev,smul_zero]
      rfl
    have eu : u = 0 := congrArg Prod.snd (jetInjective hd hx (ju.trans (map_zero _).symm))
    rw [eu,map_zero,zero_apply,add_zero] at eq
    exact ⟨eu,inj ((Prod.ext eq hw).trans (map_zero (D₀.prod l)).symm)⟩
  obtain ⟨V,hV,ne,uniq⟩ := euclideanSeparation hs
    (show fderiv ℝ H c v = 0 by rw [dh']; exact v.property) hl (by rw [dh']; exact inj) test
  let W := e.source ∩ e ⁻¹' V ∩ {y | H (e y) = extChartAt d.M.model (d.f x) (d.f y)}
  have hW : W ∈ 𝓝 x := inter_mem (inter_mem (extChartAt_source_mem_nhds (I := d.X.model) x)
    ((continuousAt_extChartAt x).preimage_mem_nhds hV)) he
  let δ : d.X × d.X → ℝ := fun p => l (e p.1 - e p.2)
  have cp : ContinuousOn δ (W ×ˢ W) := by
    have ce : ContinuousOn e W := (continuousOn_extChartAt (I := d.X.model) x).mono fun _ h => h.1.1
    exact l.continuous.comp_continuousOn
      ((ce.comp continuous_fst.continuousOn (fun _ h => h.1)).sub
       (ce.comp continuous_snd.continuousOn (fun _ h => h.2)))
  have good (p : d.X × d.X) (hp : p ∈ W ×ˢ W) (dp : p ∈ doubles d) :
      e p.1 ≠ e p.2 ∧ H (e p.1) = H (e p.2) :=
    ⟨fun h => dp.1 (e.injOn hp.1.1.1 hp.2.1.1 h),
      hp.1.2.trans ((congrArg (extChartAt d.M.model (d.f x)) dp.2).trans hp.2.2.symm)⟩
  have sameOrder (p q : d.X × d.X) (hp : p ∈ W ×ˢ W) (dp : p ∈ doubles d)
      (hq : q ∈ W ×ˢ W) (dq : q ∈ doubles d) (eq : δ p = δ q) : p = q := by
    obtain ⟨np,ep⟩ := good p hp dp
    obtain ⟨nq,eq'⟩ := good q hq dq
    obtain ⟨h1,h2⟩ := uniq _ hp.1.1.2 _ hp.2.1.2 np ep _ hq.1.1.2 _ hq.2.1.2 nq eq' eq
    exact Prod.ext (e.injOn hp.1.1.1 hq.1.1.1 h1) (e.injOn hp.2.1.1 hq.2.1.1 h2)
  refine ⟨W ×ˢ W,prod_mem_nhds hW hW,fun p => |δ p|,cp.abs,by simp [δ],?_,?_⟩
  · intro p hp dp
    obtain ⟨np,ep⟩ := good p hp dp
    exact abs_pos.mpr (ne _ hp.1.1.2 _ hp.2.1.2 np ep)
  · intro p hp dp q hq dq eq
    rcases abs_eq_abs.mp eq with h|h
    · exact same.mpr (.inl (sameOrder p q hp dp hq dq h))
    · apply same.mpr
      right
      apply sameOrder p q.swap hp dp ⟨hq.2,hq.1⟩ ⟨dq.1.symm,dq.2.symm⟩
      rw [h]
      simp [δ]

theorem segments (comp : compactification) (d : Data) (hd : Generic d) :
    ∀ z ∈ terminals d, Nonempty (Segment d z) :=
  fun _ hz => segmentsOfSeparation comp hd (fun _ h => separation hd h) hz

theorem ofRegularComparison (signs : ∀ d : Data, Generic d → RegularComparison d) :
    DoubleTraceIntervalsSpec.intervals :=
  ofSeparationAndComparison (fun _ hd _ hx => separation hd hx) signs


section Determinants
open IntersectionFundamental (sign_stable)
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Use a fixed reference identification only to compare determinants. -/
def relativeDet (j : W ≃L[ℝ] V) (F : V →L[ℝ] W) : ℝ :=
  LinearMap.det (j.toLinearEquiv.toLinearMap.comp F.toLinearMap)

theorem relativeDet_ne (j : W ≃L[ℝ] V) (F : V →L[ℝ] W) :
    relativeDet j F ≠ 0 ↔ Function.Injective F := by
  unfold relativeDet
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
  exact ⟨fun h x y e => h (congrArg j e), fun h => j.injective.comp h⟩

theorem relativeDet_cont (j : W ≃L[ℝ] V) : Continuous (relativeDet j) := by
  have h : Continuous (fun F : V →L[ℝ] W => j.toContinuousLinearMap.comp F) := by fun_prop
  exact ContinuousLinearMap.continuous_det.comp h

theorem relativeDet_change (j : W ≃L[ℝ] V) (F G : V →L[ℝ] W)
    (S : V →L[ℝ] V) (T : W →L[ℝ] W) (eq : T.comp F = G.comp S) :
    LinearMap.det T.toLinearMap * relativeDet j F =
      relativeDet j G * LinearMap.det S.toLinearMap := by
  let J := j.toLinearEquiv
  have h : (J.toLinearMap.comp (T.toLinearMap.comp J.symm.toLinearMap)).comp
      (J.toLinearMap.comp F.toLinearMap) = (J.toLinearMap.comp G.toLinearMap).comp S.toLinearMap := by
    ext x : 1
    change J (T (J.symm (J (F x)))) = J (G (S x))
    rw [J.symm_apply_apply]
    exact congrArg J (DFunLike.congr_fun eq x)
  have e := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_conj,LinearMap.det_comp
    (J.toLinearMap.comp G.toLinearMap)] at e
  exact e

theorem prodContinuous : Continuous (fun p : (U →L[ℝ] V) × (U →L[ℝ] W) =>
    p.1.prod p.2) :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous

open scoped unitInterval

/-- The orientation of the subtraction kernel is independent of the
linear coordinate chosen positive in the direction of travel. -/
theorem kernelSign (j : (W × ℝ) ≃L[ℝ] V) (A : V →L[ℝ] W)
    (l r : V →L[ℝ] ℝ) (hi : Function.Injective (A.prod l))
    (v : V) (hv : A v = 0) (pos : 0 < l v * r v) :
    sign (relativeDet j (A.prod l)) = sign (relativeDet j (A.prod r)) := by
  let L : I → V →L[ℝ] ℝ := fun s => (1 - (s : ℝ)) • l + (s : ℝ) • r
  have pos' (s : I) : 0 < l v * L s v := by
    simp only [L,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have h : 0 < l v * l v := mul_self_pos.mpr (left_ne_zero_of_mul pos.ne')
    rcases eq_or_lt_of_le s.2.1 with e|e
    · rw [← e]; simpa using h
    nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) h.le,mul_pos e pos]
  have inj (s : I) : Function.Injective (A.prod (L s)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have h : A u = 0 := congrArg Prod.fst hu
    have e : L s u = 0 := congrArg Prod.snd hu
    have ne := left_ne_zero_of_mul pos.ne'
    have eq : u = (l u / l v) • v := by
      apply hi
      exact Prod.ext (show A u = A _ by rw [map_smul,hv,smul_zero,h])
        (show l u = l _ by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne])
    rw [eq,map_smul,smul_eq_mul] at e
    have z := (mul_eq_zero.mp e).resolve_right (right_ne_zero_of_mul (pos' s).ne')
    rw [eq,z,zero_smul]
  let f := fun s => relativeDet j (A.prod (L s))
  have cf : Continuous f := (relativeDet_cont j).comp
    (prodContinuous.comp (continuous_const.prodMk (show Continuous L by unfold L; fun_prop)))
  have loc : IsLocallyConstant (fun s => sign (f s)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun s =>
      (sign_stable cf.continuousAt ((relativeDet_ne _ _).mpr (inj s))).mono fun _ h => h.2
  simpa [f,L] using loc.apply_eq_of_preconnectedSpace 0 1
end Determinants

open IntersectionFundamental (coord triv frameSign frameSign_stable chartSign_eq mat coord_unit
  sign_stable)
open DoubleTraceRegular (V A)

abbrev Ref (d : Data) := (E d.M.dim × ℝ) ≃L[ℝ] V d
abbrev Axis (d : Data) := V d →L[ℝ] ℝ

def adjusted (d : Data) (j : Ref d) (p : d.X × d.X) (l : Axis d) : ℤ :=
  chartSign d.sx p.1 * chartSign d.sx p.2 * chartSign d.sm (d.f p.1) *
    sign (relativeDet j ((A d p).prod l))

def changePair (d : Data) (p q : d.X × d.X) : V d →L[ℝ] V d :=
  (coord p.1 q.1).prodMap (coord p.2 q.2)

private theorem changeSelf (d : Data) (p : d.X × d.X) :
    changePair d p p = ContinuousLinearMap.id ℝ _ := by
  have self (x : d.X) : coord x x = ContinuousLinearMap.id ℝ _ := SheetCharts.coord_self x
  unfold changePair
  rw [self,self]
  rfl

private def fixedD (d : Data) (x y : d.X) : E d.X.dim →L[ℝ] E d.M.dim :=
  inTangentCoordinates d.X.model d.M.model id d.f
    (mfderiv d.X.model d.M.model d.f) x y

private theorem fixedD_comp {x y : d.X} (hy : y ∈ (triv x).baseSet) :
    (coord (d.f x) (d.f y)).comp (D d y) = (fixedD d x y).comp (coord x y) := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun z => coord (d.f x) (d.f y) (D d y z))
    ((triv x).symmL_continuousLinearMapAt (R:=ℝ) hy v).symm

private def fixedA (d : Data) (p q : d.X × d.X) :=
  Intersections.diffLinear (M := d.M) (fixedD d p.1 q.1) (fixedD d p.2 q.2)

private theorem fixedA_cont (d : Data) (p : d.X × d.X) : ContinuousAt (fixedA d p) p := by
  have h (x : d.X) : ContinuousAt (fixedD d x) x :=
    ((d.smooth x).mfderiv_const (m := 1) (by simp)).continuousAt
  have h1 := (h p.1).comp (x := p) (f := Prod.fst) continuousAt_fst
  have h2 := (h p.2).comp (x := p) (f := Prod.snd) continuousAt_snd
  exact (h1.clm_comp continuousAt_const).sub (h2.clm_comp continuousAt_const)

private theorem fixedA_change {p q : d.X × d.X} (hp : p ∈ doubles d) (hq : q ∈ doubles d)
    (hx : q.1 ∈ (triv p.1).baseSet) (hy : q.2 ∈ (triv p.2).baseSet) (l : Axis d) :
    ((coord (d.f p.1) (d.f q.1)).prodMap (ContinuousLinearMap.id ℝ ℝ)).comp
      ((A d q).prod (l.comp (changePair d p q))) =
    ((fixedA d p q).prod l).comp (changePair d p q) := by
  have h1 := fixedD_comp (d := d) hx
  have h2 := fixedD_comp (d := d) hy
  rw [← hp.2,← hq.2] at h2
  apply ContinuousLinearMap.ext
  intro v
  refine Prod.ext ?_ rfl
  change coord _ _ (D d q.1 v.1 - D d q.2 v.2) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (DFunLike.congr_fun h1 v.1) (DFunLike.congr_fun h2 v.2)

private theorem adjusted_change (j : Ref d) {p q : d.X × d.X}
    (hp : p ∈ doubles d) (hq : q ∈ doubles d)
    (hx : q.1 ∈ (triv p.1).baseSet) (hy : q.2 ∈ (triv p.2).baseSet)
    (hz : d.f q.1 ∈ (triv (d.f p.1)).baseSet) (l : Axis d) :
    (Function.Injective ((A d q).prod (l.comp (changePair d p q))) ↔
      relativeDet j ((fixedA d p q).prod l) ≠ 0) ∧
    (relativeDet j ((fixedA d p q).prod l) ≠ 0 →
      adjusted d j q (l.comp (changePair d p q)) =
      frameSign d.sx p.1 q.1 * frameSign d.sx p.2 q.2 *
        frameSign d.sm (d.f p.1) (d.f q.1) * sign (relativeDet j ((fixedA d p q).prod l))) := by
  have e := relativeDet_change j _ _ _ _ (fixedA_change hp hq hx hy l)
  have prodDet {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (r : U →L[ℝ] U) (s : W →L[ℝ] W) :
      LinearMap.det (r.prodMap s).toLinearMap =
      LinearMap.det r.toLinearMap * LinearMap.det s.toLinearMap :=
    LinearMap.det_prodMap _ _
  unfold changePair at e
  rw [prodDet,prodDet,show (ContinuousLinearMap.id ℝ ℝ).toLinearMap = LinearMap.id by rfl,
    LinearMap.det_id,mul_one,← LinearMap.det_toMatrix',← LinearMap.det_toMatrix'
      (coord p.1 q.1).toLinearMap,← LinearMap.det_toMatrix' (coord p.2 q.2).toLinearMap] at e
  obtain ⟨iff',sg⟩ := Intersections.sign_transfer e (coord_unit hx) (coord_unit hy) (coord_unit hz)
  refine ⟨(relativeDet_ne _ _).symm.trans iff',fun h => ?_⟩
  unfold adjusted changePair
  rw [chartSign_eq d.sx hx,chartSign_eq d.sx hy,chartSign_eq d.sm hz,sg h]
  have sq (r : ℝ) : sign r ^ 2 = 1 := by unfold sign; split <;> norm_num
  unfold mat
  ring_nf
  simp only [sq,one_mul,mul_one]

theorem adjustedStable (j : Ref d) {p : d.X × d.X} (hp : p ∈ doubles d)
    (l : Axis d) (hi : Function.Injective ((A d p).prod l)) :
    ∀ᶠ q in 𝓝 p, q ∈ doubles d →
      Function.Injective ((A d q).prod (l.comp (changePair d p q))) ∧
      adjusted d j q (l.comp (changePair d p q)) = adjusted d j p l := by
  have h1 := frameSign_stable d.sx p.1
  have h2 := frameSign_stable d.sx p.2
  have h3 := frameSign_stable d.sm (d.f p.1)
  have base := adjusted_change j hp hp h1.self_of_nhds.1 h2.self_of_nhds.1 h3.self_of_nhds.1 l
  rw [changeSelf,ContinuousLinearMap.comp_id] at base
  have ne := base.1.mp hi
  have hc : ContinuousAt (fun q => relativeDet j ((fixedA d p q).prod l)) p :=
    (relativeDet_cont j).continuousAt.comp
      (prodContinuous.continuousAt.comp ((fixedA_cont d p).prodMk continuousAt_const))
  filter_upwards [continuousAt_fst.eventually h1,continuousAt_snd.eventually h2,
    (d.smooth.continuous.comp continuous_fst).continuousAt.eventually h3,
    sign_stable hc ne] with q hx hy hz e hq
  have h := adjusted_change j hp hq hx.1 hy.1 hz.1 l
  refine ⟨h.1.mpr e.1,?_⟩
  simp only [Function.comp_apply] at hz
  rw [h.2 e.1,base.2 ne,hx.2,hy.2,hz.2,e.2]

open private equation interiorLinear curve faceLinear half depthZero marked
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
open DoubleTraceRegular (back R)

open DoubleTraceRegularSpec
private theorem coordsAt (d : Data) (p : d.X × d.X) : ContinuousAt (coords d p) p :=
  ((continuousAt_extChartAt _).comp (f := Prod.fst) continuousAt_fst).prodMk
    ((continuousAt_extChartAt _).comp (f := Prod.snd) continuousAt_snd)

private theorem backNear (d : Data) (p : d.X × d.X) :
    ∀ᶠ q in 𝓝 p, back d p (coords d p q) = q := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := d.X.model) p.1),continuousAt_snd.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := d.X.model) p.2)] with q h k
  exact Prod.ext ((extChartAt d.X.model p.1).left_inv h) ((extChartAt d.X.model p.2).left_inv k)

private theorem negativeAxis (j : Ref d) (p : d.X × d.X) (l : Axis d)
    (hi : Function.Injective ((A d p).prod l)) :
    Function.Injective ((A d p).prod (-l)) ∧
      adjusted d j p (-l) = -adjusted d j p l := by
  let T := (ContinuousLinearMap.id ℝ (E d.M.dim)).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have det : T.toLinearMap.det = -1 := by
    change (LinearMap.prodMap (LinearMap.id : E d.M.dim →ₗ[ℝ] E d.M.dim) (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
    rw [LinearMap.det_prodMap,LinearMap.det_id,LinearMap.det_ring]
    simp
  have eq := relativeDet_change j ((A d p).prod l) ((A d p).prod (-l))
    (ContinuousLinearMap.id ℝ _) T rfl
  rw [det,show (ContinuousLinearMap.id ℝ (V d)).toLinearMap = LinearMap.id by rfl,
    LinearMap.det_id,mul_one,neg_one_mul] at eq
  have ne := (relativeDet_ne j _).mpr hi
  refine ⟨(relativeDet_ne _ _).mp (by rw [← eq]; exact neg_ne_zero.mpr ne),?_⟩
  unfold adjusted
  rw [← eq]
  rcases lt_or_gt_of_ne ne with h|h
  · simp [sign,h.not_gt,h]
  · simp [sign,h,h.not_gt]

section Travel
open scoped unitInterval
variable {b : I → d.X × d.X}

def Forward (d : Data) (b : I → d.X × d.X) (t : I) (a : d.X × d.X) (l : Axis d) :=
  ∃ S ∈ 𝓝 t, StrictMonoOn (fun s => l (coords d a (b s))) S

theorem chooseDirection (cb : Continuous b) (ib : Function.Injective b)
    (db : ∀ s, b s ∈ doubles d) (t : I) (l : Axis d)
    (hi : Function.Injective ((A d (b t)).prod l)) :
    Forward d b t (b t) l ∨ Forward d b t (b t) (-l) := by
  let p := b t
  obtain ⟨F,hF,_,dh,he⟩ := equation d (db t)
  have hd := (hF.self_of_nhds.hasStrictFDerivAt' dh (by simp)).prodMk
    (l.hasStrictFDerivAt (x := coords d p p))
  obtain ⟨U,hu,inj⟩ := Intersections.strictLocalInj hd hi
  obtain ⟨s,r,ht,hn,sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((cb.tendsto t).eventually (he.and ((backNear d p).and
      (show ∀ᶠ q in 𝓝 p, coords d p q ∈ U from (coordsAt d p).preimage_mem_nhds hu))))
  have smaller : ∃ S ∈ 𝓝 t, ContinuousOn (coords d p ∘ b) S := by
    let W := (extChartAt d.X.model p.1).source ×ˢ (extChartAt d.X.model p.2).source
    have hw : W ∈ 𝓝 p := prod_mem_nhds (extChartAt_source_mem_nhds _)
      (extChartAt_source_mem_nhds _)
    refine ⟨b ⁻¹' W,cb.continuousAt.preimage_mem_nhds hw,?_⟩
    exact (((continuousOn_extChartAt p.1).comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      ((continuousOn_extChartAt p.2).comp continuous_snd.continuousOn (fun _ h => h.2))).comp
      cb.continuousOn (mapsTo_preimage _ _)
  obtain ⟨S,hs,hc⟩ := smaller
  obtain ⟨a,c,ht',hN,sm⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hn hs)
  let f := fun u => l (coords d p (b u))
  have cf : ContinuousOn f (Icc a c) :=
    l.continuous.comp_continuousOn (hc.mono (sm.trans inter_subset_right))
  have fi : InjOn f (Icc a c) := by
    intro x hx y hy eq
    have X := sub (sm hx).1
    have Y := sub (sm hy).1
    have e := inj X.2.2 Y.2.2 (Prod.ext ((X.1.mpr (db x)).trans (Y.1.mpr (db y)).symm) eq)
    exact ib (X.2.1.symm.trans ((congrArg (back d p) e).trans Y.2.1))
  rcases cf.strictMonoOn_of_injOn_Icc' (ht'.1.trans ht'.2) fi with h|h
  · exact .inl ⟨_,hN,h⟩
  · exact .inr ⟨_,hN,fun _ hx _ hy he => neg_lt_neg (h hx hy he)⟩

def Valid (d : Data) (a q : d.X × d.X) : Prop :=
  q.1 ∈ (triv a.1).baseSet ∧ q.2 ∈ (triv a.2).baseSet

private theorem coordDerivative {X : Space} {a x : X} (h : x ∈ (triv a).baseSet) :
    HasFDerivWithinAt (extChartAt X.model a ∘ (extChartAt X.model x).symm)
      (coord a x) (range X.model) (extChartAt X.model x x) := by
  have hx : x ∈ (extChartAt X.model a).source := by rw [extChartAt_source]; exact h
  unfold coord triv
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core («I» := X.model)
    (b₀ := a) (b := x) h]
  exact hasFDerivWithinAt_tangentCoordChange («I» := X.model) (x := x) (y := a)
    ⟨mem_extChartAt_source x,hx⟩

private theorem travelSlope (hd : Generic d) (cb : Continuous b) (ib : Function.Injective b)
    (db : ∀ s, b s ∈ doubles d) (t : I) :
    ∃ (v : V d) (τ : I → ℝ), v ≠ 0 ∧ A d (b t) v = 0 ∧
    ∀ a, Valid d a (b t) → ∀ l : Axis d,
      Tendsto (fun s => (l (coords d a (b s)) - l (coords d a (b t))) / τ s)
        (𝓝[≠] t) (𝓝 (l (changePair d a (b t) v))) := by
  let p := b t
  let c := coords d p
  obtain ⟨L,hL⟩ := interiorLinear d hd (db t)
  obtain ⟨F,hF,hz,df,hf⟩ := equation d (db t)
  obtain ⟨γ,h0,hγ,hg,hv,_⟩ := curve L hF hz df hL
  have ds := hγ.self_of_nhds
  let τ := fun s => L (c (b s)) - L (c p)
  have tc : Tendsto (fun s => c (b s)) (𝓝 t) (𝓝 (c p)) :=
    (coordsAt d p).tendsto.comp (cb.tendsto t)
  have ht : Tendsto τ (𝓝 t) (𝓝 0) := by
    simpa only [τ,Function.comp_apply,sub_self] using (L.continuous.continuousAt.tendsto.comp tc).sub
      (tendsto_const_nhds (x := L (c p)))
  have near : ∀ᶠ s in 𝓝 t, γ (τ s) = c (b s) ∧ back d p (c (b s)) = b s := by
    filter_upwards [tc.eventually hg,(cb.tendsto t).eventually hf,
      (cb.tendsto t).eventually (backNear d p)] with s hs he hb
    exact ⟨hs (he.mpr (db s)),hb⟩
  have tr : Tendsto τ (𝓝[≠] t) (𝓝[(γ ⁻¹' R d) \ {(0 : ℝ)}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ne
    refine ⟨show γ (τ s) ∈ R d by rw [hs.1]; exact ⟨mem_range_self _,mem_range_self _⟩,?_⟩
    intro e
    have eq : c (b s) = c p := hs.1.symm.trans ((congrArg γ (show τ s = 0 from e)).trans h0)
    exact ne (ib (hs.2.symm.trans ((congrArg (back d p) eq).trans (backNear d p).self_of_nhds)))
  refine ⟨deriv γ 0,τ,ds.2.1,hv,?_⟩
  intro a ha l
  have hc : HasFDerivWithinAt (coords d a ∘ back d p) (changePair d a p) (R d) (c p) := by
    apply HasFDerivWithinAt.prodMap
      (f := extChartAt d.X.model a.1 ∘ (extChartAt d.X.model p.1).symm)
      (f₂ := extChartAt d.X.model a.2 ∘ (extChartAt d.X.model p.2).symm)
    · exact (coordDerivative ha.1).mono (by rintro _ ⟨z,hz,rfl⟩; exact hz.1)
    · exact (coordDerivative ha.2).mono (by rintro _ ⟨z,hz,rfl⟩; exact hz.2)
  have dg := (ds.1.differentiableAt (by simp)).hasDerivAt
  have hder := hc.comp_hasDerivWithinAt_of_eq 0 dg.hasDerivWithinAt
    (mapsTo_preimage γ (R d)) h0.symm
  have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp
    (l.hasFDerivAt.comp_hasDerivWithinAt 0 hder)).comp tr
  refine hsl.congr' ?_
  filter_upwards [near.filter_mono nhdsWithin_le_nhds] with s hs
  rw [Function.comp_apply,slope_def_field]
  simp only [Function.comp_apply,hs.1,hs.2,h0,p,(backNear d (b t)).self_of_nhds,sub_zero]

def TravelSign (d : Data) (j : Ref d) (b : I → d.X × d.X) (t : I) (n : ℤ) : Prop :=
  ∃ a l, Valid d a (b t) ∧ Forward d b t a l ∧
    Function.Injective ((A d (b t)).prod (l.comp (changePair d a (b t)))) ∧
    adjusted d j (b t) (l.comp (changePair d a (b t))) = n

private theorem travelUnique (j : Ref d) (hd : Generic d)
    (cb : Continuous b) (ib : Function.Injective b) (db : ∀ s, b s ∈ doubles d)
    {t : I} {m n : ℤ} (hm : TravelSign d j b t m) (hn : TravelSign d j b t n) : m = n := by
  obtain ⟨a,l,ha,⟨S,hS,mono⟩,hi,rfl⟩ := hm
  obtain ⟨a',l',ha',⟨T,hT,mono'⟩,hi',rfl⟩ := hn
  obtain ⟨v,τ,nv,hv,lim⟩ := travelSlope hd cb ib db t
  have nz (r : Axis d) (h : Function.Injective ((A d (b t)).prod r)) : r v ≠ 0 :=
    fun e => nv (h ((Prod.ext hv e).trans (map_zero _).symm))
  haveI : NeBot (𝓝[≠] t) := by
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with e|e
    · exact (nhdsGT_neBot_of_exists_gt ⟨1,show t < 1 by rw [← e]; exact zero_lt_one⟩).mono
        (nhdsGT_le_nhdsNE t)
    · exact (nhdsLT_neBot_of_exists_lt ⟨0,e⟩).mono (nhdsLT_le_nhdsNE t)
  unfold adjusted
  congr 1
  apply kernelSign j _ _ _ hi v hv
  apply lt_of_le_of_ne _ (mul_ne_zero (nz _ hi) (nz _ hi')).symm
  apply ge_of_tendsto ((lim a ha l).mul (lim a' ha' l'))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hS,mem_nhdsWithin_of_mem_nhds hT,
    self_mem_nhdsWithin] with s hs ht ne
  rw [div_mul_div_comm]
  refine div_nonneg ?_ (mul_self_nonneg _)
  rcases lt_or_gt_of_ne (show s ≠ t from ne) with e|e
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (mono hs (mem_of_mem_nhds hS) e).le)
      (sub_nonpos.mpr (mono' ht (mem_of_mem_nhds hT) e).le)
  · exact mul_nonneg (sub_nonneg.mpr (mono (mem_of_mem_nhds hS) hs e).le)
      (sub_nonneg.mpr (mono' (mem_of_mem_nhds hT) ht e).le)

private theorem travelNear (j : Ref d) (cb : Continuous b) (db : ∀ s, b s ∈ doubles d)
    {t : I} {l : Axis d} (hi : Function.Injective ((A d (b t)).prod l))
    (hf : Forward d b t (b t) l) :
    ∀ᶠ s in 𝓝 t, TravelSign d j b s (adjusted d j (b t) l) := by
  obtain ⟨U,hu,h⟩ := hf
  filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ s in 𝓝 t, s ∈ U from hu),
    (cb.tendsto t).eventually (adjustedStable j (db t) l hi),
    (cb.fst.tendsto t).eventually (frameSign_stable d.sx (b t).1),
    (cb.snd.tendsto t).eventually (frameSign_stable d.sx (b t).2)] with s hs e x y
  exact ⟨b t,l,⟨x.1,y.1⟩,⟨U,hs,h⟩,e (db s)⟩

theorem travelConstant (j : Ref d) (hd : Generic d) (cb : Continuous b)
    (ib : Function.Injective b) (db : ∀ s, b s ∈ doubles d) :
    ∃ m, ∀ t, TravelSign d j b t m := by
  have ex (t : I) : ∃ m, ∀ᶠ s in 𝓝 t, TravelSign d j b s m := by
    obtain ⟨l,hi⟩ := interiorLinear d hd (db t)
    rcases chooseDirection cb ib db t l hi.1 with h|h
    · exact ⟨_,travelNear j cb db hi.1 h⟩
    · exact ⟨_,travelNear j cb db (negativeAxis j _ _ hi.1).1 h⟩
  choose f hf using ex
  have loc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [hf t] with s hs
    exact travelUnique j hd cb ib db (hf s).self_of_nhds hs
  exact ⟨f 0,fun t => by rw [loc.apply_eq_of_preconnectedSpace 0 t]; exact (hf t).self_of_nhds⟩

def depth (d : Data) : Axis d :=
  (ContinuousLinearMap.proj (Fin.cast d.j.dim.symm (Fin.last d.P.dim))).comp
    (ContinuousLinearMap.fst ℝ _ _)

private theorem faceDepth (hd : Generic d) {p : d.P × d.P} (hp : p ∈ ends d) :
    Function.Injective ((A d (face d p)).prod (depth d)) ∧
    depth d (coords d (face d p) (face d p)) = 0 ∧
    ∀ q, 0 ≤ depth d (coords d (face d p) q) := by
  let i := Fin.cast d.j.dim.symm (Fin.last d.P.dim)
  have hi : i.val + 1 = d.X.dim := d.j.dim.symm
  obtain ⟨k,hk,hr⟩ := half (marked d p.1)
  rw [show k = i from Fin.ext (by omega)] at hr
  exact ⟨(faceLinear d hd (x := p.1) (y := p.2) hp hi hr).1.1,
    depthZero (marked d p.1) hr,fun q => (hr (extChartAt d.X.model (d.j.incl p.1) q.1)).mp
      (mem_range_self _)⟩

private theorem boundarySigns (j : Ref d) (hd : Generic d) (cb : Continuous b)
    (ib : Function.Injective b) (db : ∀ s, b s ∈ doubles d)
    {p q : d.P × d.P} (hp : p ∈ ends d) (hq : q ∈ ends d)
    (ep : face d p = b 0) (eq : face d q = b 1) :
    adjusted d j (face d q) (depth d) = -adjusted d j (face d p) (depth d) := by
  obtain ⟨m,hm⟩ := travelConstant j hd cb ib db
  have hp' := faceDepth hd hp
  have hq' := faceDepth hd hq
  rw [ep] at hp'
  rw [eq] at hq'
  have start : Forward d b 0 (b 0) (depth d) := by
    refine (chooseDirection cb ib db 0 _ hp'.1).resolve_right ?_
    rintro ⟨U,hU,h⟩
    letI := nhdsGT_neBot_of_exists_gt (show ∃ s : I, 0 < s from ⟨1,zero_lt_one⟩)
    obtain ⟨s,hs,e⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU)
      (self_mem_nhdsWithin (s := Ioi (0 : I))))
    have bad := h (mem_of_mem_nhds hU) hs e
    change -(depth d (coords d (b 0) (b 0))) < -(depth d (coords d (b 0) (b s))) at bad
    rw [hp'.2.1,neg_zero] at bad
    exact (hp'.2.2 _).not_gt (neg_pos.mp bad)
  have stop : Forward d b 1 (b 1) (-depth d) := by
    refine (chooseDirection cb ib db 1 _ hq'.1).resolve_left ?_
    rintro ⟨U,hU,h⟩
    letI := nhdsLT_neBot_of_exists_lt (show ∃ s : I, s < 1 from ⟨0,zero_lt_one⟩)
    obtain ⟨s,hs,e⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU)
      (self_mem_nhdsWithin (s := Iio (1 : I))))
    have bad := h hs (mem_of_mem_nhds hU) e
    dsimp only at bad
    rw [hq'.2.1] at bad
    exact (hq'.2.2 _).not_gt bad
  have a := travelUnique j hd cb ib db (hm 0) (travelNear j cb db hp'.1 start).self_of_nhds
  have b' := negativeAxis j _ _ hq'.1
  have c := travelUnique j hd cb ib db (hm 1) (travelNear j cb db b'.1 stop).self_of_nhds
  rw [ep,eq,← a,c,b'.2,neg_neg]
end Travel

section Frames
open DoubleTraceRegular (J Lmark)
open private tangent edgeD from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTraceRegular
open IntersectionFundamental (sign_mul)

private abbrev Std (n : ℕ) := Pi.basisFun ℝ (Fin n)

private def frameMap {n : ℕ} (a b : Module.Basis (Fin n) ℝ (E n)) :
    E n ≃L[ℝ] E n := (a.equiv b (Equiv.refl _)).toContinuousLinearEquiv

private theorem frameMap_apply {n : ℕ} (a b : Module.Basis (Fin n) ℝ (E n)) (i) :
    frameMap a b (a i) = b i := Module.Basis.equiv_apply _ _ _ _

private theorem frameMap_det {n : ℕ} (a b : Module.Basis (Fin n) ℝ (E n)) :
    (frameMap a b).toLinearEquiv.toLinearMap.det = (a.toMatrix b).det := by
  rw [← LinearMap.det_toMatrix a]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply]
  exact congrArg (fun z => a.repr z i) (frameMap_apply a b j)

private theorem signSq (r : ℝ) : sign r ^ 2 = 1 := by unfold sign; split <;> norm_num

private theorem frameChange {X : Space} (o : GEO12.Orientation X) (x : X)
    (a : GEO12.Frame X x) :
    sign (o.sign x a) = sign ((Std X.dim).toMatrix a).det * chartSign o x := by
  have h : o.sign x (Std X.dim) ≠ 0 := fun e => by simpa [e] using o.unit x (Std X.dim)
  rw [o.change x (Std X.dim) a,sign_mul _ h]
  · change _ * _ = _ * sign (o.sign x (Std X.dim))
    congr 1
    unfold sign
    split <;> norm_num
  · split <;> norm_num

private theorem frameTransfer {X : Space} (o : GEO12.Orientation X) (x y : X)
    (a : GEO12.Frame X x) (b : GEO12.Frame X y) :
    sign (frameMap a b).toLinearEquiv.toLinearMap.det =
      chartSign o x * chartSign o y * sign (o.sign x a) * sign (o.sign y b) := by
  let f := (frameMap a b).toLinearEquiv.toLinearMap
  have zero {n : ℕ} (u v : Module.Basis (Fin n) ℝ (E n)) :
      (u.toMatrix v).det ≠ 0 := by
    rw [← frameMap_det,Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
    exact (frameMap u v).injective
  have eq : (Std X.dim).det (f ∘ a) = (Std X.dim).det b := by
    exact congrArg (Std X.dim).det (funext (frameMap_apply a b))
  rw [Module.Basis.det_comp,Module.Basis.det_apply,Module.Basis.det_apply] at eq
  have h := congrArg sign eq
  have nf : f.det ≠ 0 := by unfold f; rw [frameMap_det]; exact zero _ _
  erw [IntersectionFundamental.sign_mul nf (zero (Std X.dim) a)] at h
  erw [frameChange,frameChange,← h]
  have sq (u : X) : chartSign o u ^ 2 = 1 := signSq (o.sign u (Std X.dim))
  unfold f
  ring_nf
  simp only [sq,one_mul,mul_one]
  have cancel (r s : ℝ) : sign r = sign s * sign r * sign s := by
    rw [mul_comm (sign s) (sign r),mul_assoc,← pow_two,signSq,mul_one]
  exact cancel (frameMap a b).toLinearEquiv.toLinearMap.det ((Std X.dim).toMatrix a).det

private abbrev outer (d : Data) := Fin.cast d.j.dim.symm (0 : Fin (d.P.dim + 1))
private abbrev around (d : Data) (i : Fin d.P.dim) := Fin.cast d.j.dim.symm i.succ
private abbrev firstCol (d : Data) (i : Fin d.P.dim) :=
  Fin.cast d.l.dim.symm (Fin.cast d.dim (Fin.castAdd d.P.dim i)).succ
private abbrev secondCol (d : Data) (i : Fin d.P.dim) :=
  Fin.cast d.l.dim.symm (Fin.cast d.dim (Fin.natAdd d.P.dim i)).succ
private abbrev topCol (d : Data) := Fin.cast d.l.dim.symm (0 : Fin (d.B.dim + 1))
private abbrev lastIdx (d : Data) := Fin.cast d.j.dim.symm (Fin.last d.P.dim)

private structure FaceFrames (d : Data) (p : d.P × d.P) where
  left : Module.Basis (Fin d.X.dim) ℝ (E d.X.dim)
  right : Module.Basis (Fin d.X.dim) ℝ (E d.X.dim)
  target : Module.Basis (Fin d.M.dim) ℝ (E d.M.dim)
  leftTop : D d (d.j.incl p.1) (left (outer d)) = target (topCol d)
  rightTop : D d (d.j.incl p.2) (right (outer d)) = target (topCol d)
  leftCol : ∀ i, D d (d.j.incl p.1) (left (around d i)) = target (firstCol d i)
  rightCol : ∀ i, D d (d.j.incl p.2) (right (around d i)) = target (secondCol d i)
  level : left (outer d) (lastIdx d) = -1
  flat : ∀ i, left (around d i) (lastIdx d) = 0
  ori : sign (d.sx.sign (d.j.incl p.1) left) * sign (d.sx.sign (d.j.incl p.2) right) *
    sign (d.sm.sign (d.f (d.j.incl p.1)) target) = weight d p

private theorem blockBasis (hd : Generic d) {p : d.P × d.P} (hp : p ∈ ends d) :
    ∃ a : GEO12.Frame d.B (d.g p.1),
      (Std d.B.dim).toMatrix a = block d.dim (DG d p.1) (DG d p.2) := by
  let M := block d.dim (DG d p.1) (DG d p.2)
  have h : IsUnit (Matrix.toLin' M).det := by
    rw [LinearMap.det_toLin']
    exact isUnit_iff_ne_zero.mpr (hd.1 p hp)
  let L := LinearMap.equivOfIsUnitDet h
  refine ⟨(Std d.B.dim).map L,?_⟩
  change (Std d.B.dim).toMatrix ((Std d.B.dim).map L) = M
  ext i j
  rw [Module.Basis.toMatrix_apply,Module.Basis.map_apply,Pi.basisFun_repr]
  have eq : L.toLinearMap = Matrix.toLin' M := LinearMap.coe_equivOfIsUnitDet h
  have hm := congrArg (fun A : Matrix (Fin d.B.dim) (Fin d.B.dim) ℝ => A i j)
    (LinearMap.toMatrix'_toLin' M)
  rw [← eq] at hm
  simp only [Std,Pi.basisFun_apply,LinearMap.toMatrix'_apply] at hm ⊢
  exact hm

private theorem tangentDepth (d : Data) (x : d.P) (v : E d.P.dim) :
    J d x v (lastIdx d) = 0 := by
  obtain ⟨i,hi,h⟩ := half (marked d x)
  have ht : (lastIdx d).val + 1 = d.X.dim := d.j.dim.symm
  rw [show i = lastIdx d from Fin.ext (by omega)] at h
  let L : E d.X.dim →L[ℝ] ℝ := ContinuousLinearMap.proj (lastIdx d)
  have ne : L.toLinearMap ≠ 0 := fun e =>
    one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun e (fun _ => 1))
  have sub : LinearMap.ker L.toLinearMap ≤ LinearMap.range (J d x).toLinearMap :=
    fun w hw => tangent d x h w hw
  have eq := Submodule.eq_of_le_of_finrank_eq sub (by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective (J d x).toLinearMap
      from d.j.embedding.1.2 x)]
    have a := Module.Dual.finrank_ker_add_one_of_ne_zero ne
    simp only [E,Module.finrank_pi,Fintype.card_fin] at a ⊢
    have := d.j.dim
    omega)
  change J d x v ∈ LinearMap.ker L.toLinearMap
  rw [eq]
  exact ⟨v,rfl⟩

private theorem buildFrames (hd : Generic d) {p : d.P × d.P} (hp : p ∈ ends d) :
    Nonempty (FaceFrames d p) := by
  obtain ⟨i,hi,hr⟩ := half (marked d p.1)
  have ht : (lastIdx d).val + 1 = d.X.dim := d.j.dim.symm
  rw [show i = lastIdx d from Fin.ext (by omega)] at hr
  obtain ⟨bij,pos⟩ := faceLinear d hd (x := p.1) (y := p.2) hp ht hr
  obtain ⟨v,hv⟩ := bij.2 (0,1)
  have av : A d (face d p) v = 0 := congrArg Prod.fst hv
  have lv : v.1 (lastIdx d) = 1 := congrArg Prod.snd hv
  have pv := pos v av lv
  have ol : Outward d.X (d.j.incl p.1) (-v.1) :=
    ⟨marked d _,lastIdx d,ht,neg_lt_zero.mpr pv.1⟩
  have or' : Outward d.X (d.j.incl p.2) (-v.2) :=
    ⟨marked d _,lastIdx d,ht,neg_lt_zero.mpr pv.2⟩
  obtain ⟨a,atop,ac,ao⟩ := d.sourceOri p.1 (Std _) _ ol
  obtain ⟨b,btop,bc,bo⟩ := d.sourceOri p.2 (Std _) _ or'
  obtain ⟨B,hB⟩ := blockBasis hd hp
  let n : E d.M.dim := D d (d.j.incl p.1) (-v.1)
  have on' : Outward d.M (d.l.incl (d.g p.1)) n := by
    rw [← d.edge]
    exact d.neat _ _ ol
  obtain ⟨m,mt,mc,mo⟩ := d.targetOri (d.g p.1) B n on'
  have col (j k) : B j k = block d.dim (DG d p.1) (DG d p.2) k j := by
    erw [← hB,Module.Basis.toMatrix_apply]
    exact (Pi.basisFun_repr ℝ (Fin d.B.dim) (B j) k).symm
  refine ⟨a,b,m,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold outer topCol
    erw [atop,mt]
  · unfold outer topCol
    erw [btop,mt]
    unfold n
    erw [map_neg,map_neg,sub_eq_zero.mp (show D d (d.j.incl p.1) v.1 -
      D d (d.j.incl p.2) v.2 = 0 from av)]
  · intro j
    unfold around firstCol
    erw [ac,mc]
    change D d (d.j.incl p.1) (J d p.1 (Std _ j)) =
      Lmark d (d.g p.1) (B (Fin.cast d.dim (Fin.castAdd d.P.dim j)))
    erw [edgeD]
    congr 1
    ext k
    erw [col]
    simp [Std,block]
  · intro j
    unfold around secondCol
    erw [bc,mc]
    change D d (d.j.incl p.2) (J d p.2 (Std _ j)) =
      Lmark d (d.g p.1) (B (Fin.cast d.dim (Fin.natAdd d.P.dim j)))
    erw [edgeD,← hp.2]
    congr 1
    ext k
    erw [col]
    simp only [Std,Pi.basisFun_apply,block,Matrix.of_apply,Fin.cast_cast,Fin.cast_eq_self,Fin.append_right]
  · unfold outer
    erw [atop]
    exact congrArg Neg.neg lv
  · intro j
    unfold around
    erw [ac]
    exact tangentDepth _ _ _
  · erw [ao,bo]
    have mo' : d.sm.sign (d.f (d.j.incl p.1)) m = d.sb.sign (d.g p.1) B := by
      let s := fun y : d.M => d.sm.sign y m
      exact (congrArg s (d.edge p.1)).trans mo
    erw [mo',frameChange d.sb,hB]
    change chartSign d.sp p.1 * chartSign d.sp p.2 * _ = _
    unfold weight
    ring

private theorem intertwine {p q : d.P × d.P} (a : FaceFrames d p) (b : FaceFrames d q) :
    let S := (frameMap a.left b.left).toContinuousLinearMap.prodMap
      (frameMap a.right b.right).toContinuousLinearMap
    let T := (frameMap a.target b.target).toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
    T.comp ((A d (face d p)).prod (depth d)) =
      ((A d (face d q)).prod (depth d)).comp S := by
  intro S T
  let L := (frameMap a.left b.left).toContinuousLinearMap
  let R' := (frameMap a.right b.right).toContinuousLinearMap
  let U := (frameMap a.target b.target).toContinuousLinearMap
  let P : E d.X.dim →L[ℝ] ℝ := ContinuousLinearMap.proj (lastIdx d)
  have hL : U.comp (D d (d.j.incl p.1)) = (D d (d.j.incl q.1)).comp L := by
    apply ContinuousLinearMap.coe_injective
    apply a.left.ext
    intro i
    change U (D d (d.j.incl p.1) (a.left i)) = D d (d.j.incl q.1) (frameMap a.left b.left (a.left i))
    rw [frameMap_apply]
    obtain ⟨j,rfl⟩ := (finCongr d.j.dim.symm).surjective i
    cases j using Fin.cases with
    | zero =>
      change U (D d (d.j.incl p.1) (a.left (outer d))) = D d (d.j.incl q.1) (b.left (outer d))
      rw [a.leftTop,b.leftTop]
      exact frameMap_apply _ _ _
    | succ k =>
      change U (D d (d.j.incl p.1) (a.left (around d k))) = D d (d.j.incl q.1) (b.left (around d k))
      rw [a.leftCol,b.leftCol]
      exact frameMap_apply _ _ _
  have hR : U.comp (D d (d.j.incl p.2)) = (D d (d.j.incl q.2)).comp R' := by
    apply ContinuousLinearMap.coe_injective
    apply a.right.ext
    intro i
    change U (D d (d.j.incl p.2) (a.right i)) = D d (d.j.incl q.2) (frameMap a.right b.right (a.right i))
    rw [frameMap_apply]
    obtain ⟨j,rfl⟩ := (finCongr d.j.dim.symm).surjective i
    cases j using Fin.cases with
    | zero =>
      change U (D d (d.j.incl p.2) (a.right (outer d))) = D d (d.j.incl q.2) (b.right (outer d))
      rw [a.rightTop,b.rightTop]
      exact frameMap_apply _ _ _
    | succ k =>
      change U (D d (d.j.incl p.2) (a.right (around d k))) = D d (d.j.incl q.2) (b.right (around d k))
      rw [a.rightCol,b.rightCol]
      exact frameMap_apply _ _ _
  have hP : P = P.comp L := by
    apply ContinuousLinearMap.coe_injective
    apply a.left.ext
    intro i
    change a.left i (lastIdx d) = frameMap a.left b.left (a.left i) (lastIdx d)
    rw [frameMap_apply]
    obtain ⟨j,rfl⟩ := (finCongr d.j.dim.symm).surjective i
    cases j using Fin.cases with
    | zero => exact a.level.trans b.level.symm
    | succ k => exact (a.flat k).trans (b.flat k).symm
  apply ContinuousLinearMap.ext
  intro v
  refine Prod.ext ?_ (DFunLike.congr_fun hP v.1)
  change U (D d (d.j.incl p.1) v.1 - D d (d.j.incl p.2) v.2) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) (DFunLike.congr_fun hL v.1) (DFunLike.congr_fun hR v.2)

private theorem faceSameness (j : Ref d) (hd : Generic d)
    {p q : d.P × d.P} (hp : p ∈ ends d) (hq : q ∈ ends d) :
    adjusted d j (face d p) (depth d) * weight d p =
      adjusted d j (face d q) (depth d) * weight d q := by
  obtain ⟨a⟩ := buildFrames hd hp
  obtain ⟨b⟩ := buildFrames hd hq
  have eq := relativeDet_change j _ _ _ _ (intertwine a b)
  have prodDet {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      (r : U →L[ℝ] U) (s : W →L[ℝ] W) :
      LinearMap.det (r.prodMap s).toLinearMap =
      LinearMap.det r.toLinearMap * LinearMap.det s.toLinearMap :=
    LinearMap.det_prodMap _ _
  rw [prodDet,prodDet,show (ContinuousLinearMap.id ℝ ℝ).toLinearMap = LinearMap.id by rfl,
    LinearMap.det_id,mul_one] at eq
  have nz {n : ℕ} (u v : Module.Basis (Fin n) ℝ (E n)) :
      (frameMap u v).toContinuousLinearMap.toLinearMap.det ≠ 0 := by
    rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot]
    exact (frameMap u v).injective
  have sg := (Intersections.sign_transfer eq (nz _ _) (nz _ _) (nz _ _)).2
    ((relativeDet_ne _ _).mpr (faceDepth hd hq).1)
  have left := frameTransfer d.sx (d.j.incl p.1) (d.j.incl q.1) a.left b.left
  have right := frameTransfer d.sx (d.j.incl p.2) (d.j.incl q.2) a.right b.right
  have tgt := frameTransfer d.sm (d.f (d.j.incl p.1)) (d.f (d.j.incl q.1)) a.target b.target
  erw [left,right,tgt] at sg
  rw [← a.ori,← b.ori]
  unfold adjusted
  rw [sg]
  simp only [face]
  have sq {X : Space} (o : GEO12.Orientation X) (u : X) :
      chartSign o u ^ 2 = 1 := signSq (o.sign u (Std X.dim))
  ring_nf
  simp only [sq,signSq,one_mul,mul_one]
end Frames

theorem regularComparison (d : Data) (hd : Generic d) : RegularComparison d := by
  intro b cb ib db p hp q hq ep eq
  obtain ⟨l,h⟩ := interiorLinear d hd (db 0)
  let j : Ref d := (ContinuousLinearEquiv.ofBijective ((A d (b 0)).prod l)
    (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)).symm
  have e := faceSameness j hd hp hq
  rw [boundarySigns j hd cb ib db hp hq ep eq,neg_mul,← mul_neg] at e
  have ne : adjusted d j (face d p) (depth d) ≠ 0 := by
    have nz (z : ℝ) : sign z ≠ 0 := by unfold sign; split <;> norm_num
    unfold adjusted chartSign
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nz _)) (nz _)
  exact (neg_eq_iff_eq_neg.mp (mul_left_cancel₀ ne e).symm)

theorem intervals : DoubleTraceIntervalsSpec.intervals :=
  ofRegularComparison regularComparison

end IndexGeometry.TOP08.DoubleTraceIntervals

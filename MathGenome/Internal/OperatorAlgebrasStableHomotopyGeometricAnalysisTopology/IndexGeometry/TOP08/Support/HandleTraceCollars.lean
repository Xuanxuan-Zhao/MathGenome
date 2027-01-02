import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SMixedLowerSwap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleTraceCollars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleTraceAssembly

/-!
# Aligning the two collars of a handle trace

We truncate each open rim band twice. On the compact frontier of the wider
exterior, both the given end collar and the cylinder can be read in the
ordinary product cylinder of a closed extension of the incoming body. The
comparison is supported off the side and fixes the whole base. Pulling it
back gives agreement of germs along the frontier, so the actual cylinder can
be used throughout the exterior. Compactness gives uniform widths, first
for the patched collars and then for the exact intersections.
-/

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Classical JointTopology HandleData Widen
open scoped unitInterval ContDiff
open private rim_cover from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
  {B : Atlas X (d+1)} {S : Set X} {T : Trace B S k q m}

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

structure TubeParam (C : AttachmentCharts T) (i : Fin m) where
  f : Rim k q × Time → T.N.X
  emb : IsEmbedding f
  smooth : ∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
      (charts T.N.smooth) f z
  start : ∀ z, z.2.val = 0 → f z = T.foot i (rim z.1)
  meet : ∀ z, f z ∈ range (T.foot i) ↔ z.2.val = 0
  cover : C.tube i = range (T.foot i) ∪ range f

namespace TubeParam
variable {C : AttachmentCharts T} {i : Fin m} (P : TubeParam C i)
    {r : ℝ} (hr : r ∈ Ioo 0 1)
def block := range (T.foot i) ∪ range (P.f ∘ shorten hr)

theorem mem (z) : P.f z ∈ P.block hr ↔ z.2.val ≤ r := by
  rw [block, mem_union, P.meet,range_comp,P.emb.injective.mem_set_image]
  constructor
  · rintro (h|⟨w,rfl⟩)
    · exact h.le.trans hr.1.le
    exact mul_le_of_le_one_right hr.1.le w.2.property.2
  intro h
  refine Or.inr ⟨(z.1,⟨z.2.val/r,div_nonneg z.2.property.1 hr.1.le,
    (div_le_one hr.1).mpr h⟩), Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hr.1.ne'))⟩

theorem inner (z : Rim k q × Time) (hz : z.2.val < r) : P.f z ∈ interior (P.block hr) := by
  have op : IsOpen {p : Rim k q × Time | p.2.val < r} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨U,o,e⟩ := P.emb.isInducing.isOpen_iff.mp op
  have sub : C.tube i ∩ U ⊆ P.block hr := by
    rintro x ⟨a,b⟩
    rw [P.cover] at a
    rcases a with h|⟨p,rfl⟩
    · exact Or.inl h
    have h : p ∈ P.f ⁻¹' U := b
    rw [e] at h
    exact (P.mem hr p).mpr (le_of_lt h)
  exact interior_maximal sub ((C.room i).1.inter o)
    ⟨by rw [P.cover]; exact Or.inr ⟨z,rfl⟩,show z ∈ P.f ⁻¹' U by rwa [e]⟩

theorem band : ∃ D : BandData T.N (T.foot i) (C.tube i), D.b = P.f ∘ shorten hr := by
  let := T.N.smooth.topologicalManifold.hausdorff
  obtain ⟨E⟩ := enlarge T C.dim
  have foot : range (T.foot i) ⊆ interior (P.block hr) := by
    intro x h
    rcases rim_cover E i P.f P.start h with a|⟨z,rfl⟩
    · exact interior_mono subset_union_left a
    exact P.inner hr z (((P.meet z).mp h).trans_lt hr.1)
  let b := P.f ∘ shorten hr
  have emb : IsEmbedding b := P.emb.comp (shorten_emb hr)
  refine ⟨⟨b,emb,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro z n s g x e
    exact (shorten_smooth hr z n s g x e).trans (P.smooth _ n s _ x rfl)
  · exact fun z => P.start _ (by simp [shorten])
  · intro z
    rw [show b z = P.f (shorten hr z) from rfl,P.meet]
    change r*z.2.val = 0 ↔ z.2 = 0
    rw [mul_eq_zero,or_iff_right hr.1.ne']
    exact ⟨fun h => Subtype.ext h,fun h => by simp [h]⟩
  · rw [P.cover,range_comp]
    exact (image_subset_range _ _).trans subset_union_right
  have cl : IsClosed (P.block hr) := (isCompact_range (T.framed i).1.continuous).isClosed.union
    (isCompact_range emb.continuous).isClosed
  ext x
  constructor
  · intro hx
    rcases cl.closure_subset hx.1 with h|⟨z,rfl⟩
    · exact (hx.2 (foot h)).elim
    have top : z.2 = 1 := by
      by_contra ne
      exact hx.2 (P.inner hr (shorten hr z) (mul_lt_of_lt_one_right hr.1
        (lt_of_le_of_ne z.2.property.2 (fun e => ne (Subtype.ext e)))))
    exact ⟨z.1,congrArg b (Prod.ext rfl top.symm)⟩
  rintro ⟨z,rfl⟩
  refine ⟨subset_closure (Or.inr ⟨_,rfl⟩),?_⟩
  let t : Time := ⟨r,hr.1.le,hr.2⟩
  have eq : b (z,1) = P.f (z,t) := congrArg P.f (Prod.ext rfl (Subtype.ext (mul_one r)))
  change b (z,1) ∉ interior (P.block hr)
  rw [eq]
  intro h
  obtain ⟨u,l,v⟩ := exists_between hr.2
  have ht : t ∈ closure (Ioi t) := by
    rw [closure_Ioi' (show (Ioi t).Nonempty from ⟨⟨u,hr.1.le.trans l.le,v⟩,l⟩)]
    exact self_mem_Ici
  have co : Continuous (fun s : Time => P.f (z,s)) := P.emb.continuous.comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨w,hw,lt⟩ := mem_closure_iff.mp ht _ (isOpen_interior.preimage co) h
  exact (not_lt_of_ge ((P.mem hr (z,w)).mp (interior_subset hw))) lt

theorem enclose (K : Set T.N.X) (cp : IsCompact K) (sub : K ⊆ C.tube i) :
    ∃ r : ℝ, ∃ hr : r ∈ Ioo 0 1, K ⊆ interior (P.block hr) := by
  obtain ⟨E⟩ := enlarge T C.dim
  let D := K \ interior (range (T.foot i))
  have incl : D ⊆ range P.f := by
    intro x h
    have a := sub h.1
    rw [P.cover] at a
    exact a.elim (fun b => (rim_cover E i P.f P.start b).resolve_left h.2) id
  have compact := P.emb.isInducing.isCompact_preimage' (cp.diff isOpen_interior) incl
  obtain ⟨r,hr,small⟩ : ∃ r ∈ Ioo (0:ℝ) 1, ∀ p ∈ P.f ⁻¹' D, p.2.val < r := by
    by_cases h : (P.f ⁻¹' D).Nonempty
    · obtain ⟨p,hp,ma⟩ := compact.exists_isMaxOn h
        (show Continuous (fun p : Rim k q × Time => p.2.val) by fun_prop).continuousOn
      obtain ⟨r,l,u⟩ := exists_between p.2.property.2
      exact ⟨r,⟨p.2.property.1.trans_lt l,u⟩,fun z hz => (ma hz).trans_lt l⟩
    exact ⟨1/2,by constructor <;> norm_num,fun p hp => (h ⟨p,hp⟩).elim⟩
  refine ⟨r,hr,fun x hx => ?_⟩
  by_cases h : x ∈ interior (range (T.foot i))
  · exact interior_mono subset_union_left h
  obtain ⟨p,rfl⟩ := incl (show x ∈ D from ⟨hx,h⟩)
  exact P.inner hr p (small p ⟨hx,h⟩)

end TubeParam

theorem assembleBands (C : AttachmentCharts T) (P : ∀ i, TubeParam C i)
    {r : Fin m → ℝ} (hr : ∀ i, r i ∈ Ioo 0 1) :
    ∃ F : T.Enlargement, ∀ i, F.band i = (P i).f ∘ shorten (hr i) ∧
      F.footprint i ⊆ C.tube i := by
  choose D eq using fun i => (P i).band (hr i)
  have sub (i) : range (T.foot i) ∪ range (D i).b ⊆ C.tube i :=
    union_subset (C.room i).2 (D i).small
  exact ⟨⟨fun i => (D i).b,fun i => (D i).emb,fun i => (D i).smooth,fun i => (D i).base,
    fun i => (D i).meets,fun i j h => (C.apart h).mono
      ((sub i).trans subset_closure) ((sub j).trans subset_closure),
    fun i => (C.inside i).mono_left ((D i).small.trans subset_closure),fun i => (D i).edge⟩,
    fun i => ⟨eq i,sub i⟩⟩

structure NestedBands (C : AttachmentCharts T) where
  F : T.Enlargement
  E : T.Enlargement
  zone : ∀ i z, T.cyl z ∈ closure (C.rimChart i).zone → z.1 ∈ interior (F.footprint i)
  nested : ∀ i, F.footprint i ⊆ interior (E.footprint i)
  tube : ∀ i, E.footprint i ⊆ C.tube i
  sub : E.outside ⊆ interior F.outside
  params : ∀ i, ∃ (P : TubeParam C i) (r s : ℝ) (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1),
    r < s ∧ F.band i = P.f ∘ shorten hr ∧ E.band i = P.f ∘ shorten hs

theorem nestedBands (C : AttachmentCharts T) : Nonempty (NestedBands C) := by
  let := T.compact
  let := T.N.smooth.topologicalManifold.hausdorff
  have avail (i) : Nonempty (TubeParam C i) := by
    obtain ⟨f,a,b,c,e,g⟩ := C.collared i
    exact ⟨⟨f,a,b,c,e,g⟩⟩
  let P := fun i => (avail i).some
  let K := fun i => Prod.fst '' (T.cyl ⁻¹' closure (C.rimChart i).zone)
  have cp (i) : IsCompact (K i) :=
    (isClosed_closure.preimage T.cylinder.continuous).isCompact.image continuous_fst
  choose r hr hK using fun i => (P i).enclose _ (cp i)
    (by rintro _ ⟨z,hz,rfl⟩; exact C.localize i z hz)
  choose s rs sl using fun i => exists_between (hr i).2
  have hs (i) : s i ∈ Ioo 0 1 := ⟨(hr i).1.trans (rs i),sl i⟩
  obtain ⟨F,hf⟩ := assembleBands C P hr
  obtain ⟨E,he⟩ := assembleBands C P hs
  have nest (i) : F.footprint i ⊆ interior (E.footprint i) := by
    rintro x (h|⟨z,rfl⟩)
    · exact foot_inside E i h
    rw [(hf i).1,Trace.Enlargement.footprint,(he i).1]
    exact (P i).inner (hs i) (shorten (hr i) z)
      ((mul_le_of_le_one_right (hr i).1.le z.2.property.2).trans_lt (rs i))
  refine ⟨⟨F,E,?_,nest,fun i => (he i).2,?_,fun i =>
    ⟨P i,r i,s i,hr i,hs i,rs i,(hf i).1,(he i).1⟩⟩⟩
  · intro i z hz
    rw [Trace.Enlargement.footprint,(hf i).1]
    exact hK i ⟨z,hz,rfl⟩
  have cl (i) : IsClosed (F.footprint i) :=
    (isCompact_range (T.framed i).1.continuous).isClosed.union
      (isCompact_range (F.emb i).continuous).isClosed
  exact (compl_subset_compl.mpr (iUnion_mono nest)).trans
    (interior_maximal (compl_subset_compl.mpr (iUnion_mono fun _ => interior_subset))
      (isClosed_iUnion_of_finite cl).isOpen_compl)

/-- Product agreement on an open part of the old level, oriented from either end. -/
def Straight (T : Trace B S k q m) (O : Set T.N.X) (V : ProductRegion X)
    (e : I ≃ₜ I) (a : ℝ) :=
  ∀ x ∈ O, ∃ y : ↥V.base, y.val = T.cyl (x,e 0) ∧
    ∀ t u : I, u.val = a*t.val → V.map (y,t) = T.cyl (x,e u)

theorem initialRange (e : I ≃ₜ I) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    range (e ∘ scaleTime ha) ∈ 𝓝 (e 0) := by
  rw [range_comp]
  apply e.isOpenMap.image_mem_nhds
  have nb : {s : I | s.val < a} ∈ 𝓝 (0:I) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (gt_mem_nhds ha.1)
  filter_upwards [nb] with s hs
  exact ⟨⟨s.val/a,div_nonneg s.property.1 ha.1.le,(div_le_one ha.1).mpr
    (show s.val < a from hs).le⟩,Subtype.ext (mul_div_cancel₀ _ ha.1.ne')⟩

variable [T2Space X]

/-- Exclude the compact image of all exterior times outside the open
part of the prescribed time interval. Injectivity then forces every
remaining point of the overlap onto its prescribed collar line. -/
theorem tightenEnd (F : T.Enlargement) {O : Set T.N.X} (buf : F.outside ⊆ O)
    {V : ProductRegion X} {Y : Set X} (endV : IsEnd B S Y T.region V)
    (cp : IsCompact Y) (e : I ≃ₜ I)
    (lin : ∀ a : ℝ, ∃ l : ℝ →ᵃ[ℝ] ℝ, ∀ t u : I, u.val = a*t.val →
      2*(e u).val-1 = l t.val)
    (level : ∀ z, T.cyl z ∈ Y → z.2 = e 0)
    {a : ℝ} (ha : a ∈ Ioo 0 (1/2)) (st : Straight T O V e a) :
    ∃ (U : ProductRegion X) (b : ℝ) (h : EndAgreement (exteriorProduct F) U),
      IsEnd B S Y T.region U ∧ b ∈ Ioo 0 (1/2) ∧ Straight T O U e b ∧
      (∀ t, (e.symm (h.time t)).val = b*t.val) ∧
      range (exteriorProduct F).map ∩ range U.map =
        range (fun z : ↥(exteriorProduct F).base × I => U.map (h.u z.1,z.2)) := by
  let := T.compact
  have co : IsCompact F.outside := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl.isCompact
  let : CompactSpace ↥F.outside := isCompact_iff_compactSpace.mp co
  let R := exteriorProduct F
  let : CompactSpace ↥R.base := (floorCoord F).compactSpace
  let j := fun x : ↥R.base => ((floorCoord F).symm x).val
  choose u hu eq using fun x : ↥R.base => st (j x) (buf ((floorCoord F).symm x).property)
  have eu : IsEmbedding u := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    rw [show Subtype.val ∘ u = T.cyl ∘ (fun x => (x,e 0)) ∘ j from funext hu]
    exact T.cylinder.comp ((isEmbedding_graph continuous_const).comp
      (IsEmbedding.subtypeVal.comp (floorCoord F).symm.isEmbedding))
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1,ha.2.trans (by norm_num)⟩
  let bad := R.map '' (Prod.snd ⁻¹' (interior (range (e ∘ scaleTime ha')))ᶜ)
  have cl : IsClosed bad := ((isOpen_interior.isClosed_compl.preimage
    continuous_snd).isCompact.image R.emb.continuous).isClosed
  have ok : V.base ⊆ badᶜ := by
    rw [endV.1]
    rintro _ hx ⟨z,hz,rfl⟩
    apply hz
    have et : z.2 = e 0 := level (j z.1,z.2) hx
    change z.2 ∈ interior _
    rw [et]
    exact mem_interior_iff_mem_nhds.mpr (initialRange e ha')
  obtain ⟨r,hr,into⟩ := shortenInto V (by rwa [endV.1]) cl.isOpen_compl ok
  let b := a*r
  have hb : b ∈ Ioo (0:ℝ) (1/2) :=
    ⟨mul_pos ha.1 hr.1,(mul_lt_of_lt_one_right ha.1 hr.2).trans ha.2⟩
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,hb.2.trans (by norm_num)⟩
  obtain ⟨l,hl⟩ := lin b
  have agree (x : ↥R.base) (t : I) :
      (shortened V hr).map (u x,t) = R.map (x,e (scaleTime hb' t)) :=
    eq x (scaleTime hr t) _ (mul_assoc a r t.val)
  let h : EndAgreement R (shortened V hr) :=
    ⟨u,eu,e ∘ scaleTime hb',l,fun t => hl t _ rfl,agree,by
      intro z hz
      have hz' : R.map z ∈ V.base := hz
      rw [endV.1] at hz'
      have et : z.2 = e 0 := level (j z.1,z.2) hz'
      rw [et]
      exact initialRange e hb'⟩
  refine ⟨shortened V hr,b,h,shortEnd endV hr,hb,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,maps⟩ := st x hx
    exact ⟨y,hy,fun t v hv => maps (scaleTime hr t) v (hv.trans (mul_assoc a r t.val))⟩
  · intro t
    change (e.symm (e (scaleTime hb' t))).val = _
    rw [e.symm_apply_apply]
    rfl
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨x,t⟩,rfl⟩,⟨⟨y,s⟩,hy⟩⟩
    have mem : t ∈ interior (range (e ∘ scaleTime ha')) := by
      by_contra hn
      exact into ⟨(y,s),hy⟩ ⟨(x,t),hn,rfl⟩
    obtain ⟨v,rfl⟩ := interior_subset mem
    have ey : y = u x := congrArg Prod.fst (V.emb.injective (hy.trans (eq x v _ rfl).symm))
    subst y
    exact ⟨(x,s),hy⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  exact ⟨⟨(x,h.time t),(h.agree _ _).symm⟩,mem_range_self _⟩

/-- The remaining geometric problem before cutting to exact overlaps. -/
def StraightEnds (F : T.Enlargement) : Prop :=
  ∃ O : Set T.N.X, IsOpen O ∧ F.outside ⊆ O ∧
    (∀ i, Disjoint O (range (T.foot i))) ∧
    (∃ L a, IsEnd B S T.low T.region L ∧ a ∈ Ioo 0 (1/2) ∧
      Straight T O L (Homeomorph.refl I) a) ∧
    ∃ U b, IsEnd B S T.high T.region U ∧ b ∈ Ioo 0 (1/2) ∧
      Straight T O U unitInterval.symmHomeomorph b

theorem NestedBands.complete {C : AttachmentCharts T} (N : NestedBands C)
    (h : StraightEnds N.F) : Nonempty (TraceCollars C) := by
  let := T.compact
  let := C.H.compact
  obtain ⟨O,op,buf,off,⟨L,a,lo,ha,left⟩,U,b,hi,hb,right⟩ := h
  have lc : IsCompact T.low := isCompact_range
    (T.cylinder.continuous.comp (continuous_id.prodMk continuous_const))
  have uc : IsCompact T.high := C.H.image ▸ isCompact_range C.H.emb.continuous
  obtain ⟨V,r,p,hV,hr,hp,tp,ip⟩ := tightenEnd N.F buf lo lc (Homeomorph.refl I)
    (by
      intro c
      refine ⟨(2*c) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1,?_⟩
      intro t u hu
      change 2*u.val-1 = 2*c*t.val-1
      rw [hu,mul_assoc])
    (by
      rintro z ⟨x,hx⟩
      exact congrArg Prod.snd (T.cylinder.injective hx.symm)) ha left
  obtain ⟨W,s,q',hW,hs,hq,tq,iq⟩ := tightenEnd N.F buf hi uc unitInterval.symmHomeomorph
    (by
      intro c
      refine ⟨AffineMap.const ℝ ℝ 1 - (2*c) • AffineMap.id ℝ ℝ,?_⟩
      intro t u hu
      change 2*(1-u.val)-1 = 1-2*c*t.val
      rw [hu]
      ring)
    (fun _ hz => by rw [highTime hz]; exact unitInterval.symm_zero.symm) hb right
  refine ⟨⟨N.F,N.E,N.zone,N.nested,N.tube,N.sub,?_,V,W,hV,hW,O,op,buf,off,r,s,hr,hs,
    ?_,p,q',tp,?_,ip,iq⟩⟩
  · intro i
    obtain ⟨P,u,v,hu,hv,lt,e,f⟩ := N.params i
    exact ⟨P.f,P.emb,P.smooth,P.start,P.meet,P.cover,u,v,hu.1,lt,hv.2,
      congrFun e,congrFun f⟩
  · intro x hx t
    obtain ⟨y,hy,map⟩ := hp x hx
    obtain ⟨z,hz,rev⟩ := hq x hx
    refine ⟨⟨y,hy,map t⟩,z,?_,?_⟩
    · simpa using hz
    intro u hu
    have e : (unitInterval.symm u).val = s*t.val := by
      rw [unitInterval.coe_symm_eq,hu,sub_sub_cancel]
    simpa using rev t _ e
  intro t
  have e : 1-(q'.time t).val = s*t.val := tq t
  rw [← e,sub_sub_cancel]

theorem rimlessTraceCollars (C : AttachmentCharts T) (empty : IsEmpty (Rim k q)) :
    Nonempty (TraceCollars C) := by
  obtain ⟨N⟩ := nestedBands C
  apply N.complete
  let O := (⋃ i, range (T.foot i))ᶜ
  let := T.N.smooth.topologicalManifold.hausdorff
  have op : IsOpen O := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (T.framed i).1.continuous).isClosed).isOpen_compl
  have out : N.F.outside ⊆ O :=
    compl_subset_compl.mpr (iUnion_mono (foot_inside N.F))
  have miss (x) (hx : x ∈ O) : x ∉ ⋃ i, C.tube i := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨f,_,_,_,_,cover⟩ := C.collared i
    rw [cover] at hi
    rcases hi with h|⟨z,_⟩
    · exact hx (mem_iUnion.mpr ⟨i,h⟩)
    exact empty.false z.1
  obtain ⟨a,pos,sm,agree⟩ := C.exterior
  refine ⟨O,op,out,fun i => Set.disjoint_left.mpr (fun x hx h =>
    hx (mem_iUnion.mpr ⟨i,h⟩)),⟨C.start,a,C.bottom,⟨pos,sm⟩,?_⟩,
    C.finish,a,C.top,⟨pos,sm⟩,?_⟩
  · intro x hx
    obtain ⟨y,hy,_⟩ := (agree x (miss x hx) 0).1
    refine ⟨y,hy,fun t u hu => ?_⟩
    obtain ⟨z,hz,h⟩ := (agree x (miss x hx) t).1
    rw [show y = z from Subtype.ext (hy.trans hz.symm)]
    exact h _ hu
  intro x hx
  obtain ⟨y,hy,_⟩ := (agree x (miss x hx) 0).2
  refine ⟨y,by simpa using hy,fun t u hu => ?_⟩
  obtain ⟨z,hz,h⟩ := (agree x (miss x hx) t).2
  rw [show y = z from Subtype.ext (hy.trans hz.symm)]
  exact h _ (by change 1-u.val = _; rw [hu])

section Comparison
open JointTopology.CollarComparison SmoothManifolds
omit [T2Space X] in
/-- Retain the whole base pointwise during a comparison supported near a compact
part. The second summand records the restriction of each step to the base. -/
theorem fixedComparison {M : Body.{0} (d+1)} {kind : ModelKind}
    {A : Manifold d kind X} {i : X → M.X} (c j : HandleData.Collar A M i)
    (K : Set X) (ck : IsCompact K) (U : Set M.X) (op : IsOpen U) (sub : i '' K ⊆ U) :
    ∃ F : M.X → M.X, IsDiffeomorphism M.smooth M.smooth F ∧
      closure {y | F y ≠ y} ⊆ U ∧ (∀ x, F (i x) = i x) ∧
      ∀ x ∈ K, ∀ᶠ p : X × Height in 𝓝 (x,foot),
        F (atHeight c p.1 p.2.val) = atHeight j p.1 p.2.val := by
  let := M.smooth.topologicalManifold.hausdorff
  let H := path c j
  let Z := K ×ˢ ({foot} : Set Height)
  let L : Set ((X × Height) ⊕ X) := Sum.inl '' Z ∪ range Sum.inr
  let J := fun t => Sum.elim (H t) i
  have emb : IsEmbedding i := by
    rw [show i = c.j ∘ (fun x => (x,⟨0,le_rfl,c.pos⟩)) from funext fun x => (c.base x).symm]
    exact c.product.1.isEmbedding.comp (isEmbedding_graph continuous_const)
  have rel : Related M U L (J 0) (J 1) := by
    apply extendFamily J
    intro a
    have base (t) (x) : H t (x,foot) = i x := path_base c j _ _
    have reg (p) (hp : p ∈ Z) : ∀ᶠ q in 𝓝 p, RegularAt M H a q := by
      rcases p with ⟨x,s⟩
      rw [show s = foot from hp.2]
      exact path_regular c j x a
    have inj : InjOn (H a) Z := by
      rintro ⟨x,s⟩ ⟨_,hs⟩ ⟨y,t⟩ ⟨_,ht⟩ e
      rw [show s = foot from hs,show t = foot from ht,base,base] at e
      exact Prod.ext (emb.injective e) ((show s = foot from hs).trans (Eq.symm ht))
    have cz : IsCompact Z := ck.prod isCompact_singleton
    have ct (p) (hp : p ∈ Z) : ContinuousAt (H a) p := (reg p hp).self_of_nhds.1.le
    obtain ⟨D,od,zd,idD⟩ := inj.exists_isOpen_superset cz ct
      fun p hp => (reg p hp).self_of_nhds.2.1
    let V := D ∩ interior {q | RegularAt M H a q}
    have ov : IsOpen V := od.inter isOpen_interior
    have zv : Z ⊆ V := fun p hp => ⟨zd hp,mem_interior_iff_mem_nhds.mpr (reg p hp)⟩
    have rv (p) (hp : p ∈ V) : RegularAt M H a p :=
      (show interior {q | RegularAt M H a q} ⊆ _ from interior_subset) hp.2
    have oi : IsOpen (H a '' V) := by
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨p,hp,rfl⟩
      rw [← (rv p hp).1]
      exact image_mem_map (ov.mem_nhds hp)
    obtain ⟨W,ow,eq⟩ := emb.isInducing.isOpen_iff.mp
      (ov.preimage (show Continuous (fun x : X => (x,foot)) by fun_prop))
    have sw : i '' K ⊆ U ∩ W ∩ H a '' V := by
      rintro _ ⟨x,hx,rfl⟩
      have mem := zv (show (x,foot) ∈ Z from ⟨hx,rfl⟩)
      exact ⟨⟨sub ⟨x,hx,rfl⟩,show x ∈ i ⁻¹' W by rwa [eq]⟩,_,mem,base _ _⟩
    obtain ⟨η,hs,cs,small,R,oR,kR,one⟩ := Differential.fixedCutoff M.smooth (i '' K)
      _ (ck.image emb.continuous) ((op.inter ow).inter oi) sw
    let χ := fun x => (η x).val
    let f := fun (t : ℝ) (x : M.X) =>
      if h : x ∈ H a '' V then H (a.val + χ x * (t-a.val)) h.choose else x
    have form (p) (hp : p ∈ V) (t : ℝ) :
        f t (H a p) = H (a.val + χ (H a p) * (t-a.val)) p := by
      have h : H a p ∈ H a '' V := ⟨p,hp,rfl⟩
      dsimp only [f]
      rw [dite_eq_left h,idD h.choose_spec.1.1 hp.1 h.choose_spec.2]
    have fixed (t) (x) (h : x ∉ tsupport χ) : f t x = x := by
      by_cases hx : x ∈ H a '' V
      · obtain ⟨p,hp,rfl⟩ := hx
        have zero : χ (H a p) = 0 := by
          by_contra hn
          exact h (subset_closure (show H a p ∈ Function.support χ from hn))
        simp [form p hp,zero]
      exact dite_eq_right hx
    refine ⟨tsupport χ,f,cs,fun x hx => (small hx).1.1,?_,fixed,?_,?_⟩
    · intro x
      by_cases h : x ∈ H a '' V
      · obtain ⟨p,hp,rfl⟩ := h
        simp [form p hp]
      exact dite_eq_right h
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := (small hx).2
      exact (rv p hp).2.2 χ hs f ((ov.eventually_mem hp).mono form)
    apply Eventually.of_forall
    rintro t _ (⟨p,hp,rfl⟩|⟨x,rfl⟩)
    · rw [← IsOpenEmbedding.inl.map_nhds_eq]
      apply eventually_map.mpr
      have m : H a p ∈ R := by
        obtain ⟨x,s⟩ := p
        rw [show s = foot from hp.2,base]
        exact kR ⟨x,hp.1,rfl⟩
      filter_upwards [ov.mem_nhds (zv hp),ct p hp (oR.mem_nhds m)] with q hq hr
      change f t.val (H a q) = H t.val q
      have e : χ (H a q) = 1 := one _ hr
      simp [form q hq,e]
    rw [← IsOpenEmbedding.inr.map_nhds_eq]
    apply eventually_map.mpr
    apply Eventually.of_forall
    intro y
    change f t.val (i y) = i y
    by_cases h : i y ∈ tsupport χ
    · have hy : y ∈ i ⁻¹' W := (small h).1.2
      rw [eq] at hy
      rw [← base a.val y,form _ hy,base,base]
    exact fixed _ _ h
  obtain ⟨F,diff,supp,h⟩ := rel
  refine ⟨F,diff,supp,fun x => (h (.inr x) (Or.inr ⟨_,rfl⟩)).self_of_nhds,?_⟩
  intro x hx
  have e := h (.inl (x,foot)) (Or.inl ⟨(x,foot),⟨hx,rfl⟩,rfl⟩)
  filter_upwards [continuous_inl.continuousAt.eventually e,start_mem c j x] with p hp hm
  change F (path c j 0 p) = path c j 1 p at hp
  rwa [path_zero c j p hm,path_one] at hp
end Comparison

section Germs
variable {Y D : Set X} {g : ↥Y × I → X}
omit [T2Space X] in
lemma plot_eq {n l : ℕ} {A : Atlas X l} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    {f h : s → X} {x : s} (e : f =ᶠ[𝓝 x] h) :
    tests A s f x ↔ tests A s h x := by
  have aux {u v : s → X} (eq : u =ᶠ[𝓝 x] v) (p : tests A s u x) : tests A s v x := by
    refine ⟨p.1.congr eq,fun c hc hx => ?_⟩
    obtain ⟨U,o,m,F,sm,a⟩ := p.2 c hc (eq.eq_of_nhds.symm ▸ hx)
    exact ⟨U,o,m,F,sm,a.trans (eq.fun_comp _)⟩
  exact ⟨aux e,aux e.symm⟩

def EndPoint (B : Atlas X (d+1)) (S D : Set X) {Y : Set X}
    (g : ↥Y × I → X) (p : ↥Y × I) : Prop :=
  ContinuousAt g p ∧ g p ∈ D ∧ (g p ∈ S ↔ p.1.val ∈ S) ∧
    ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (f : s → ↥Y × I) (x : s),
      f x = p → ContinuousAt f x →
      (pair (restricted B Y) (ambient Subtype.val) s f x ↔ tests B s (g ∘ f) x)

/-- Data at time zero sufficient to obtain a uniform smooth collar. Only
continuous plots need checking locally, since the final map is an embedding. -/
structure EndGerm (B : Atlas X (d+1)) (S D : Set X) {Y : Set X}
    (g : ↥Y × I → X) (x : ↥Y) : Prop where
  base : g (x,0) = x.val
  localInj : ∃ U ∈ 𝓝 (x,(0:I)), InjOn g U
  near : ∀ U ∈ 𝓝 (x,(0:I)), g '' U ∈ nhdsWithin x.val D
  points : ∀ᶠ p in 𝓝 (x,(0:I)), EndPoint B S D g p

omit [T2Space X] in
theorem germChart {Z : Type} [TopologicalSpace Z] {a : Z → ↥Y × I} {b : Z → X}
    (oa : IsOpenEmbedding a) (eb : IsEmbedding b)
    (sub : range b ⊆ D) (side : ∀ z, b z ∈ S ↔ (a z).1.val ∈ S)
    (sm : ∀ n (s : Set (SmoothManifolds.ModelData.Euclidean n)) (f : s → Z) (x : s),
      pair (restricted B Y) (ambient Subtype.val) s (a ∘ f) x ↔ tests B s (b ∘ f) x)
    {z : Z} {y : ↥Y} (az : a z = (y,0)) (bz : b z = y.val)
    (near : range b ∈ nhdsWithin y.val D) (eq : g ∘ a =ᶠ[𝓝 z] b) :
    EndGerm B S D g y := by
  have co (p) (hp : g ∘ a =ᶠ[𝓝 p] b) : ContinuousAt g (a p) := by
    change Tendsto g (𝓝 (a p)) _
    rw [← oa.map_nhds_eq,tendsto_map'_iff]
    exact (show ContinuousAt (g ∘ a) p from eb.continuous.continuousAt.congr hp.symm)
  refine ⟨az ▸ (show g (a z) = y.val from eq.eq_of_nhds.trans bz),?_,?_,?_⟩
  · refine ⟨a '' {p | g (a p) = b p},az ▸ oa.isOpenMap.image_mem_nhds eq,?_⟩
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ e
    exact congrArg a (eb.injective ((Eq.symm hp).trans (e.trans hq)))
  · intro U hU
    have h : a ⁻¹' U ∈ 𝓝 z := oa.continuous.continuousAt (by rwa [az])
    have nb := eb.isInducing.image_mem_nhdsWithin (inter_mem h eq)
    rw [bz] at nb
    apply mem_of_superset (nhdsWithin_le_of_mem near nb)
    rintro _ ⟨p,⟨hp,ep⟩,rfl⟩
    exact ⟨a p,hp,ep⟩
  rw [← az,← oa.map_nhds_eq]
  apply eventually_map.mpr
  filter_upwards [eventually_eventually_nhds.mpr eq] with p hp
  have ep : g (a p) = b p := hp.self_of_nhds
  refine ⟨co p hp,ep.symm ▸ sub (mem_range_self p),by rw [ep]; exact side p,?_⟩
  intro n s f x fx cf
  let : Nonempty Z := ⟨p⟩
  let l := Function.invFun (α := Z) a
  have lift : a ∘ l ∘ f =ᶠ[𝓝 x] f := by
    filter_upwards [cf (oa.isOpen_range.mem_nhds (show f x ∈ range a from ⟨p,fx.symm⟩))]
      with t ht
    exact Function.invFun_eq ht
  have cl : Tendsto (l ∘ f) (𝓝 x) (𝓝 p) := oa.isInducing.tendsto_nhds_iff.mpr
    ((show Tendsto f (𝓝 x) (𝓝 (a p)) by rw [← fx]; exact cf).congr' lift.symm)
  have pe : pair (restricted B Y) (ambient Subtype.val) s (a ∘ l ∘ f) x ↔
      pair (restricted B Y) (ambient Subtype.val) s f x := by
    refine and_congr (plot_eq (lift.fun_comp (fun u => u.1.val))) ?_
    unfold ambient
    have et := lift.fun_comp (fun u => u.2.val)
    exact ⟨fun ⟨U,o,m,h,d,e⟩ => ⟨U,o,m,h,d,e.trans et⟩,
      fun ⟨U,o,m,h,d,e⟩ => ⟨U,o,m,h,d,e.trans et.symm⟩⟩
  exact pe.symm.trans ((sm n s (l ∘ f) x).trans
    (plot_eq ((show g ∘ a ∘ l ∘ f =ᶠ[𝓝 x] b ∘ l ∘ f from cl.eventually hp).symm.trans (lift.fun_comp g))))

omit [T2Space X] in
theorem oldGerm {V : ProductRegion X} (h : IsEnd B S Y D V) (x : ↥V.base)
    {g : ↥V.base × I → X} (e : g =ᶠ[𝓝 (x,0)] V.map) : EndGerm B S D g x :=
  germChart IsOpenEmbedding.id V.emb h.2.2.1 h.2.2.2.2
    (fun n s f z => h.2.1 _ n s f z rfl) rfl (V.zero x)
    (h.2.2.2.1 _ (h.1.subset x.property)) e

theorem uniformEnd (cp : IsCompact Y) (H : ∀ x, EndGerm B S D g x) :
    ∃ (V : ProductRegion X) (r : ℝ) (_hr : r ∈ Ioo 0 (1/2)), IsEnd B S Y D V ∧
      ∀ x : ↥Y, ∃ y : ↥V.base, y.val = x.val ∧ ∀ t u : I, u.val = r*t.val →
        V.map (y,t) = g (x,u) := by
  let : CompactSpace ↥Y := isCompact_iff_compactSpace.mp cp
  let K := (univ : Set ↥Y) ×ˢ ({0} : Set I)
  have ck : IsCompact K := isCompact_univ.prod isCompact_singleton
  have inj : InjOn g K := by
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,u⟩ ⟨_,hu⟩ e
    rw [show t = 0 from ht,show u = 0 from hu,(H x).base,(H y).base] at e
    exact Prod.ext (Subtype.ext e) ((show t = 0 from ht).trans (Eq.symm hu))
  have pts (z) (hz : z ∈ K) : ∀ᶠ p in 𝓝 z, EndPoint B S D g p := by
    obtain ⟨x,t⟩ := z
    rw [show t = 0 from hz.2]
    exact (H x).points
  obtain ⟨U,op,ku,iu⟩ := inj.exists_isOpen_superset ck
    (fun z hz => (pts z hz).self_of_nhds.1) (by
      rintro ⟨x,t⟩ ⟨_,h⟩
      rw [show t = 0 from h]
      exact (H x).localInj)
  let A := {p | EndPoint B S D g p}
  obtain ⟨P,Q,_,oq,sp,sq,pq⟩ := generalized_tube_lemma
    (isCompact_univ (X := ↥Y)) (isCompact_singleton (x := (0:I)))
    (op.inter (isOpen_interior (s := A)))
    (subset_inter ku (fun z hz => mem_interior_iff_mem_nhds.mpr (pts z hz)))
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (oq.mem_nhds (sq (mem_singleton _)))
  obtain ⟨r,pr,lt⟩ := exists_between (lt_min he (show (0:ℝ) < 1/2 by norm_num))
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨pr,(lt_min_iff.mp lt).2.trans (by norm_num)⟩
  let j := Prod.map (id : ↥Y → ↥Y) (scaleTime hr)
  have je : IsEmbedding j := IsEmbedding.id.prodMap (scaleEmbedding hr)
  have inU (z) : j z ∈ U ∩ A := by
    have mem : scaleTime hr z.2 ∈ Q := by
      apply ball
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:I).val = (0:ℝ) from rfl,
        sub_zero,abs_of_nonneg (scaleTime hr z.2).property.1]
      exact (mul_le_of_le_one_right pr.le z.2.property.2).trans_lt (lt_min_iff.mp lt).1
    exact inter_subset_inter_right U interior_subset (pq (show j z ∈ P ×ˢ Q from
      ⟨sp (mem_univ _),mem⟩))
  have point (z) : EndPoint B S D g (j z) := (inU z).2
  have co : Continuous (g ∘ j) := continuous_iff_continuousAt.mpr fun z =>
    (point z).1.comp je.continuous.continuousAt
  have emb := (co.isClosedEmbedding (fun x y h => je.injective (iu (inU x).1 (inU y).1 h))).isEmbedding
  have zero (x) : (g ∘ j) (x,0) = x.val := by
    change g (x,scaleTime hr 0) = _
    rw [show scaleTime hr 0 = 0 from Subtype.ext (mul_zero _),(H x).base]
  refine ⟨⟨Y,g ∘ j,emb,zero⟩,r,⟨pr,(lt_min_iff.mp lt).2⟩,
    ⟨rfl,?_,?_,?_,fun z => (point z).2.2.1⟩,
    fun x => ⟨x,rfl,fun t u hu => congrArg (fun v => g (x,v)) (Subtype.ext hu.symm)⟩⟩
  · intro z n s f x hx
    have time : ambient Subtype.val s (Prod.snd ∘ f) x ↔
        ambient Subtype.val s (scaleTime hr ∘ Prod.snd ∘ f) x := by
      constructor
      · rintro ⟨O,o,m,h,d,e⟩
        exact ⟨O,o,m,fun u => r*h u,contDiffOn_const.mul d,e.mono fun _ he => congrArg (r * ·) he⟩
      rintro ⟨O,o,m,h,d,e⟩
      refine ⟨O,o,m,fun u => r⁻¹*h u,contDiffOn_const.mul d,?_⟩
      filter_upwards [e] with y hy
      change h y.val = r * (f y).2.val at hy
      rw [hy,inv_mul_cancel_left₀ pr.ne']
      rfl
    have test (cf : ContinuousAt f x) := (point (f x)).2.2.2 n s (j ∘ f) x rfl
      (je.continuous.continuousAt.comp cf)
    constructor
    · rintro ⟨l,t⟩
      have c1 : ContinuousAt (Prod.fst ∘ f) x := IsInducing.subtypeVal.continuousAt_iff.mpr l.1
      have c2 : ContinuousAt (Prod.snd ∘ f) x :=
        IsInducing.subtypeVal.continuousAt_iff.mpr (CollarComparison.scalar_cont t)
      exact (test (c1.prodMk_nhds c2)).mp ⟨l,time.mp t⟩
    intro h
    have u := (test (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h
    exact ⟨u.1,time.mpr u.2⟩
  · rintro _ ⟨z,rfl⟩
    exact (point z).2.1
  intro x hx
  have nb : range j ∈ 𝓝 ((⟨x,hx⟩ : ↥Y),(0:I)) := by
    have e := initialRange (Homeomorph.refl I) hr
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds e] with z hz
    obtain ⟨t,ht⟩ := hz
    exact ⟨(z.1,t),Prod.ext rfl ht⟩
  exact (range_comp g j).symm ▸ (H ⟨x,hx⟩).near _ nb
end Germs

open SmoothManifolds.ModelData
abbrev Short (r : ℝ) := Ico (0:ℝ) r
def origin {r : ℝ} (p : 0 < r) : Short r := ⟨0,le_rfl,p⟩
def includeTime {r : ℝ} (lt : r < 1) (t : Short r) : I :=
  ⟨t.val,t.property.1,(t.property.2.trans lt).le⟩

theorem includeOpen {r : ℝ} (lt : r < 1) : IsOpenEmbedding (includeTime lt) := by
  have e : IsEmbedding (includeTime lt) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  refine ⟨e,?_⟩
  rw [show range (includeTime lt) = {t : I | t.val < r} from ?_]
  · exact isOpen_lt continuous_subtype_val continuous_const
  ext t
  exact ⟨by rintro ⟨s,rfl⟩; exact s.property.2,fun h =>
    ⟨⟨t.val,t.property.1,h⟩,Subtype.ext rfl⟩⟩

open CollarComparison SmoothManifolds in
omit [T2Space X] in
theorem adjustPatch {M : Body.{0} (d+1)} {kind : SmoothManifolds.ModelKind}
    {A : Manifold d kind X} {i : X → M.X}
    {r : ℝ} (pr : 0 < r) (c j : X × Short r → M.X)
    (hc : openProduct (pair (charts A) (ambient Subtype.val)) (charts M.smooth) c)
    (hj : openProduct (pair (charts A) (ambient Subtype.val)) (charts M.smooth) j)
    (bc : ∀ x, c (x,origin pr) = i x) (bj : ∀ x, j (x,origin pr) = i x)
    (ic : ∀ p, c p ∈ boundary M.smooth ↔ p.2.val = 0)
    (ij : ∀ p, j p ∈ boundary M.smooth ↔ p.2.val = 0)
    {K W : Set X} (ck : IsCompact K) (ow : IsOpen W) (kw : K ⊆ W) :
    ∃ l : X × Short r → X × Short r, IsOpenEmbedding l ∧
      (∀ x, l (x,origin pr) = (x,origin pr)) ∧
      (∀ z, z.1 ∉ W → l z = z) ∧
      (∀ x ∈ K, c ∘ l =ᶠ[𝓝 (x,origin pr)] j) ∧
      ∀ z, matchesAt (pair (charts A) (ambient Subtype.val))
        (pair (charts A) (ambient Subtype.val)) l z := by
  let C : HandleData.Collar A M i := ⟨r,pr,c,bc,ic,hc⟩
  let J : HandleData.Collar A M i := ⟨r,pr,j,bj,ij,hj⟩
  obtain ⟨F,diff,supp,fix,agree⟩ := fixedComparison C J K ck _
    (hc.1.isOpenMap _ (ow.preimage (continuous_fst (Y := ↥(Short r)))))
    (by rintro _ ⟨x,hx,rfl⟩; exact ⟨(x,origin pr),kw hx,bc x⟩)
  obtain ⟨G,sg,left,right⟩ := diff.2
  let H : M.X ≃ₜ M.X := ⟨⟨F,G,left,right⟩,continuous_iff_continuousAt.mpr fun x =>
    (diff.1 x).1,continuous_iff_continuousAt.mpr fun x => (sg x).1⟩
  have inside (z) : F (c z) ∈ range c := by
    by_cases h : F (c z) = c z
    · rw [h]; exact mem_range_self _
    by_contra out
    have e : F (F (c z)) = F (c z) := by
      by_contra ne
      obtain ⟨w,_,eq⟩ := supp (subset_closure ne)
      exact out ⟨w,eq⟩
    exact h (left.injective e)
  choose l el using inside
  have eq : c ∘ l = F ∘ c := funext el
  refine ⟨l,IsOpenEmbedding.of_comp _ hc.1 (by rw [eq]; exact H.isOpenEmbedding.comp hc.1),?_,?_,?_,?_⟩
  · intro x
    exact hc.1.injective ((el _).trans (by rw [bc,fix]))
  · intro z hz
    apply hc.1.injective
    rw [el]
    by_contra ne
    obtain ⟨w,hw,ew⟩ := supp (subset_closure ne)
    exact hz (hc.1.injective ew ▸ (show w.1 ∈ W from hw))
  · intro x hx
    let a := fun z : X × Short r => (z.1,(⟨z.2.val,z.2.property.1⟩ : Height))
    have ca : Continuous a := continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have ht : Tendsto a (𝓝 (x,origin pr)) (𝓝 (x,foot)) := ca.continuousAt
    rw [eq]
    filter_upwards [ht.eventually (agree x hx)] with z hz
    change F (atHeight C z.1 z.2.val) = atHeight J z.1 z.2.val at hz
    rw [atHeight,atHeight,dite_eq_left (show z.2.val ∈ Ico 0 C.width from z.2.property),
      dite_eq_left (show z.2.val ∈ Ico 0 J.width from z.2.property)] at hz
    exact hz
  intro z n s f x _
  have h := (hc.2 _ n s f x rfl).trans (DGlue.diffeoPlots diff (c ∘ f) x)
  rw [← Function.comp_assoc F,← eq] at h
  exact h.trans (hc.2 _ n s (l ∘ f) x rfl).symm

def freeBase (T : Trace B S k q m) := (⋃ i, range (T.foot i))ᶜ

omit [T2Space X] in
theorem freeOpen (T : Trace B S k q m) : IsOpen (freeBase T) := by
  let := T.N.smooth.topologicalManifold.hausdorff
  exact (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (T.framed i).1.continuous).isClosed).isOpen_compl

structure OrientedEnd (T : Trace B S k q m) (V : ProductRegion X) (e : I ≃ₜ I) : Prop where
  endV : IsEnd B S V.base T.region V
  compact : IsCompact V.base
  time : ∀ z, T.cyl z ∈ V.base → z.2 = e 0
  land : ∀ x ∈ freeBase T, T.cyl (x,e 0) ∈ V.base
  plots : ∀ t, matchesAt (ambient Subtype.val) (ambient Subtype.val) e t

namespace OrientedEnd
variable {V : ProductRegion X} {e : I ≃ₜ I} (H : OrientedEnd T V e)
  {U : Set T.N.X} (su : U ⊆ freeBase T)

def cylinder (T : Trace B S k q m) (e : I ≃ₜ I) (U : Set T.N.X) (p : ↥U × I) :=
  T.cyl (p.1.val,e p.2)

omit [T2Space X] in
theorem cylEmb (T : Trace B S k q m) (e : I ≃ₜ I) (U : Set T.N.X) :
    IsEmbedding (cylinder T e U) :=
  T.cylinder.comp (IsEmbedding.subtypeVal.prodMap e.isEmbedding)

theorem cylNear (e : I ≃ₜ I) (op : IsOpen U) (su : U ⊆ freeBase T)
    (x : ↥U) : range (cylinder T e U) ∈ nhdsWithin (T.cyl (x.val,e 0)) T.region := by
  have miss : T.cyl (x.val,e 0) ∉ ⋃ i, range (T.disk i) := by
    intro h
    obtain ⟨i,z,eq⟩ := mem_iUnion.mp h
    obtain ⟨w,hw,_⟩ := (T.glue i _ _).mp eq.symm
    exact su x.property (mem_iUnion.mpr ⟨i,w,congrArg Prod.fst hw.symm⟩)
  have opD := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (T.disks i).continuous).isClosed).isOpen_compl
  obtain ⟨O,o,eq⟩ := T.cylinder.isInducing.isOpen_iff.mp (op.preimage continuous_fst)
  have mem : T.cyl (x.val,e 0) ∈ O := show (x.val,e 0) ∈ T.cyl ⁻¹' O by
    rw [eq]; exact x.property
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds mem),
    mem_nhdsWithin_of_mem_nhds (opD.mem_nhds miss),self_mem_nhdsWithin] with y hy hd hr
  obtain ⟨z,rfl⟩ := hr.resolve_right hd
  have hz : z ∈ T.cyl ⁻¹' O := hy
  rw [eq] at hz
  exact ⟨(⟨z.1,hz⟩,e.symm z.2),congrArg T.cyl (Prod.ext rfl (e.apply_symm_apply _))⟩

def base (H : OrientedEnd T V e) (su : U ⊆ freeBase T) (x : ↥U) : ↥V.base :=
  ⟨_,H.land _ (su x.property)⟩

theorem baseOpen (op : IsOpen U) : IsOpenEmbedding (H.base su) := by
  have emb : IsEmbedding (H.base su) := IsEmbedding.subtypeVal.of_comp_iff.mp
    (T.cylinder.comp ((isEmbedding_graph continuous_const).comp IsEmbedding.subtypeVal))
  refine ⟨emb,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  have ct : Tendsto (Subtype.val : ↥V.base → X) (𝓝 (H.base su x))
      (nhdsWithin (T.cyl (x.val,e 0)) T.region) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,?_⟩
    exact Eventually.of_forall fun z => H.endV.2.2.1 ⟨(z,0),V.zero z⟩
  filter_upwards [ct (cylNear e op su x)] with z hz
  obtain ⟨p,hp⟩ := hz
  change T.cyl (p.1.val,e p.2) = z.val at hp
  have time : e p.2 = e 0 := H.time (p.1.val,e p.2) (hp.symm ▸ z.property)
  exact ⟨p.1,Subtype.ext ((congrArg (fun t => T.cyl (p.1.val,t)) time.symm).trans hp)⟩

abbrev subPlots (T : Trace B S k q m) (U : Set T.N.X) : Plots ↥U :=
  fun s f x => charts T.N.smooth s (Subtype.val ∘ f) x

include H in
omit [T2Space X] in
theorem cylPlots (su : U ⊆ freeBase T) (z) :
    matchesAt (pair (subPlots T U) (ambient Subtype.val)) (tests B) (cylinder T e U) z := by
  intro n s f x _
  exact (and_congr Iff.rfl (H.plots _ n s (Prod.snd ∘ f) x rfl)).trans
    (T.product _ (su (f x).1.property) n s (fun p => ((f p).1.val,e (f p).2)) x rfl)

omit [T2Space X] in
theorem basePlots (x) : matchesAt (subPlots T U) (restricted B V.base) (H.base su) x := by
  intro n s f p _
  have h := H.cylPlots su _ n s (fun t => (f t,0)) p rfl
  have c : ambient Subtype.val s (fun _ => (0:I)) p :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,.rfl⟩
  exact (and_iff_left c).symm.trans h

theorem exteriorGerm (op : IsOpen U) {g : ↥V.base × I → X} (x : ↥U)
    (h : g ∘ Prod.map (H.base su) id =ᶠ[𝓝 (x,0)] cylinder T e U) :
    EndGerm B S T.region g (H.base su x) := by
  refine germChart ((H.baseOpen su op).prodMap IsOpenEmbedding.id) (cylEmb T e U)
    ?_ ?_ ?_ (z := (x,0)) rfl rfl (cylNear e op su x) h
  · rintro _ ⟨p,rfl⟩
    exact Or.inl ⟨_,rfl⟩
  · exact fun z => (T.fixed (z.1.val,e z.2)).trans (T.fixed (z.1.val,e 0)).symm
  intro n s f t
  exact (and_congr (H.basePlots su _ n s (Prod.fst ∘ f) t rfl).symm Iff.rfl).trans
    (H.cylPlots su _ n s f t rfl)

def working (T : Trace B S k q m) := freeBase T \ boundary T.N.smooth

omit [T2Space X] in
theorem workOpen (T : Trace B S k q m) : IsOpen (working T) :=
  (freeOpen T).sdiff (SmoothManifolds.isClosed_intrinsicBoundary _)

def coord (H : OrientedEnd T V e) (su : U ⊆ freeBase T) {r : ℝ} (lt : r < 1) :=
  Prod.map (H.base su) (includeTime lt)

theorem coordOpen (op : IsOpen U) {r : ℝ} (lt : r < 1) :
    IsOpenEmbedding (H.coord su lt) := (H.baseOpen su op).prodMap (includeOpen lt)

omit [T2Space X] in
theorem coordPlot {r : ℝ} (lt : r < 1) (z) :
    matchesAt (pair (subPlots T U) (ambient Subtype.val))
      (tests B) (V.map ∘ H.coord su lt) z := by
  intro n s f x _
  exact (and_congr (H.basePlots su _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
    (H.endV.2.1 _ n s (H.coord su lt ∘ f) x rfl)

omit [T2Space X] in
theorem core {R D : Set X} {x : X} (h : R ∈ nhdsWithin x D) :
    ∀ᶠ y in 𝓝 x, R ∈ nhdsWithin y D := by
  obtain ⟨A,a,b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨O,s,o,m⟩ := mem_nhds_iff.mp a
  exact (o.eventually_mem m).mono fun y hy =>
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨O,o.mem_nhds hy,(inter_subset_inter_left D s).trans b⟩

def good (T : Trace B S k q m) (V : ProductRegion X) (e : I ≃ₜ I) (y : X) :=
  range V.map ∈ nhdsWithin y T.region ∧
  ∃ p, cylinder T e (working T) p = y ∧ p.2 ≠ 1

include H in
theorem goodNear (x : ↥(working T)) :
    ∀ᶠ p in 𝓝 (x,(0:I)), good T V e (V.map (H.base sdiff_subset p.1,p.2)) := by
  let a := H.base (U := working T) sdiff_subset
  let f := fun p : ↥(working T) × I => V.map (a p.1,p.2)
  let y := (a x).val
  have ct : Tendsto f (𝓝 (x,0)) (𝓝 y) := by
    have c : Continuous f := V.emb.continuous.comp
      (((H.baseOpen _ (workOpen T)).continuous.comp continuous_fst).prodMk continuous_snd)
    rw [← show f (x,0) = y from V.zero _]
    exact c.continuousAt
  have cr : Tendsto f (𝓝 (x,0)) (nhdsWithin y T.region) :=
    tendsto_nhdsWithin_iff.mpr ⟨ct,Eventually.of_forall fun z => H.endV.2.2.1 ⟨_,rfl⟩⟩
  have n := (cylEmb T e (working T)).isInducing.image_mem_nhdsWithin
    (continuous_snd.continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (show (0:I) ∈ ({1} : Set I)ᶜ from zero_ne_one))
      (x := (x,(0:I))))
  have h := nhdsWithin_le_of_mem (cylNear e (workOpen T) sdiff_subset x) n
  filter_upwards [ct.eventually (core (H.endV.2.2.2.1 _ (a x).property)),cr h] with p hp hq
  obtain ⟨z,hz,eq⟩ := hq
  exact ⟨hp,z,eq,hz⟩

theorem room {K : Set T.N.X} (ck : IsCompact K) (sk : K ⊆ working T) :
    ∃ (U : Set T.N.X) (r : ℝ) (lt : r < 1) (su : U ⊆ working T),
      IsOpen U ∧ K ⊆ U ∧ 0 < r ∧
      ∀ z, good T V e (V.map (H.coord (su.trans sdiff_subset) lt z)) := by
  let P := working T
  let L := (Subtype.val : ↥P → T.N.X) ⁻¹' K
  have cl : IsCompact L := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' ck
    (by rw [Subtype.range_coe]; exact sk)
  let D := {p : ↥P × I | good T V e (V.map (H.base sdiff_subset p.1,p.2))}
  obtain ⟨A,Z,oa,oz,la,sz,az⟩ := generalized_tube_lemma cl
    (isCompact_singleton (x := (0:I))) (isOpen_interior (s := D)) (by
      rintro ⟨x,t⟩ ⟨_,ht⟩
      rw [show t = 0 from ht]
      exact mem_interior_iff_mem_nhds.mpr (H.goodNear x))
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (oz.mem_nhds (sz (mem_singleton _)))
  obtain ⟨r,pr,lt⟩ := exists_between (lt_min he zero_lt_one)
  refine ⟨Subtype.val '' A,r,(lt_min_iff.mp lt).2,Subtype.coe_image_subset _ _,
    (workOpen T).isOpenMap_subtype_val _ oa,fun x hx => ⟨⟨x,sk hx⟩,la hx,rfl⟩,pr,?_⟩
  rintro ⟨⟨x,hx⟩,t⟩
  obtain ⟨y,hy,rfl⟩ := hx
  have mem : includeTime (lt_min_iff.mp lt).2 t ∈ Z := by
    apply ball
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:I).val = (0:ℝ) from rfl,sub_zero,
      abs_of_nonneg (includeTime _ t).property.1]
    exact t.property.2.trans (lt_min_iff.mp lt).1
  exact (show interior D ⊆ D from interior_subset) (az (show (y,includeTime (lt_min_iff.mp lt).2 t) ∈ A ×ˢ Z from ⟨hy,mem⟩))

open private JointTopology.ReorderData.Mixed.subTest from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SMixedLowerSwap

open SmoothManifolds Surgery.TraceCharts C3_1.Time
set_option maxHeartbeats 900000 in
/-- Use the product cylinder on a closed extension to compare the two
parametrizations in an open patch away from the feet and side. -/
theorem change (op : IsOpen U) (sU : U ⊆ working T) {r : ℝ} (pr : 0 < r) (lt : r < 1)
    (ok : ∀ z, good T V e (V.map (H.coord (sU.trans sdiff_subset) lt z)))
    {K W : Set ↥U} (ck : IsCompact K) (ow : IsOpen W) (kw : K ⊆ W) :
    let a := H.coord (sU.trans sdiff_subset) lt
    ∃ l : ↥U × Short r → ↥U × Short r, IsOpenEmbedding l ∧
      (∀ x, l (x,origin pr) = (x,origin pr)) ∧
      (∀ z, z.1 ∉ W → l z = z) ∧
      (∀ x ∈ K, V.map ∘ a ∘ l =ᶠ[𝓝 (x,origin pr)]
        cylinder T e U ∘ Prod.map id (includeTime lt)) ∧
      ∀ n (s : Set (ModelData.Euclidean n)) (f : s → ↥U × Short r) (x : s),
        tests B s (V.map ∘ a ∘ f) x ↔ tests B s (V.map ∘ a ∘ l ∘ f) x := by
  let a := H.coord (sU.trans sdiff_subset) lt
  have oa := H.coordOpen (sU.trans sdiff_subset) op lt
  let P := working T
  let b := cylinder T e P
  have eb := cylEmb T e P
  choose w hw nt using fun z => (ok z).2
  have eq : b ∘ w = V.map ∘ a := funext hw
  have ew : IsEmbedding w := eb.of_comp_iff.mp (by rw [eq]; exact V.emb.comp oa.isEmbedding)
  have ow' : IsOpenEmbedding w := by
    refine ⟨ew,isOpen_iff_mem_nhds.mpr ?_⟩
    rintro _ ⟨z,rfl⟩
    have h := V.emb.isInducing.image_mem_nhdsWithin
      (oa.isOpen_range.mem_nhds (mem_range_self z))
    have rel : V.map '' range a ∈ nhdsWithin (b (w z)) T.region := by
      rw [show b (w z) = V.map (a z) from hw z]
      exact nhdsWithin_le_of_mem (ok z).1 h
    have c : Tendsto b (𝓝 (w z)) (nhdsWithin (b (w z)) T.region) :=
      tendsto_nhdsWithin_iff.mpr ⟨eb.continuous.continuousAt,
        Eventually.of_forall fun p => Or.inl ⟨_,rfl⟩⟩
    filter_upwards [c rel] with p hp
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := hp
    exact ⟨u,eb.injective ((hw u).trans hu)⟩
  let inc := Prod.map (inclusion sU) (includeTime lt)
  have oi : IsOpenEmbedding inc :=
    (IsOpenEmbedding.inclusion sU (op.preimage continuous_subtype_val)).prodMap (includeOpen lt)
  have baseEq (x) : w (x,origin pr) = inc (x,origin pr) :=
    eb.injective ((hw _).trans (V.zero _))
  obtain ⟨J⟩ := Widen.extension T.N T.compact
  obtain ⟨M⟩ := productCylinder J.L
  let j := Prod.map (J.j ∘ (Subtype.val : ↥P → T.N.X)) (id : I → I)
  have oj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.prodMap _ IsOpenEmbedding.id
    refine ⟨J.emb.comp IsEmbedding.subtypeVal,?_⟩
    rw [range_comp,Subtype.range_coe]
    exact J.open_image _ (workOpen T) (disjoint_sdiff_left)
  have testsJ {n} (s : Set (ModelData.Euclidean n)) (f : s → ↥P × I) (x : s) :
      tests B s (b ∘ f) x ↔ charts M.S s (j ∘ f) x :=
    (H.cylPlots (U := P) sdiff_subset _ n s f x rfl).symm.trans
      ((and_congr (J.smooth _ n s (Subtype.val ∘ Prod.fst ∘ f) x rfl) Iff.rfl).trans
        (M.product s (j ∘ f) x))
  obtain ⟨R,emb,_⟩ := BoundaryRegularLevels.open_subset_embedding_boundary T.N.smooth U op
  have subtest := JointTopology.ReorderData.Mixed.subTest (C3_1.paramEmb emb) IsEmbedding.subtypeVal
  have oc : openProduct (pair (charts R) (ambient Subtype.val)) (charts M.S) (j ∘ w) := by
    refine ⟨oj.comp ow',?_⟩
    intro z n s f x _
    have h := testsJ s (w ∘ f) x
    rw [← Function.comp_assoc b,eq] at h
    exact (and_congr (subtest _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
      ((H.coordPlot (sU.trans sdiff_subset) lt _ n s f x rfl).trans h)
  have od : openProduct (pair (charts R) (ambient Subtype.val)) (charts M.S) (j ∘ inc) := by
    refine ⟨oj.comp oi,?_⟩
    intro z n s f x _
    exact (and_congr (subtest _ n s (Prod.fst ∘ f) x rfl) Iff.rfl).trans
      ((H.cylPlots (U := P) sdiff_subset _ n s (inc ∘ f) x rfl).trans (testsJ s (inc ∘ f) x))
  have bd (p : ↥P × I) (ne : p.2 ≠ 1) : j p ∈ boundary M.S ↔ p.2 = 0 := by
    rw [M.bd]
    constructor
    · rintro (⟨x,hx⟩|⟨x,hx⟩)
      · exact congrArg Prod.snd hx.symm
      exact (ne (congrArg Prod.snd hx.symm)).elim
    intro h
    exact Or.inl ⟨(j p).1,Prod.ext rfl h.symm⟩
  have ic (p) : (j ∘ w) p ∈ boundary M.S ↔ p.2.val = 0 := by
    rw [Function.comp_apply,bd _ (nt p)]
    constructor
    · intro hz
      have mem : V.map (a p) ∈ V.base := by
        rw [← show b (w p) = V.map (a p) from hw p]
        change T.cyl (_,e (w p).2) ∈ _
        rw [hz]
        exact H.land _ (w p).1.property.1
      have et := V.emb.injective ((V.zero ⟨_,mem⟩).trans rfl)
      exact congrArg Subtype.val (congrArg Prod.snd et.symm)
    rintro h
    rw [show p = (p.1,origin pr) from Prod.ext rfl (Subtype.ext h),baseEq]
    rfl
  have ij (p) : (j ∘ inc) p ∈ boundary M.S ↔ p.2.val = 0 := by
    have ne : (inc p).2 ≠ 1 := fun h => (p.2.property.2.trans lt).ne (congrArg Subtype.val h)
    rw [Function.comp_apply,bd _ ne]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  obtain ⟨l,ol,fix,supp,hit,plots⟩ := adjustPatch (M := bulkBody M.S)
    (i := fun x => j (inc (x,origin pr))) pr _ _ oc od
    (fun x => congrArg j (baseEq x)) (fun _ => rfl) ic ij ck ow kw
  refine ⟨l,ol,fix,supp,?_,?_⟩
  · intro x hx
    filter_upwards [hit x hx] with z hz
    exact (hw (l z)).symm.trans (congrArg b (oj.injective (show j (w (l z)) = j (inc z) from hz)))
  intro n s f x
  have sm (g : s → ↥U × Short r) :
      pair (charts R) (ambient Subtype.val) s g x ↔ tests B s (V.map ∘ a ∘ g) x :=
    (and_congr (subtest _ n s (Prod.fst ∘ g) x rfl) Iff.rfl).trans
      (H.coordPlot (sU.trans sdiff_subset) lt _ n s g x rfl)
  exact (sm f).symm.trans ((plots _ n s f x rfl).trans (sm _))

def MatchesCylinder (H : OrientedEnd T V e) (g : ↥V.base × I → X) (x : ↥(freeBase T)) :=
  g ∘ Prod.map (H.base Subset.rfl) id =ᶠ[𝓝 (x,0)] cylinder T e (freeBase T)

theorem patch {K : Set T.N.X} (ck : IsCompact K) (sk : K ⊆ working T) :
    ∃ g : ↥V.base × I → X, (∀ x, EndGerm B S T.region g x) ∧
      ∀ x : ↥(freeBase T), x.val ∈ K → H.MatchesCylinder g x := by
  let := T.N.smooth.topologicalManifold.hausdorff
  let := T.compact
  obtain ⟨U,r,lt,sU,op,ku,pr,ok⟩ := H.room ck sk
  obtain ⟨W,ow,kw,wu⟩ := ck.exists_isOpen_closure_subset (op.mem_nhdsSet.mpr ku)
  let b := H.base (sU.trans sdiff_subset)
  have ob : IsOpenEmbedding b := H.baseOpen _ op
  let a := H.coord (sU.trans sdiff_subset) lt
  have oa : IsOpenEmbedding a := H.coordOpen _ op lt
  have compact {L : Set T.N.X} (c : IsCompact L) (lu : L ⊆ U) :
      IsCompact ((Subtype.val : ↥U → T.N.X) ⁻¹' L) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' c (by rw [Subtype.range_coe]; exact lu)
  obtain ⟨l,ol,fix,supp,hit,pl⟩ := H.change op sU pr lt ok (compact ck ku)
    (ow.preimage continuous_subtype_val) (preimage_mono kw)
  let g := Function.extend a (V.map ∘ a ∘ l) V.map
  have eq (z) : g (a z) = V.map (a (l z)) := oa.injective.extend_apply _ _ _
  refine ⟨g,?_,?_⟩
  · intro x
    by_cases hx : x ∈ range b
    · obtain ⟨y,rfl⟩ := hx
      have m : a (l (y,origin pr)) = (b y,0) := by rw [fix]; rfl
      refine germChart oa (V.emb.comp (oa.isEmbedding.comp ol.isEmbedding)) ?_ ?_ ?_
        (z := (y,origin pr)) rfl ((congrArg V.map m).trans (V.zero _)) ?_
        (Eventually.of_forall eq)
      · rintro _ ⟨z,rfl⟩
        exact H.endV.2.2.1 ⟨_,rfl⟩
      · intro z
        have ns (p) : (a p).1.val ∉ S := fun h =>
          (sU p.1.property).2 ((T.fixed (p.1.val,e 0)).mp h)
        exact (H.endV.2.2.2.2 _).trans (iff_of_false (ns _) (ns _))
      · intro n s f t
        exact (H.endV.2.1 _ n s (a ∘ f) t rfl).trans (pl n s f t)
      have nb := V.emb.isInducing.image_mem_nhdsWithin
        ((oa.comp ol).isOpen_range.mem_nhds (mem_range_self (y,origin pr)))
      rw [Function.comp_apply,m,V.zero] at nb
      rw [range_comp V.map]
      exact nhdsWithin_le_of_mem (H.endV.2.2.2.1 _ (b y).property) nb
    apply oldGerm H.endV
    have cl := ((compact isClosed_closure.isCompact wu).image ob.continuous).isClosed
    have dis : x ∈ (b '' (Subtype.val ⁻¹' closure W))ᶜ :=
      fun h => hx (image_subset_range _ _ h)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (cl.isOpen_compl.mem_nhds dis)] with p hp
    by_cases h : p ∈ range a
    · obtain ⟨z,rfl⟩ := h
      have n : z.1.val ∉ W := fun h => hp ⟨z.1,subset_closure h,rfl⟩
      rw [eq,supp z n]
    exact Function.extend_apply' _ _ _ h
  intro x hx
  let y : ↥U := ⟨x.val,ku hx⟩
  let j := Prod.map (inclusion (sU.trans sdiff_subset)) (includeTime lt)
  have oj : IsOpenEmbedding j :=
    (IsOpenEmbedding.inclusion _ (op.preimage continuous_subtype_val)).prodMap (includeOpen lt)
  unfold MatchesCylinder
  rw [← show j (y,origin pr) = (x,0) from rfl,← oj.map_nhds_eq]
  apply eventually_map.mpr
  filter_upwards [hit y hx] with z hz
  exact (eq z).trans hz

omit [T2Space X] in
theorem replaceGerm {g h : ↥V.base × I → X} {x : ↥V.base} (hg : EndGerm B S T.region g x)
    (eq : h =ᶠ[𝓝 (x,0)] g) : EndGerm B S T.region h x := by
  obtain ⟨U,u,i⟩ := hg.localInj
  refine ⟨eq.eq_of_nhds.trans hg.base,⟨_,inter_mem u eq,?_⟩,?_,?_⟩
  · exact fun p hp q hq e => i hp.1 hq.1 ((Eq.symm hp.2).trans (e.trans hq.2))
  · intro A m
    apply mem_of_superset (hg.near _ (inter_mem m eq))
    rintro _ ⟨p,⟨hp,e⟩,rfl⟩
    exact ⟨p,hp,e⟩
  filter_upwards [hg.points,eventually_eventually_nhds.mpr eq] with p hp he
  have e : h p = g p := he.self_of_nhds
  refine ⟨hp.1.congr (EventuallyEq.symm he),by rw [e]; exact hp.2.1,
    by rw [e]; exact hp.2.2.1,?_⟩
  intro n s f t ht ct
  subst p
  exact (hp.2.2.2 n s f t rfl ct).trans (plot_eq (EventuallyEq.symm (ct.eventually he)))

omit [T2Space X] in
theorem outsideFree (F : T.Enlargement) : F.outside ⊆ freeBase T :=
  compl_subset_compl.mpr (iUnion_mono (foot_inside F))

omit [T2Space X] in
theorem outsideClosed (F : T.Enlargement) : IsClosed F.outside :=
  (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl

omit [T2Space X] in
theorem frontierWork (F : T.Enlargement) : frontier F.outside ⊆ working T := by
  let := T.N.smooth.topologicalManifold.hausdorff
  have cl (i) : IsClosed (F.footprint i) :=
    (isCompact_range (T.framed i).1.continuous).isClosed.union
      (isCompact_range (F.emb i).continuous).isClosed
  intro x hx
  refine ⟨outsideFree F ((outsideClosed F).closure_subset hx.1),fun bd => hx.2 ?_⟩
  apply interior_maximal (compl_subset_compl.mpr (iUnion_mono fun _ => interior_subset))
    (isClosed_iUnion_of_finite cl).isOpen_compl
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  rcases hi with a | b
  · exact disjoint_left.mp (T.interiorFeet i) a bd
  exact disjoint_left.mp (F.inside i) b bd

theorem glue (F : T.Enlargement) :
    ∃ g : ↥V.base × I → X, (∀ x, EndGerm B S T.region g x) ∧
      ∀ x : ↥(freeBase T), x.val ∈ F.outside → H.MatchesCylinder g x := by
  let := T.compact
  obtain ⟨g,hg,hit⟩ := H.patch (isClosed_frontier (s := F.outside)).isCompact (frontierWork F)
  let b := H.base (U := freeBase T) Subset.rfl
  have ob : IsOpenEmbedding b := H.baseOpen _ (freeOpen T)
  let L := (Subtype.val : ↥(freeBase T) → T.N.X) ⁻¹' F.outside
  have ck : IsCompact L := IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (outsideClosed F).isCompact (by rw [Subtype.range_coe]; exact outsideFree F)
  let A := b '' L
  have cl : IsClosed A := (ck.image ob.continuous).isClosed
  let j := Prod.map b (id : I → I)
  let d := Function.extend j (cylinder T e (freeBase T)) g
  let h := fun p : ↥V.base × I => if p.1 ∈ A then d p else g p
  have agree (x : ↥(freeBase T)) (hx : x.val ∈ F.outside) : H.MatchesCylinder h x := by
    have ev : ∀ᶠ z in 𝓝 (x,(0:I)), z.1.val ∈ F.outside ∨
        g (j z) = cylinder T e (freeBase T) z := by
      by_cases inside : x.val ∈ interior F.outside
      · filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds inside)] with z hz
        exact Or.inl (interior_subset hz)
      exact (show g ∘ j =ᶠ[𝓝 (x,0)] cylinder T e (freeBase T) from
        hit x ⟨subset_closure hx,inside⟩).mono fun z hz => Or.inr hz
    filter_upwards [ev] with z hz
    change h (j z) = _
    unfold h
    split
    · exact (ob.prodMap IsOpenEmbedding.id).injective.extend_apply _ _ _
    next n => exact hz.resolve_left fun m => n ⟨z.1,m,rfl⟩
  refine ⟨h,?_,agree⟩
  intro x
  by_cases hx : x ∈ A
  · obtain ⟨z,hz,rfl⟩ := hx
    exact H.exteriorGerm Subset.rfl (freeOpen T) z (agree z hz)
  apply replaceGerm (hg x)
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (cl.isOpen_compl.mem_nhds hx)]
    with p hp
  exact ite_eq_right hp

include H in
theorem straighten (F : T.Enlargement) :
    ∃ O : Set T.N.X, IsOpen O ∧ F.outside ⊆ O ∧ O ⊆ freeBase T ∧
      ∃ L a, IsEnd B S V.base T.region L ∧ a ∈ Ioo 0 (1/2) ∧ Straight T O L e a := by
  let := T.compact
  obtain ⟨g,germ,eq⟩ := H.glue F
  obtain ⟨L,r,hr,hL,formula⟩ := uniformEnd H.compact germ
  let A := (Subtype.val : ↥(freeBase T) → T.N.X) ⁻¹' F.outside
  have ca : IsCompact A := IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (outsideClosed F).isCompact (by rw [Subtype.range_coe]; exact outsideFree F)
  let R := {p : ↥(freeBase T) × I | g (H.base Subset.rfl p.1,p.2) = cylinder T e _ p}
  obtain ⟨P,Q,op,oq,ap,zq,pq⟩ := generalized_tube_lemma ca
    (isCompact_singleton (x := (0:I))) (isOpen_interior (s := R)) (by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      rw [show t = 0 from ht]
      exact mem_interior_iff_mem_nhds.mpr (eq x hx))
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (oq.mem_nhds (zq (mem_singleton _)))
  obtain ⟨s,ps,lt⟩ := exists_between (lt_min he zero_lt_one)
  have hs : s ∈ Ioo (0:ℝ) 1 := ⟨ps,(lt_min_iff.mp lt).2⟩
  have hr' : r < 1 := hr.2.trans (by norm_num)
  refine ⟨Subtype.val '' P,(freeOpen T).isOpenMap_subtype_val _ op,
    fun x hx => ⟨⟨x,outsideFree F hx⟩,ap hx,rfl⟩,Subtype.coe_image_subset _ _,
    shortened L hs,r*s,shortEnd hL hs,
    ⟨mul_pos hr.1 ps,(mul_lt_of_lt_one_right hr.1 hs.2).trans hr.2⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,ey⟩ := formula (H.base Subset.rfl x)
  refine ⟨y,hy,fun t u hu => ?_⟩
  have mem : u ∈ Q := by
    apply ball
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:I).val = (0:ℝ) from rfl,
      sub_zero,abs_of_nonneg u.property.1,hu]
    exact (mul_le_of_le_one_right (mul_pos hr.1 ps).le t.property.2).trans_lt
      ((mul_lt_of_lt_one_left ps hr').trans (lt_min_iff.mp lt).1)
  exact (ey (scaleTime hs t) u (hu.trans (mul_assoc _ _ _))).trans
    ((show interior R ⊆ R from interior_subset) (pq (show (x,u) ∈ P ×ˢ Q from ⟨hx,mem⟩)))

end OrientedEnd

theorem straightEnds (C : AttachmentCharts T) (F : T.Enlargement) : StraightEnds F := by
  let := T.compact
  let := C.H.compact
  have lo : OrientedEnd T C.start (Homeomorph.refl I) := by
    refine ⟨C.bottom.1.symm ▸ C.bottom,?_,?_,?_,fun _ _ _ _ _ _ => Iff.rfl⟩
    · rw [C.bottom.1]
      exact isCompact_range (T.cylinder.continuous.comp (continuous_id.prodMk continuous_const))
    · intro z hz
      rw [C.bottom.1] at hz
      obtain ⟨x,hx⟩ := hz
      exact congrArg Prod.snd (T.cylinder.injective hx.symm)
    · intro x _
      rw [C.bottom.1]
      exact ⟨x,rfl⟩
  have hi : OrientedEnd T C.finish unitInterval.symmHomeomorph := by
    refine ⟨C.top.1.symm ▸ C.top,?_,?_,?_,?_⟩
    · rw [C.top.1,← C.H.image]
      exact isCompact_range C.H.emb.continuous
    · intro z hz
      rw [C.top.1] at hz
      exact (highTime hz).trans unitInterval.symm_zero.symm
    · intro x hx
      rw [C.top.1]
      refine Or.inl ⟨(x,1),⟨rfl,?_⟩,congrArg (fun t => T.cyl (x,t)) unitInterval.symm_zero.symm⟩
      intro h
      obtain ⟨i,y,_,hy⟩ := mem_iUnion.mp h
      exact hx (mem_iUnion.mpr ⟨i,y,hy⟩)
    intro t n s f x _
    exact ⟨ProductRegion.symm_plot,fun h => by
      simpa [Function.comp_def] using ProductRegion.symm_plot h⟩
  obtain ⟨P,op,bp,sp,L,a,hl,ha,l⟩ := lo.straighten F
  obtain ⟨Q,oq,bq,_,U,b,hu,hb,u⟩ := hi.straighten F
  refine ⟨P ∩ Q,op.inter oq,subset_inter bp bq,fun i =>
    disjoint_left.mpr (fun x hx h => sp hx.1 (mem_iUnion.mpr ⟨i,h⟩)),
    ⟨L,a,?_,ha,fun x hx => l x hx.1⟩,U,b,?_,hb,fun x hx => u x hx.2⟩
  · rwa [← C.bottom.1]
  rwa [← C.top.1]

open SmoothManifolds.CornerData in
theorem alignedTraceCollars :
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ},
    Describes (tests B) B → ∀ D : Schedule B L U S c, SmoothSchedule D →
    ∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → ∀ C : AttachmentCharts (D.trace i),
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        Nonempty (TraceCollars C) := by
  intro X top haus compact d B L U S c da D smooth W plots depth i pos C low high
  obtain ⟨N⟩ := nestedBands C
  exact N.complete (straightEnds C N.F)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

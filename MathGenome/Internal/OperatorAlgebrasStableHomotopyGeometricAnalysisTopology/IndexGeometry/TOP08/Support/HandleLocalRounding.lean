import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleLocalRounding
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval
open Filter
open Classical
set_option maxHeartbeats 250000
private instance sphereC (k : ℕ) : CompactSpace (HandleData.Sphere k) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V k) 1 |>.of_isClosed_subset
    (isClosed_eq continuous_norm continuous_const) (by intro x hx; simpa [Metric.mem_sphere] using (show ‖x‖ = 1 from hx)))
private instance diskC (k : ℕ) : CompactSpace (HandleData.Disk k) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V k) 1 |>.of_isClosed_subset
    (isClosed_le continuous_norm continuous_const) (by intro x hx; simpa [Metric.mem_closedBall] using (show ‖x‖ ≤ 1 from hx)))
variable {d k q : ℕ}
/- A block contains the full disk and the cylinder over the open tube. -/
namespace TubeBlock
variable {X : Type} [TopologicalSpace X] [T2Space X] {a : Atlas X (d+1)}
  {n : ℕ} (T : Trace a ∅ k q n) (i : Fin n) (U : Set T.N.X)

def block : Set X := T.cyl '' {p | p.1 ∈ U} ∪ range (T.disk i)

omit [T2Space X] in
theorem cyl_iff (hi : range (T.foot i) ⊆ U) (p) :
    T.cyl p ∈ block T i U ↔ p.1 ∈ U := by
  refine ⟨?_,fun h => Or.inl ⟨p,h,rfl⟩⟩
  rintro (⟨z,hz,e⟩|⟨w,e⟩)
  · exact T.cylinder.injective e ▸ (show z.1 ∈ U from hz)
  · obtain ⟨w,rfl,_⟩ := (T.glue i p w).mp e.symm
    exact hi (mem_range_self w)

omit [T2Space X] in
theorem disk_iff (away : ∀ j, j ≠ i → Disjoint U (range (T.foot j))) (j z) :
    T.disk j z ∈ block T i U ↔ j = i := by
  refine ⟨?_,by rintro rfl; exact Or.inr (mem_range_self z)⟩
  rintro (⟨p,hp,e⟩|⟨w,e⟩)
  · obtain ⟨w,rfl,_⟩ := (T.glue j p z).mp e
    exact by_contra fun ne => disjoint_left.mp (away j ne) hp (mem_range_self w)
  · exact by_contra fun ne => disjoint_left.mp (T.separate ne) (mem_range_self z) ⟨w,e⟩

theorem near (op : IsOpen U) (hi : range (T.foot i) ⊆ U)
    (away : ∀ j, j ≠ i → Disjoint U (range (T.foot j))) {x} (hx : x ∈ block T i U) :
    block T i U ∈ nhdsWithin x T.region := by
  let := T.compact
  let B := T.cyl '' {p | p.1 ∉ U} ∪ ⋃ j : Fin n, ⋃ (_ : j ≠ i), range (T.disk j)
  have cl : IsClosed B := by
    refine IsClosed.union ?_ (isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => (isCompact_range (T.disks j).continuous).isClosed)
    exact (((op.preimage continuous_fst).isClosed_compl).isCompact.image T.cylinder.continuous).isClosed
  have h : x ∈ Bᶜ := by
    rintro (⟨p,hp,rfl⟩|h)
    · exact hp ((cyl_iff T i U hi p).mp hx)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      obtain ⟨ne,z,rfl⟩ := mem_iUnion.mp hj
      exact ne ((disk_iff T i U away j z).mp hx)
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Bᶜ,cl.isOpen_compl.mem_nhds h,?_⟩
  rintro _ ⟨hb,⟨p,rfl⟩|hd⟩
  · exact (cyl_iff T i U hi p).mpr (by_contra fun hn => hb (.inl ⟨p,hn,rfl⟩))
  · obtain ⟨j,z,rfl⟩ := mem_iUnion.mp hd
    exact (disk_iff T i U away j z).mpr (by_contra fun ne =>
      hb (.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨ne,mem_range_self z⟩⟩)))


omit [T2Space X] in
theorem high_iff (hi : range (T.foot i) ⊆ U)
    (away : ∀ j, j ≠ i → Disjoint U (range (T.foot j))) {x} (hx : x ∈ block T i U) :
    x ∈ T.high ↔ (∃ y ∈ U, y ∉ T.foot i '' {z | ‖z.2.val‖ < 1} ∧ T.cyl (y,1) = x) ∨
      x ∈ T.disk i '' freeFace k q := by
  constructor
  · rintro (⟨⟨y,t⟩,⟨ht,hy⟩,rfl⟩|hd)
    · change t = 1 at ht
      subst t
      exact .inl ⟨y,(cyl_iff T i U hi _).mp hx,fun h => hy (mem_iUnion.mpr ⟨i,h⟩),rfl⟩
    · obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hd
      obtain rfl := (disk_iff T i U away j z).mp hx
      exact .inr ⟨z,hz,rfl⟩
  · rintro (⟨y,hy,ny,rfl⟩|hd)
    · refine .inl ⟨(y,1),⟨rfl,?_⟩,rfl⟩
      intro bad
      obtain ⟨j,z,hz,ez⟩ := mem_iUnion.mp bad
      by_cases e : j = i
      · subst j
        exact ny ⟨z,hz,ez⟩
      · exact disjoint_left.mp (away j e) hy ⟨z,ez⟩
    · exact .inr (mem_iUnion.mpr ⟨i,hd⟩)

end TubeBlock

section Ends
variable {X : Type} [TopologicalSpace X] {a : Atlas X (d+1)}
  {n : ℕ} (T : Trace a ∅ k q n)

private theorem endHigh (x) : T.cyl (x,1) ∈ T.high ↔ x ∈ T.keptSet := by
  refine ⟨?_,fun h => .inl ⟨(x,1),⟨rfl,h⟩,rfl⟩⟩
  rintro (⟨p,hp,e⟩|h)
  · rw [show x = p.1 from (congrArg Prod.fst (T.cylinder.injective e)).symm]; exact hp.2
  obtain ⟨i,z,hz,e⟩ := mem_iUnion.mp h
  obtain ⟨w,ew,rfl⟩ := (T.glue i _ _).mp e.symm
  intro bad
  obtain ⟨j,v,hv,ev⟩ := mem_iUnion.mp bad
  have eq := ev.trans (congrArg Prod.fst ew)
  by_cases ij : i = j
  · subst j
    obtain rfl := (T.framed i).1.injective eq
    exact (ne_of_lt hv) hz
  exact disjoint_left.mp (T.apart ij) (mem_range_self w) ⟨v,eq⟩

private theorem newHigh (i) (y : Wall q k) : T.disk i (SurgeryData.free y) ∈ T.high :=
  .inr (mem_iUnion.mpr ⟨i,SurgeryData.free y,y.1.property,rfl⟩)

private theorem meetEq (x : T.N.X) (i) (y : Wall q k) :
    T.cyl (x,1) = T.disk i (SurgeryData.free y) ↔
    ∃ z : Rim k q, x = T.foot i (rim z) ∧ y = rim z.swap := by
  rw [T.glue]
  constructor
  · rintro ⟨w,hw,e⟩
    have e1 : w.1.val = y.2.val := congrArg (fun p => p.1.val) e
    have e2 : w.2.val = y.1.val := congrArg (fun p => p.2.val) e
    refine ⟨(w.1,y.1), (congrArg Prod.fst hw).trans (congrArg (T.foot i)
      (Prod.ext rfl (Subtype.ext e2))),Prod.ext rfl (Subtype.ext e1.symm)⟩
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨rim z,rfl,rfl⟩

private theorem keptImage : T.cyl '' {p | p.2 = 1 ∧ p.1 ∈ T.keptSet} =
    range (fun x : T.keptSet => T.cyl (x.val,1)) := by
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,⟨ht,hx⟩,rfl⟩
    exact ⟨⟨x,hx⟩,congrArg T.cyl (Prod.ext rfl ht.symm)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨rfl,x.property⟩,rfl⟩

private theorem highSplit : T.high =
    range (fun x : T.keptSet => T.cyl (x.val,1)) ∪ ⋃ i, range (T.disk i ∘ SurgeryData.free) := by
  rw [← keptImage]
  unfold Trace.high
  congr 1
  ext z
  simp only [mem_iUnion,mem_image,mem_range,Function.comp_apply]
  constructor
  · rintro ⟨i,p,hp,rfl⟩
    exact ⟨i,(⟨p.2.val,hp⟩,p.1),rfl⟩
  · rintro ⟨i,p,rfl⟩
    exact ⟨i,SurgeryData.free p,p.1.property,rfl⟩
end Ends

variable {n : ℕ} {W : Body.{0} (d+1)}
  {T : Trace (patches W.smooth.smoothStructure.val) ∅ k q n}
  (P : LocalRounding T) (i : Fin n)

namespace LocalRounding
local instance haus (W : Body.{0} (d+1)) : T2Space W.X := W.smooth.topologicalManifold.hausdorff
theorem away (l : Fin n) (ne : l ≠ i) : Disjoint (P.tube i) (range (T.foot l)) :=
  (P.apart (Ne.symm ne)).mono subset_closure ((P.room l).2.trans subset_closure)

theorem oldAway (l : Fin (P.block i).m) (ne : l ≠ (P.block i).j) : Disjoint ((P.block i).J.tube (P.block i).j) (range ((P.block i).S.foot l)) :=
  ((P.block i).J.apart (Ne.symm ne)).mono subset_closure (((P.block i).J.room l).2.trans subset_closure)

theorem footIff (x : ↥((P.block i).J.tube (P.block i).j)) (w) : ((P.block i).e x).val = T.foot i w ↔ x.val = (P.block i).S.foot (P.block i).j w := by
  rw [← (P.block i).foot]
  exact ⟨fun h => congrArg Subtype.val ((P.block i).e.injective (Subtype.ext h)),
    fun h => congrArg (fun y => ((P.block i).e y).val) (Subtype.ext h)⟩

def patch := TubeBlock.block T i (P.tube i)

theorem patchEq : P.patch i = TubeBlock.block (P.block i).S (P.block i).j ((P.block i).J.tube (P.block i).j) := by
  unfold patch TubeBlock.block
  rw [(P.block i).disk]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨x,t⟩,hx,rfl⟩
    let u : ↥(P.tube i) := ⟨x,hx⟩
    refine ⟨(((P.block i).e.symm u).val,t),((P.block i).e.symm u).property,?_⟩
    rw [← (P.block i).cyl,Homeomorph.apply_symm_apply]
  · rintro ⟨⟨x,t⟩,hx,rfl⟩
    exact ⟨_,((P.block i).e ⟨x,hx⟩).property,(P.block i).cyl ⟨x,hx⟩ t⟩

/- On the common block, the upper level is determined by just one footprint and free face. -/
theorem highPatch {x} (hx : x ∈ P.patch i) : x ∈ T.high ↔ x ∈ (P.block i).S.high := by
  rw [TubeBlock.high_iff T i _ (P.room i).2 (P.away i) hx,
    TubeBlock.high_iff (P.block i).S (P.block i).j _ ((P.block i).J.room (P.block i).j).2 (P.oldAway i) (P.patchEq i ▸ hx),(P.block i).disk]
  apply or_congr_left
  have eq (u : ↥((P.block i).J.tube (P.block i).j)) : ((P.block i).e u).val ∈ T.foot i '' {z | ‖z.2.val‖ < 1} ↔
      u.val ∈ (P.block i).S.foot (P.block i).j '' {z | ‖z.2.val‖ < 1} := by
    constructor <;> rintro ⟨w,hw,e⟩
    · exact ⟨w,hw,((P.footIff i u w).mp e.symm).symm⟩
    · exact ⟨w,hw,((P.footIff i u w).mpr e.symm).symm⟩
  constructor
  · rintro ⟨y,hy,ny,e⟩
    let u : ↥(P.tube i) := ⟨y,hy⟩
    refine ⟨_,((P.block i).e.symm u).property,fun h => ny ?_,?_⟩
    · simpa using (eq ((P.block i).e.symm u)).mpr h
    · rw [← (P.block i).cyl,Homeomorph.apply_symm_apply]; exact e
  · rintro ⟨y,hy,ny,e⟩
    exact ⟨_,((P.block i).e ⟨y,hy⟩).property,fun h => ny ((eq ⟨y,hy⟩).mp h),((P.block i).cyl ⟨y,hy⟩ 1).trans e⟩


theorem nearPatch {x} (hx : x ∈ P.patch i) : P.patch i ∈ 𝓝[T.region] x :=
  TubeBlock.near T i _ (P.room i).1 (P.room i).2 (P.away i) hx

theorem regionLE {x} (hx : x ∈ P.patch i) :
    𝓝[T.region] x ≤ 𝓝[(P.block i).S.region] x := by
  refine (nhdsWithin_le_of_mem (P.nearPatch i hx)).trans (nhdsWithin_mono x ?_)
  rw [P.patchEq i]
  rintro _ (⟨p,_,rfl⟩|h)
  · exact .inl (mem_range_self p)
  · exact .inr (mem_iUnion.mpr ⟨_,h⟩)

theorem highLE {x} (hx : x ∈ P.patch i) :
    𝓝[T.high] x ≤ 𝓝[(P.block i).S.high] x := by
  have sub : T.high ⊆ T.region := by
    rintro _ (⟨p,_,rfl⟩|h)
    · exact .inl (mem_range_self p)
    obtain ⟨l,z,_,rfl⟩ := mem_iUnion.mp h
    exact .inr (mem_iUnion.mpr ⟨l,mem_range_self z⟩)
  exact nhdsWithin_le_of_mem (mem_of_superset
    (inter_mem (nhdsWithin_mono x sub (P.nearPatch i hx)) self_mem_nhdsWithin)
    fun _ h => (P.highPatch i h.1).mp h.2)

section Aux
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem restrictOpen {s t : Set X} (h : s ⊆ t) (op : IsOpen (Subtype.val ⁻¹' s : Set ↥t)) :
    IsOpenEmbedding (Set.inclusion h) := by
  refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal,?_⟩
  convert op using 1
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun a => ⟨⟨x.val,a⟩,Subtype.ext rfl⟩⟩

private theorem inRange {f : X → Y} {g : Z → X} (hf : IsEmbedding f) (hg : IsOpenEmbedding g)
    (z : Z) : range (f ∘ g) ∈ 𝓝[range f] (f (g z)) := by
  rw [← hf.toIsInducing.map_nhds_eq]
  rw [mem_map]
  exact mem_of_superset (hg.isOpen_range.mem_nhds (mem_range_self z))
    (show range g ⊆ f ⁻¹' range (f ∘ g) by rintro _ ⟨y,rfl⟩; exact mem_range_self y)

omit [TopologicalSpace Y] in
private theorem localLift {x : X} {f : X → Y} {s : Set Y} (h : ∀ᶠ y in 𝓝 x, f y ∈ s) :
    ∃ g : X → s, Subtype.val ∘ g =ᶠ[𝓝 x] f := by
  refine ⟨fun y => if a : f y ∈ s then ⟨f y,a⟩ else ⟨f x,h.self_of_nhds⟩,?_⟩
  filter_upwards [h] with y hy using by simp [hy]

private theorem chartCongr {N : Body.{0} d} {r : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean r)}
    {x : s} {f g : s → N.X} (h : f =ᶠ[𝓝 x] g) :
    charts N.smooth s f x ↔ charts N.smooth s g x := by
  have aux {a b : s → N.X} (e : a =ᶠ[𝓝 x] b) (ha : charts N.smooth s a x) :
      charts N.smooth s b x := by
    refine ⟨ha.1.congr e,fun c hc hx => ?_⟩
    obtain ⟨u,o,m,v,cv,ev⟩ := ha.2 c hc (e.eq_of_nhds.symm ▸ hx)
    exact ⟨u,o,m,v,cv,ev.trans (e.fun_comp _)⟩
  exact ⟨aux h,aux h.symm⟩

private theorem testCongr {A : Atlas X d} {r : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean r)}
    {x : s} {f g : s → X} (h : f =ᶠ[𝓝 x] g) :
    tests A s f x ↔ tests A s g x := by
  have aux {a b : s → X} (e : a =ᶠ[𝓝 x] b) (ha : tests A s a x) : tests A s b x := by
    refine ⟨ha.1.congr e,fun c hc hx => ?_⟩
    obtain ⟨u,o,m,v,cv,ev⟩ := ha.2 c hc (e.eq_of_nhds.symm ▸ hx)
    exact ⟨u,o,m,v,cv,ev.trans (e.fun_comp _)⟩
  exact ⟨aux h,aux h.symm⟩

end Aux

theorem keptIff (x : ↥((P.block i).J.tube (P.block i).j)) : ((P.block i).e x).val ∈ T.keptSet ↔ x.val ∈ (P.block i).S.keptSet := by
  rw [← endHigh,← endHigh,(P.block i).cyl]
  apply P.highPatch i
  rw [P.patchEq i]
  exact .inl ⟨_,x.property,rfl⟩

include P
theorem endSmooth (x : T.keptSet) :
    matchesAt (fun s f t => charts T.N.smooth s (Subtype.val ∘ f) t)
      (tests (patches W.smooth.smoothStructure.val)) (fun y : T.keptSet => T.cyl (y.val,1)) x := by
  intro r s f t ht
  let a := Subtype.val ∘ f
  let b := fun y => (a y,(1:I))
  by_cases h : x.val ∈ ⋃ l, range (T.foot l)
  · obtain ⟨l,w,ew⟩ := mem_iUnion.mp h
    have hx : a t ∈ P.tube l := by
      change (f t).val ∈ _
      rw [ht]
      exact (P.room l).2 ⟨w,ew⟩
    have aux (c : ContinuousAt a t) :
        charts T.N.smooth s a t ↔ tests (patches W.smooth.smoothStructure.val) s (T.cyl ∘ b) t := by
      let F := P.block l
      let v (y : s) : ↥(P.tube l) := if h : a y ∈ P.tube l then ⟨a y,h⟩ else ⟨a t,hx⟩
      let u := F.e.symm ∘ v
      have uv : F.e ∘ u = v := funext fun y => F.e.apply_symm_apply _
      have va : Subtype.val ∘ v =ᶠ[𝓝 t] a := by
        filter_upwards [c ((P.room l).1.mem_nhds hx)] with y hy
        exact congrArg Subtype.val (dite_eq_left (show a y ∈ P.tube l from hy))
      have hu (y) : (u y).val ∈ F.S.keptSet := by
        apply (P.keptIff l (u y)).mp
        rw [show F.e (u y) = v y from congrFun uv y]
        unfold v
        split
        · exact (f y).property
        · exact (f t).property
      let g : s → F.S.keptSet := fun y => ⟨_,hu y⟩
      have eq : F.J.H.upper ∘ (F.J.H.keep ∘ g) =ᶠ[𝓝 t] T.cyl ∘ b := by
        filter_upwards [va] with y hy
        change F.J.H.upper (F.J.H.keep (g y)) = T.cyl (a y,1)
        rw [F.J.H.oldEnd]
        change F.S.cyl ((u y).val,1) = _
        rw [← F.cyl,show F.e (u y) = v y from congrFun uv y,show (v y).val = a y from hy]
      have pl := F.plots _ r s u t rfl
      rw [uv] at pl
      exact (chartCongr (N := T.N) va.symm).trans (pl.symm.trans
        ((F.J.H.keepSmooth _ r s g t rfl).trans
        ((F.J.H.smooth _ r s (F.J.H.keep ∘ g) t rfl).trans (testCongr eq))))
    exact ⟨fun h => (aux h.1).mp h,fun h =>
      (aux ((T.cylinder.toIsInducing.continuousAt_iff (f := b)).mpr h.1).fst).mpr h⟩
  · have m := T.product (x.val,1) h r s b t (by simp [b,a,ht])
    have one : ambient Subtype.val s (Prod.snd ∘ b) t :=
      ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiff_const.contDiffOn,EventuallyEq.rfl⟩
    exact ⟨fun h => m.mp ⟨h,one⟩,fun h => (m.mpr h).1⟩

theorem freeSmooth (y : Wall q k) :
    matchesAt (wallPlots q k) (tests (patches W.smooth.smoothStructure.val)) (T.disk i ∘ SurgeryData.free) y := by
  rw [← (P.block i).disk]
  intro r s f t ht
  have eq : (P.block i).J.H.upper ∘ ((P.block i).J.H.insert (P.block i).j ∘ f) = (P.block i).S.disk (P.block i).j ∘ SurgeryData.free ∘ f :=
    funext fun z => (P.block i).J.H.newEnd (P.block i).j (f z)
  exact ((P.block i).J.H.insertSmooth (P.block i).j y r s f t ht).trans
    (((P.block i).J.H.smooth _ r s ((P.block i).J.H.insert (P.block i).j ∘ f) t rfl).trans (by rw [eq]; rfl))

theorem freeEmb : IsEmbedding (T.disk i ∘ SurgeryData.free) := by
  rw [← (P.block i).disk,show (P.block i).S.disk (P.block i).j ∘ SurgeryData.free = (P.block i).J.H.upper ∘ (P.block i).J.H.insert (P.block i).j from
    funext fun y => ((P.block i).J.H.newEnd (P.block i).j y).symm]
  exact (P.block i).J.H.emb.comp ((P.block i).J.H.inserted (P.block i).j)

theorem oldRegular (z : T.N.X × I) (hz : z.1 ∈ P.tube i)
    (out : T.cyl z ∉ ((P.block i).J.rimChart (P.block i).j).zone)
    (ne : ∀ l w, z ≠ (T.foot l w,1)) :
    matchesAt T.cylPlots (tests (patches W.smooth.smoothStructure.val)) T.cyl z := by
  let x := (P.block i).e.symm ⟨z.1,hz⟩
  have ex : ((P.block i).e x).val = z.1 := congrArg Subtype.val ((P.block i).e.apply_symm_apply _)
  have ez : (P.block i).S.cyl (x.val,z.2) = T.cyl z := by rw [← (P.block i).cyl,ex]
  have m : matchesAt (P.block i).S.cylPlots (tests (patches W.smooth.smoothStructure.val)) (P.block i).S.cyl (x.val,z.2) := by
    apply (P.block i).J.original
    · intro bad
      obtain ⟨l,hl⟩ := mem_iUnion.mp bad
      by_cases h : l = (P.block i).j
      · subst l; exact out (ez ▸ hl)
      exact disjoint_left.mp ((P.block i).J.apart h) (subset_closure ((P.block i).J.localize l _ (subset_closure hl)))
        (subset_closure x.property)
    · rintro l w e
      have ew : x.val = (P.block i).S.foot l w := congrArg Prod.fst e
      by_cases h : l = (P.block i).j
      · subst l
        exact ne i w (Prod.ext (ex.symm.trans ((P.footIff i x w).mpr ew)) (show z.2 = 1 from congrArg Prod.snd e))
      exact disjoint_left.mp (P.oldAway i l h) x.property ⟨w,ew.symm⟩
  intro r s f t ht
  have aux (c : ContinuousAt (Prod.fst ∘ f) t) :
      T.cylPlots s f t ↔ tests (patches W.smooth.smoothStructure.val) s (T.cyl ∘ f) t := by
    obtain ⟨v,hv⟩ := localLift (f := Prod.fst ∘ f) (s := P.tube i)
      (c ((P.room i).1.mem_nhds (by simpa [ht] using hz)))
    let u := (P.block i).e.symm ∘ v
    let g := fun y => ((u y).val,(f y).2)
    have uv : (P.block i).e ∘ u = v := funext fun y => (P.block i).e.apply_symm_apply _
    have gt : g t = (x.val,z.2) := by
      have vt : v t = ⟨z.1,hz⟩ := Subtype.ext (by simpa [ht] using hv.eq_of_nhds)
      simp [g,u,vt,x,ht]
    have pl := (P.block i).plots _ r s u t rfl
    rw [uv] at pl
    have eq : (P.block i).S.cyl ∘ g =ᶠ[𝓝 t] T.cyl ∘ f := by
      filter_upwards [hv] with y hy
      change (P.block i).S.cyl ((u y).val,(f y).2) = _
      rw [← (P.block i).cyl,show (P.block i).e (u y) = v y from congrFun uv y,show (v y).val = (f y).1 from hy]
      rfl
    exact (and_congr_left' ((chartCongr (N := T.N) hv.symm).trans pl.symm)).trans
      ((m r s g t gt).trans (testCongr eq))
  exact ⟨fun h => (aux h.1.1).mp h,fun h =>
    (aux ((T.cylinder.toIsInducing.continuousAt_iff (f := f)).mpr h.1).fst).mpr h⟩


theorem collar :
    ∃ f : Rim k q × Ico (0:ℝ) 1 → T.N.X,
      IsEmbedding f ∧
      (∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
        (charts T.N.smooth) f z) ∧
      (∀ z, z.2.val = 0 → f z = T.foot i (rim z.1)) ∧
      (∀ z, f z ∈ range (T.foot i) ↔ z.2.val = 0) ∧
      P.tube i = range (T.foot i) ∪ range f := by
  obtain ⟨f,ef,pf,cf,rf,uf⟩ := (P.block i).J.collared (P.block i).j
  let g (x) : ↥((P.block i).J.tube (P.block i).j) := ⟨f x,by rw [uf]; exact Or.inr (mem_range_self x)⟩
  refine ⟨Subtype.val ∘ (P.block i).e ∘ g,IsEmbedding.subtypeVal.comp ((P.block i).e.isEmbedding.comp
    ((IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp ef)),?_,?_,?_,?_⟩
  · exact fun z r s v t h => (pf z r s v t h).trans ((P.block i).plots _ r s (g ∘ v) t rfl)
  · exact fun z h => (P.footIff i (g z) _).mpr (cf z h)
  · intro z
    rw [← rf z]
    exact ⟨by rintro ⟨w,e⟩; exact ⟨w,((P.footIff i (g z) w).mp e.symm).symm⟩,
      by rintro ⟨w,e⟩; exact ⟨w,((P.footIff i (g z) w).mpr e.symm).symm⟩⟩
  · refine Subset.antisymm ?_ (union_subset (P.room i).2 (by rintro _ ⟨z,rfl⟩; exact ((P.block i).e (g z)).property))
    intro x hx
    obtain ⟨u,hu⟩ := (P.block i).e.surjective ⟨x,hx⟩
    have ex : ((P.block i).e u).val = x := congrArg Subtype.val hu
    rw [← ex]
    rcases (show u.val ∈ range ((P.block i).S.foot (P.block i).j) ∪ range f by rw [← uf]; exact u.property) with ⟨w,e⟩|⟨z,e⟩
    · exact Or.inl ⟨w,((P.footIff i u w).mpr e.symm).symm⟩
    · exact Or.inr ⟨z,congrArg (fun y => ((P.block i).e y).val) (show g z = u from Subtype.ext e)⟩

def move {X : Type} (l : X → (P.block i).S.N.X × I) (h : ∀ z, (l z).1 ∈ ((P.block i).J.tube (P.block i).j)) (z : X) :=
  (((P.block i).e ⟨(l z).1,h z⟩).val,(l z).2)

theorem moved {X : Type} [TopologicalSpace X] {Q : Plots X}
    {l : X → (P.block i).S.N.X × I} (pl : openProduct Q (P.block i).S.cylPlots l) (h : ∀ z, (l z).1 ∈ ((P.block i).J.tube (P.block i).j)) :
    openProduct Q T.cylPlots (P.move i l h) := by
  let g := fun z => (⟨(l z).1,h z⟩ : ↥((P.block i).J.tube (P.block i).j))
  let a := fun z => (g z,(l z).2)
  have ea : IsOpenEmbedding a := IsOpenEmbedding.of_comp a
    (((P.block i).J.room (P.block i).j).1.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id (X := I))) pl.1
  refine ⟨(((P.room i).1.isOpenEmbedding_subtypeVal.comp (P.block i).e.isOpenEmbedding).prodMap
    (IsOpenEmbedding.id (X := I))).comp ea,?_⟩
  intro z r s f t ht
  exact (pl.2 z r s f t ht).trans (and_congr_left' ((P.block i).plots _ r s (g ∘ f) t rfl))

omit P in
private theorem icoOpen {a b : ℝ} (le : a ≤ b) :
    IsOpenEmbedding (Set.inclusion (Ico_subset_Ico_right (b := 0) le)) := by
  apply restrictOpen
  convert (isOpen_Iio (a := a)).preimage (continuous_subtype_val (p := fun t : ℝ => t ∈ Ico 0 b)) using 1
  ext x
  exact ⟨fun h => h.2,fun h => ⟨x.property.1,h⟩⟩

/- Restrict the two halves and signed chart over the same smaller wall neighborhood. -/
theorem wallTransfer (z : Wall k q) (hz : (P.block i).S.signedWall (P.block i).j z) : T.signedWall i z := by
  obtain ⟨V,r,o,m,p,v,a,l,h,pa,pl,ph,c,b⟩ := hz
  let x : ↥V := ⟨z,m⟩
  let t : ↥(Ico (0:ℝ) r) := ⟨0,le_rfl,p⟩
  have at0 : (l (x,t)).1 ∈ ((P.block i).J.tube (P.block i).j) := by
    rw [(c (x,t) rfl).1]
    exact ((P.block i).J.room (P.block i).j).2 (mem_range_self _)
  obtain ⟨F,G,of',mf,og,mg,sub⟩ := mem_nhds_prod_iff'.mp
    ((((P.block i).J.room (P.block i).j).1.preimage (continuous_fst.comp pl.1.continuous)).mem_nhds at0)
  obtain ⟨δ,pδ,hδ⟩ := Metric.mem_nhds_iff.mp (og.mem_nhds mg)
  let w := min δ r
  have pw := lt_min pδ p
  have le : w ≤ r := min_le_right _ _
  let L := Subtype.val '' F
  have ol : IsOpen L := o.isOpenEmbedding_subtypeVal.isOpenMap _ of'
  have subL : L ⊆ V := by rintro _ ⟨y,_,rfl⟩; exact y.property
  let u := Set.inclusion subL
  have eu : IsOpenEmbedding u := restrictOpen subL (ol.preimage continuous_subtype_val)
  let s := Set.inclusion (Ico_subset_Ico_right (b := 0) le)
  let g := Prod.map u s
  let f := Prod.map u (Set.inclusion (Ioo_subset_Ioo (neg_le_neg le) le))
  have eg : IsOpenEmbedding g := eu.prodMap (icoOpen le)
  have ef : IsOpenEmbedding f := eu.prodMap (restrictOpen _ (isOpen_Ioo.preimage continuous_subtype_val))
  have inside (y) : ((l ∘ g) y).1 ∈ ((P.block i).J.tube (P.block i).j) := by
    apply sub
    constructor
    · obtain ⟨v,hv,e⟩ := y.1.property
      change u y.1 ∈ F; exact (show v = u y.1 from Subtype.ext e) ▸ hv
    · apply hδ
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
      change |y.2.val - 0| < δ
      rw [sub_zero,abs_of_nonneg y.2.property.1]
      exact lt_of_lt_of_le y.2.property.2 (min_le_left _ _)
  refine ⟨L,w,ol,⟨x,mf,rfl⟩,pw,subL.trans v,a ∘ f,P.move i (l ∘ g) inside,h ∘ g,
    ⟨pa.1.comp ef,fun y r s' v' t' _ => pa.2 _ r s' (f ∘ v') t' rfl⟩,
    P.moved i ⟨pl.1.comp eg,fun y r s' v' t' _ => pl.2 _ r s' (g ∘ v') t' rfl⟩ inside,
    ⟨ph.1.comp eg,fun y r s' v' t' _ => ph.2 _ r s' (g ∘ v') t' rfl⟩,?_,?_⟩
  · intro y e
    obtain ⟨e1,e2⟩ := c (g y) e
    exact ⟨Prod.ext ((P.footIff i ⟨_,inside y⟩ _).mpr (congrArg Prod.fst e1))
      (show (l (g y)).2 = 1 from congrArg Prod.snd e1),e2⟩
  · intro y t' e
    obtain ⟨e1,e2⟩ := b (g y) (f (y.1,t')).2 e
    refine ⟨e1.trans ((P.block i).cyl ⟨_,inside y⟩ (l (g y)).2).symm,fun s' es => ?_⟩
    rw [← (P.block i).disk]
    exact e2 (f (y.1,s')).2 es


omit P in
/- Scale towards the origin to reach the closed support square. On a larger compact
box the first point outside the open set then has strictly greater maximum norm. -/
private theorem shrinkLeft {a b : ℝ} (pa : 0 < a) (ab : a < b)
    {F : Set (Rim k q × leftHalf b)} (op : IsOpen F)
    (inside : closure {x : Rim k q × leftHalf b | x.2.val ∈ square a} ⊆ F) :
    ∃ c, a < c ∧ c < b ∧ ∀ x : Rim k q × leftHalf b, x.2.val ∈ square c → x ∈ F := by
  let m (x : Plane) := max |x.1| |x.2|
  have cm : Continuous m := continuous_fst.abs.max continuous_snd.abs
  have sq {p r} : p ∈ square r ↔ m p < r := max_lt_iff.symm
  have closedIn (x : Rim k q × leftHalf b) (hx : m x.2.val ≤ a) : x ∈ F := by
    apply inside
    let E : (Rim k q × leftHalf b) → Rim k q × Plane := Prod.map id Subtype.val
    have he : IsEmbedding E := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    rw [mem_closure_iff]
    intro V ov xv
    obtain ⟨O,o,rfl⟩ := he.toIsInducing.isOpen_iff.mp ov
    let g := fun t : ℝ => (x.1,(t*x.2.val.1,t*x.2.val.2))
    have cg : Continuous g := by unfold g; fun_prop
    have gx : g 1 ∈ O := by simp only [g,one_mul]; exact xv
    obtain ⟨t,ht,gt⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by exact zero_lt_one))
      (mem_nhdsWithin_of_mem_nhds ((o.preimage cg).mem_nhds gx)))
    have lt (y : ℝ) (hy : |y| ≤ a) : |t*y| < a := by
      rw [abs_mul,abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_left hy ht.1.le).trans_lt (mul_lt_of_lt_one_left pa ht.2)
    have s : (g t).2 ∈ square a :=
      ⟨lt _ ((le_max_left _ _).trans hx),lt _ ((le_max_right _ _).trans hx)⟩
    exact ⟨(x.1,⟨(g t).2,⟨s.1.trans ab,s.2.trans ab⟩,
      mul_nonneg ht.1.le x.2.property.2⟩),gt,s⟩
  obtain ⟨r,ar,rb⟩ := exists_between ab
  let K := {p : ↥(leftHalf b) | m p.val ≤ r}
  have ck : IsCompact K := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have e : Subtype.val '' K = Icc 0 r ×ˢ Icc (-r) r := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨h1,h2⟩ := max_le_iff.mp (show m x.val ≤ r from hx)
        exact ⟨⟨x.property.2,(le_abs_self _).trans h1⟩,abs_le.mp h2⟩
      · rintro ⟨⟨h,h1⟩,h2⟩
        have l : m p ≤ r := max_le_iff.mpr ⟨by rwa [abs_of_nonneg h],abs_le.mpr h2⟩
        exact ⟨⟨p,(sq.mpr (l.trans_lt rb)),h⟩,l,rfl⟩
    rw [e]
    exact isCompact_Icc.prod isCompact_Icc
  let bad := (univ ×ˢ K) ∩ Fᶜ
  have cb : IsCompact bad := (isCompact_univ.prod ck).inter_right op.isClosed_compl
  by_cases h : bad.Nonempty
  · obtain ⟨x,hx,hmin⟩ := cb.exists_isMinOn h
      (cm.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
    have lt : a < m x.2.val := lt_of_not_ge fun l => hx.2 (closedIn x l)
    refine ⟨_,lt,lt_of_le_of_lt (show m x.2.val ≤ r from hx.1.2) rb,fun y hy => ?_⟩
    by_contra ny
    exact (sq.mp hy).not_ge (hmin (show y ∈ bad from
      ⟨⟨mem_univ _,(sq.mp hy).le.trans hx.1.2⟩,ny⟩))
  · exact ⟨r,ar,rb,fun x hx => by_contra fun nx => h ⟨x,⟨mem_univ _,(sq.mp hx).le⟩,nx⟩⟩

theorem radiusRoom :
    ∃ c, ((P.block i).J.rimChart (P.block i).j).support < c ∧ c ≤ ((P.block i).J.rimChart (P.block i).j).radius ∧
      (Nonempty (Rim k q) ∨ c = ((P.block i).J.rimChart (P.block i).j).radius) ∧
      ∀ x, x.2.val ∈ square c → (((P.block i).J.rimChart (P.block i).j).left x).1 ∈ ((P.block i).J.tube (P.block i).j) := by
  let R := (P.block i).J.rimChart (P.block i).j
  by_cases h : Nonempty (Rim k q)
  · have op := ((P.block i).J.room (P.block i).j).1.preimage (continuous_fst.comp R.leftProduct.1.continuous)
    obtain ⟨c,sc,cr,room⟩ := shrinkLeft R.pos R.small op (by
      intro p hp
      apply (P.block i).J.localize (P.block i).j (R.left p)
      apply image_closure_subset_closure_image ((P.block i).S.cylinder.continuous.comp R.leftProduct.1.continuous)
        |>.trans (closure_mono (t := R.zone) ?_) <;> try exact mem_image_of_mem _ hp
      rintro _ ⟨x,hx,rfl⟩
      change (P.block i).S.cyl (R.left x) ∈ R.zone
      rw [R.oldChart]
      refine ⟨_,?_,rfl⟩
      simp only [mem_ofPred_eq, Homeomorph.symm_apply_apply]
      exact hx)
    exact ⟨c,sc,cr.le,.inl h,room⟩
  · exact ⟨R.radius,R.small,le_rfl,.inr rfl,fun x _ => (h ⟨x.1⟩).elim⟩

omit P in
private theorem sqSub {a b : ℝ} (h : a ≤ b) : square a ⊆ square b :=
  fun _ hp => ⟨hp.1.trans_le h,hp.2.trans_le h⟩

omit P in
private theorem sqOpen (a : ℝ) : IsOpen (square a) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)

private def ang {a b : ℝ} (h : a ≤ b) : ↥(angle a) → ↥(angle b) :=
  Set.inclusion (fun _ hp => ⟨sqSub h hp.1,hp.2⟩)

omit P in
private theorem angOpen {a b : ℝ} (h : a ≤ b) : IsOpenEmbedding (ang h) := by
  unfold ang
  refine restrictOpen _ ?_
  convert (sqOpen a).preimage (continuous_subtype_val (p := fun p => p ∈ angle b)) using 1
  ext x
  exact ⟨fun e => e.1,fun e => ⟨e,x.property.2⟩⟩

omit P in
private theorem sideOpen {a b : ℝ} {p : Plane → Prop} (h : a ≤ b) :
    IsOpenEmbedding (Set.inclusion (show {z | z ∈ square a ∧ p z} ⊆ {z | z ∈ square b ∧ p z}
      from fun _ e => ⟨sqSub h e.1,e.2⟩)) := by
  refine restrictOpen _ ?_
  convert (sqOpen a).preimage (continuous_subtype_val (p := fun z => z ∈ {z | z ∈ square b ∧ p z})) using 1
  ext x
  exact ⟨fun e => e.1,fun e => ⟨e,x.property.2⟩⟩

section Trim
variable {X : Type} [TopologicalSpace X] {a : Atlas X (d+1)}
  {S : Trace a ∅ k q n} {H : S.Replacement} {l : Fin n} (R : S.RimChart H l)
omit P

/- Restrict in angle coordinates and retain a rectangular collar in the new domain. -/
structure Trim where
  c : ℝ
  sc : R.support < c
  cr : c ≤ R.radius
  domain : Set Plane
  sub : domain ⊆ R.domain
  op : IsOpenEmbedding (Set.inclusion sub)
  halfOpen : ∃ O : Set Plane, IsOpen O ∧ domain = O ∩ {p | 0 ≤ p.2}
  change : ↥(angle c) ≃ₜ domain
  eq : ∀ p, Set.inclusion sub (change p) = R.change (ang cr p)
  w : ℝ
  pos : 0 < w
  le : w ≤ H.width
  collar : Ioo (-w) w ×ˢ Ico 0 w ⊆ domain

/- For a nonempty rim, the center and signed chart equations identify the image
of the origin. With an empty rim we keep the full domain. -/
theorem trimExists (c : ℝ) (sc : R.support < c) (cr : c ≤ R.radius)
    (alt : Nonempty (Rim k q) ∨ c = R.radius) :
    ∃ L : Trim R, L.c = c := by
  let f := R.change ∘ ang cr
  let g := Subtype.val ∘ f
  have ef : IsOpenEmbedding f := R.change.isOpenEmbedding.comp (angOpen cr)
  have eg : IsEmbedding g := IsEmbedding.subtypeVal.comp ef.toIsEmbedding
  have sub : range g ⊆ R.domain := by rintro _ ⟨p,rfl⟩; exact (f p).property
  have op : IsOpenEmbedding (Set.inclusion sub) := by
    apply restrictOpen
    convert ef.isOpen_range using 1
    ext x
    exact ⟨by rintro ⟨p,e⟩; exact ⟨p,Subtype.ext e⟩,by rintro ⟨p,rfl⟩; exact mem_range_self p⟩
  obtain ⟨V,oV,eV⟩ := IsInducing.subtypeVal.isOpen_iff.mp ef.isOpen_range
  obtain ⟨O,oO,eO⟩ := R.openHalf
  have eq : range g = V ∩ O ∩ {p | 0 ≤ p.2} := by
    rw [inter_assoc,← eO]
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨show f p ∈ Subtype.val ⁻¹' V by rw [eV]; exact mem_range_self _,(f p).property⟩
    · rintro ⟨h,m⟩
      obtain ⟨p,hp⟩ := (show (⟨x,m⟩ : ↥R.domain) ∈ range f by rw [← eV]; exact h)
      exact ⟨p,congrArg Subtype.val hp⟩
  obtain ⟨b,pb,cb⟩ := R.collar
  have h0 : ((0,0) : Plane) ∈ R.domain :=
    cb ⟨⟨neg_lt_zero.mpr H.pos,H.pos⟩,le_rfl,pb⟩
  have zero : ((0,0) : Plane) ∈ range g := by
    rcases alt with hz|rfl
    · obtain ⟨z⟩ := hz
      have pc := R.pos.trans sc
      have s : ((0,0) : Plane) ∈ square c := by simp [square,pc]
      let y : ↥(angle c) := ⟨(0,0),s,Or.inl le_rfl⟩
      let v : ↥(quadrant R.radius) := ⟨(0,0),sqSub cr s,le_rfl,le_rfl⟩
      let t : ↥(Ioo (-H.width) H.width) := ⟨0,neg_lt_zero.mpr H.pos,H.pos⟩
      refine ⟨y,?_⟩
      have e : R.chart (z,f y) = R.chart (z,⟨(0,0),h0⟩) := by
        refine (R.blockChart (z,v)).symm.trans ?_
        rw [R.center (z,v) rfl]
        refine Eq.trans ?_ (R.signed z t h0).symm
        rw [H.center l (z,t) rfl,H.newEnd]
        rfl
      exact congrArg (fun p => p.2.val) (R.emb.injective e)
    · exact ⟨R.change.symm ⟨(0,0),h0⟩,congrArg Subtype.val (R.change.apply_symm_apply _)⟩
  obtain ⟨δ,pδ,hδ⟩ := Metric.mem_nhds_iff.mp ((oV.inter oO).mem_nhds
    (show ((0,0) : Plane) ∈ V ∩ O from (show ((0,0) : Plane) ∈ V ∩ O ∩ {p | 0 ≤ p.2}
      by rw [← eq]; exact zero).1))
  refine ⟨⟨c,sc,cr,range g,sub,op,⟨_,oV.inter oO,eq⟩,eg.toHomeomorph,fun p => rfl,
    min δ H.width,lt_min pδ H.pos,min_le_right _ _,?_⟩,rfl⟩
  rw [eq]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨hδ ?_,hy.1⟩
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [sub_zero,abs_of_nonneg (show 0 ≤ y from hy.1)]
  exact max_lt_iff.mpr ⟨(abs_lt.mpr hx).trans_le (min_le_left _ _),hy.2.trans_le (min_le_left _ _)⟩
end Trim

section TrimLemmas
variable {X : Type} [TopologicalSpace X] {a : Atlas X (d+1)}
  {S : Trace a ∅ k q n} {H : S.Replacement} {l : Fin n} {R : S.RimChart H l}
  (L : Trim R)
omit P
namespace Trim

def enter : Rim k q × L.domain → Rim k q × R.domain := Prod.map id (Set.inclusion L.sub)
def leftIn : Rim k q × leftHalf L.c → Rim k q × leftHalf R.radius :=
  Prod.map id (Set.inclusion fun _ h => ⟨sqSub L.cr h.1,h.2⟩)
def rightIn : Rim k q × quadrant L.c → Rim k q × quadrant R.radius :=
  Prod.map id (Set.inclusion fun _ h => ⟨sqSub L.cr h.1,h.2⟩)

theorem enterOpen : IsOpenEmbedding L.enter := IsOpenEmbedding.id.prodMap L.op
theorem leftOpen : IsOpenEmbedding L.leftIn :=
  IsOpenEmbedding.id.prodMap (sideOpen (p := fun z => 0 ≤ z.1) L.cr)
theorem rightOpen : IsOpenEmbedding L.rightIn :=
  IsOpenEmbedding.id.prodMap (sideOpen (p := fun z => z.1 ≤ 0 ∧ 0 ≤ z.2) L.cr)

def chart := R.chart ∘ L.enter

theorem leftEq (x) : S.cyl (R.left (L.leftIn x)) =
    L.chart (x.1,L.change ⟨x.2.val,x.2.property.1,Or.inl x.2.property.2⟩) := by
  rw [R.oldChart]
  unfold chart enter
  simp only [Function.comp_apply,Prod.map_apply,L.eq]
  rfl

theorem rightEq (x) : S.disk l (R.right (L.rightIn x)) =
    L.chart (x.1,L.change ⟨x.2.val,x.2.property.1,Or.inr x.2.property.2.2⟩) := by
  rw [R.blockChart]
  unfold chart enter
  simp only [Function.comp_apply,Prod.map_apply,L.eq]
  rfl

theorem zoneEq : L.chart '' {p | (L.change.symm p.2).val ∈ square R.support} = R.zone := by
  apply Subset.antisymm
  · rintro _ ⟨⟨z,y⟩,hy,rfl⟩
    obtain ⟨p,rfl⟩ := L.change.surjective y
    refine ⟨(z,Set.inclusion L.sub (L.change p)),?_,rfl⟩
    simp only [mem_ofPred_eq,L.eq,Homeomorph.symm_apply_apply] at hy ⊢
    exact hy
  · rintro _ ⟨⟨z,y⟩,hy,rfl⟩
    obtain ⟨p,rfl⟩ := R.change.surjective y
    simp only [mem_ofPred_eq,Homeomorph.symm_apply_apply] at hy
    let u : ↥(angle L.c) := ⟨p.val,sqSub L.sc.le hy,p.property.2⟩
    refine ⟨(z,L.change u),?_,?_⟩
    · simp only [mem_ofPred_eq,Homeomorph.symm_apply_apply]; exact hy
    · unfold chart enter
      simp only [Function.comp_apply,Prod.map_apply,L.eq]
      rfl

/- The image of the closed support square is compact and stays in the restricted chart. -/
theorem zoneClosedIn [T2Space X] : closure R.zone ⊆ range L.chart := by
  let b := R.support
  let K : Set ↥(angle L.c) := {x | |x.val.1| ≤ b ∧ |x.val.2| ≤ b}
  have ck : IsCompact K := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have eq : Subtype.val '' K = (Icc (-b) b ×ˢ Icc (-b) b) ∩
        ({p : Plane | 0 ≤ p.1} ∪ {p : Plane | 0 ≤ p.2}) := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨abs_le.mp hx.1,abs_le.mp hx.2⟩,x.property.2⟩
      · rintro ⟨⟨h,g⟩,o⟩
        exact ⟨⟨p,⟨(abs_le.mpr h).trans_lt L.sc,(abs_le.mpr g).trans_lt L.sc⟩,o⟩,
          ⟨abs_le.mpr h,abs_le.mpr g⟩,rfl⟩
    rw [eq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le continuous_const continuous_fst).union (isClosed_le continuous_const continuous_snd))
  have cl : Continuous L.chart := R.emb.continuous.comp L.enterOpen.continuous
  refine (closure_minimal ?_ ((isCompact_univ.prod (ck.image L.change.continuous)).image cl).isClosed).trans
    (image_subset_range _ _)
  rw [← L.zoneEq]
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,⟨mem_univ _,L.change.symm p.2,⟨hp.1.le,hp.2.le⟩,L.change.apply_symm_apply _⟩,rfl⟩

end Trim
end TrimLemmas
theorem goodTrim : ∃ L : Trim ((P.block i).J.rimChart (P.block i).j),
    ∀ x, (((P.block i).J.rimChart (P.block i).j).left (L.leftIn x)).1 ∈ ((P.block i).J.tube (P.block i).j) := by
  obtain ⟨c,sc,cr,alt,h⟩ := P.radiusRoom i
  obtain ⟨L,rfl⟩ := trimExists _ c sc cr alt
  exact ⟨L,fun x => h _ x.2.property.1⟩

def cut := (P.goodTrim i).choose

theorem cutIn (x) : (P.cut i).chart x ∈ P.patch i := by
  let L := P.cut i
  rw [P.patchEq i]
  obtain ⟨z,y⟩ := x
  obtain ⟨p,rfl⟩ := L.change.surjective y
  by_cases h : 0 ≤ p.val.1
  · let v : Rim k q × leftHalf L.c := (z,⟨p.val,p.property.1,h⟩)
    exact Or.inl ⟨_,(P.goodTrim i).choose_spec v,L.leftEq v⟩
  · let v : Rim k q × quadrant L.c :=
      (z,⟨p.val,p.property.1,le_of_not_ge h,p.property.2.resolve_left h⟩)
    exact Or.inr ⟨_,L.rightEq v⟩

theorem zoneIn : closure ((P.block i).J.rimChart (P.block i).j).zone ⊆ P.patch i := by
  intro y hy
  obtain ⟨x,rfl⟩ := (P.cut i).zoneClosedIn hy
  exact P.cutIn i x

/- Eventual bounds on the right of zero also work for an empty index set. -/
theorem uniformWidth : ∃ w : ℝ, 0 < w ∧ ∀ l, w ≤ (P.cut l).w := by
  have ev : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ l, w ≤ (P.cut l).w :=
    eventually_all.mpr fun l => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (P.cut l).pos)
  have pos : ∀ᶠ w in 𝓝[>] (0:ℝ), 0 < w := self_mem_nhdsWithin
  exact (pos.and ev).exists

def width := P.uniformWidth.choose
theorem positive : 0 < P.width := P.uniformWidth.choose_spec.1
theorem small : P.width ≤ (P.cut i).w := P.uniformWidth.choose_spec.2 i

def narrow : Rim k q × Ioo (-P.width) P.width → Rim k q × Ioo (-(P.block i).J.H.width) (P.block i).J.H.width :=
  let h := (P.small i).trans (P.cut i).le
  Prod.map id (Set.inclusion (Ioo_subset_Ioo (neg_le_neg h) h))

theorem narrowOpen : IsOpenEmbedding (P.narrow i) :=
  IsOpenEmbedding.id.prodMap (restrictOpen _ (isOpen_Ioo.preimage continuous_subtype_val))

def strip := (P.block i).J.H.upper ∘ ((P.block i).J.H.seam (P.block i).j ∘ P.narrow i)

theorem stripIn (x) : P.strip i x ∈ P.patch i := by
  let L := P.cut i
  have m : (x.2.val,(0:ℝ)) ∈ L.domain := L.collar
    ⟨Ioo_subset_Ioo (neg_le_neg (P.small i)) (P.small i) x.2.property,le_rfl,L.pos⟩
  have eq : L.chart (x.1,⟨_,m⟩) = P.strip i x :=
    ((P.block i).J.rimChart (P.block i).j).signed x.1 (P.narrow i x).2 (L.sub m)
  rw [← eq]
  exact P.cutIn i _

theorem stripHigh (x) : P.strip i x ∈ T.high := by
  apply (P.highPatch i (P.stripIn i x)).mpr
  rw [← (P.block i).J.H.image]
  exact mem_range_self _

theorem stripCenter (x) (h : x.2.val = 0) :
    P.strip i x = T.disk i (SurgeryData.free (rim x.1.swap)) := by
  unfold strip
  rw [Function.comp_apply,Function.comp_apply,(P.block i).J.H.center (P.block i).j _ h,(P.block i).J.H.newEnd,(P.block i).disk]
  rfl

theorem stripOld (x) :
    P.strip i x ∈ range (fun z : T.keptSet => T.cyl (z.val,1)) ↔ 0 ≤ x.2.val := by
  rw [← (show (P.block i).J.H.seam (P.block i).j (P.narrow i x) ∈ range (P.block i).J.H.keep ↔ 0 ≤ x.2.val from
    ((P.block i).J.H.sides (P.block i).j (P.narrow i x)).1)]
  constructor
  · rintro ⟨z,hz⟩
    have v : z.val ∈ P.tube i := (TubeBlock.cyl_iff T i _ (P.room i).2 (z.val,1)).mp
      (by rw [show T.cyl (z.val,1) = P.strip i x from hz]; exact P.stripIn i x)
    let y := (P.block i).e.symm ⟨z.val,v⟩
    have ey : ((P.block i).e y).val = z.val := congrArg Subtype.val ((P.block i).e.apply_symm_apply _)
    have hy : y.val ∈ (P.block i).S.keptSet := (P.keptIff i y).mp (by rw [ey]; exact z.property)
    refine ⟨⟨_,hy⟩,(P.block i).J.H.emb.injective ?_⟩
    rw [(P.block i).J.H.oldEnd]
    change (P.block i).S.cyl (y.val,1) = _
    rw [← (P.block i).cyl,ey]
    exact hz
  · rintro ⟨z,hz⟩
    have e : (P.block i).S.cyl (z.val,1) = P.strip i x :=
      ((P.block i).J.H.oldEnd z).symm.trans (congrArg (P.block i).J.H.upper hz)
    have v : z.val ∈ ((P.block i).J.tube (P.block i).j) := by
      apply (TubeBlock.cyl_iff (P.block i).S (P.block i).j _ ((P.block i).J.room (P.block i).j).2 (z.val,1)).mp
      rw [e,← P.patchEq i]
      exact P.stripIn i x
    exact ⟨⟨_,(P.keptIff i ⟨z.val,v⟩).mpr z.property⟩,((P.block i).cyl ⟨z.val,v⟩ 1).trans e⟩

theorem stripNew (x) :
    P.strip i x ∈ range (T.disk i ∘ SurgeryData.free) ↔ x.2.val ≤ 0 := by
  rw [← (show (P.block i).J.H.seam (P.block i).j (P.narrow i x) ∈ range ((P.block i).J.H.insert (P.block i).j) ↔ x.2.val ≤ 0 from
    ((P.block i).J.H.sides (P.block i).j (P.narrow i x)).2),← (P.block i).disk]
  exact ⟨by rintro ⟨z,hz⟩; exact ⟨z,(P.block i).J.H.emb.injective (((P.block i).J.H.newEnd _ _).trans hz)⟩,
    by rintro ⟨z,hz⟩; exact ⟨z,((P.block i).J.H.newEnd _ _).symm.trans (congrArg (P.block i).J.H.upper hz)⟩⟩

theorem stripProduct {M : Body.{0} d} {u : M.X → W.X} (eu : IsEmbedding u)
    (im : range u = T.high) (mu : ∀ x, matchesAt (charts M.smooth) (tests (patches W.smooth.smoothStructure.val)) u x)
    {v : Rim k q × Ioo (-P.width) P.width → M.X} (e : u ∘ v = P.strip i) :
    openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))) (charts M.smooth) v := by
  have op := ((P.block i).J.H.product (P.block i).j).1.comp (P.narrowOpen i)
  have ev : IsEmbedding v := (IsEmbedding.of_comp_iff eu).mp (by rw [e]; exact (P.block i).J.H.emb.comp op.toIsEmbedding)
  refine ⟨⟨ev,isOpen_iff_mem_nhds.mpr ?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    have h : range (u ∘ v) ∈ 𝓝[range u] (u (v x)) := by
      change range (u ∘ v) ∈ 𝓝[range u] ((u ∘ v) x)
      rw [im,e]
      apply P.highLE i (P.stripIn i x)
      rw [← (P.block i).J.H.image]
      exact inRange (P.block i).J.H.emb op x
    rw [← eu.toIsInducing.map_nhds_eq,mem_map] at h
    exact mem_of_superset h (by rintro _ ⟨y,hy⟩; exact ⟨y,eu.injective hy⟩)
  · intro z r s f t ht
    refine (((P.block i).J.H.product (P.block i).j).2 _ r s (P.narrow i ∘ f) t rfl).trans ?_
    refine ((P.block i).J.H.smooth _ r s ((P.block i).J.H.seam (P.block i).j ∘ (P.narrow i ∘ f)) t rfl).trans ?_
    change tests (patches W.smooth.smoothStructure.val) s (P.strip i ∘ f) t ↔ _
    rw [← e]
    exact (mu _ r s (v ∘ f) t rfl).symm


omit P in
/- The kept set is closed as the inverse image of the compact upper level.
The map from the sum of the two compact pieces is therefore a closed surjection. -/
private theorem quotientEnds {M : Body.{0} d} {u : M.X → W.X}
    (co : CompactSpace M.X) (eu : IsEmbedding u) (im : range u = T.high)
    {K : T.keptSet → M.X} {F : Fin n → Wall q k → M.X}
    (ek : IsEmbedding K) (ef : ∀ l, IsEmbedding (F l))
    (hk : ∀ z, u (K z) = T.cyl (z.val,1))
    (hf : ∀ l y, u (F l y) = T.disk l (SurgeryData.free y)) :
    IsQuotientMap (Sum.elim K (Function.uncurry F)) := by
  let := T.compact
  let := M.smooth.topologicalManifold.hausdorff
  have cl : IsClosed T.high := im ▸ (isCompact_range eu.continuous).isClosed
  have ck : IsClosed T.keptSet := by
    rw [show T.keptSet = (fun x => T.cyl (x,1)) ⁻¹' T.high from
      Set.ext fun x => (endHigh T x).symm]
    exact cl.preimage (T.cylinder.continuous.comp (continuous_id.prodMk continuous_const))
  let : CompactSpace ↥T.keptSet := isCompact_iff_compactSpace.mp ck.isCompact
  have cont : Continuous (Sum.elim K (Function.uncurry F)) :=
    ek.continuous.sumElim (continuous_prod_of_discrete_left.mpr fun l => (ef l).continuous)
  apply cont.isClosedMap.isQuotientMap cont
  intro y
  have hy : u y ∈ T.high := im ▸ mem_range_self y
  rw [highSplit] at hy
  rcases hy with ⟨x,hx⟩|h
  · exact ⟨.inl x,eu.injective ((hk x).trans hx)⟩
  obtain ⟨l,z,hz⟩ := mem_iUnion.mp h
  exact ⟨.inr (l,z),eu.injective ((hf l z).trans hz)⟩

def Fits (H : T.Replacement) :=
  H.width = P.width ∧ ∀ l z t (h : (t.val,(0:ℝ)) ∈ (P.cut l).domain),
    (P.cut l).chart (z,⟨(t.val,0),h⟩) = H.upper (H.seam l (z,t))

/- Lift the two faces and all shortened seams through the given upper embedding. -/
theorem replacement : ∃ H : T.Replacement, P.Fits H := by
  obtain ⟨M,u,co,eu,im,mu,side⟩ := P.level
  have existsK (x : T.keptSet) : ∃ y, u y = T.cyl (x.val,1) :=
    (show T.cyl (x.val,1) ∈ range u by rw [im]; exact (endHigh T _).mpr x.property)
  have existsF (l) (z : Wall q k) : ∃ y, u y = T.disk l (SurgeryData.free z) :=
    (show T.disk l (SurgeryData.free z) ∈ range u by rw [im]; exact newHigh T _ _)
  have existsV (l) (x) : ∃ y, u y = P.strip l x :=
    (show P.strip l x ∈ range u by rw [im]; exact P.stripHigh l x)
  choose K hk using existsK
  choose F hf using existsF
  choose v hv using existsV
  have ek : IsEmbedding K := by
    rw [← IsEmbedding.of_comp_iff eu,show u ∘ K = _ from funext hk]
    have a : IsEmbedding (fun x : T.N.X => (x,(1:I))) :=
      IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst
        (continuous_id.prodMk continuous_const)
    exact T.cylinder.comp (a.comp IsEmbedding.subtypeVal)
  have ef (l) : IsEmbedding (F l) := by
    rw [← IsEmbedding.of_comp_iff eu,show u ∘ F l = _ from funext (hf l)]
    exact P.freeEmb l
  refine ⟨{
    M := M
    compact := co
    upper := u
    emb := eu
    image := im
    smooth := mu
    side := side
    keep := K
    insert := F
    kept := ek
    inserted := ef
    apart := ?_
    keepSmooth := ?_
    insertSmooth := ?_
    meet := ?_
    quotientMap := quotientEnds co eu im ek ef hk hf
    oldEnd := hk
    newEnd := hf
    width := P.width
    pos := P.positive
    seam := v
    product := fun l => P.stripProduct l eu im mu (funext (hv l))
    center := ?_
    sides := ?_ },rfl,?_⟩
  · intro l m ne
    apply disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,e⟩
    exact disjoint_left.mp (T.separate ne) ⟨_,(hf l z).symm⟩
      ⟨_,(hf m w).symm.trans (congrArg u e)⟩
  · intro z r s f t ht
    refine (P.endSmooth z r s f t ht).trans ?_
    have e : u ∘ (K ∘ f) = (fun x : T.keptSet => T.cyl (x.val,1)) ∘ f :=
      funext fun y => hk (f y)
    refine Iff.trans ?_ (mu _ r s (K ∘ f) t rfl).symm
    rw [e]
  · intro l z r s f t ht
    refine (P.freeSmooth l z r s f t ht).trans ?_
    have e : u ∘ (F l ∘ f) = (T.disk l ∘ SurgeryData.free) ∘ f := funext fun y => hf l (f y)
    refine Iff.trans ?_ (mu _ r s (F l ∘ f) t rfl).symm
    rw [e]
  · intro x l y
    rw [← eu.injective.eq_iff,hk,hf]
    exact meetEq T _ _ _
  · intro l x h
    apply eu.injective
    rw [hv,hf,P.stripCenter l x h]
  · intro l x
    constructor
    · rw [← P.stripOld l x]
      exact ⟨by rintro ⟨z,e⟩; exact ⟨z,(hk z).symm.trans ((congrArg u e).trans (hv l x))⟩,
        by rintro ⟨z,e⟩; exact ⟨z,eu.injective ((hk z).trans (e.trans (hv l x).symm))⟩⟩
    · rw [← P.stripNew l x]
      exact ⟨by rintro ⟨z,e⟩; exact ⟨z,(hf l z).symm.trans ((congrArg u e).trans (hv l x))⟩,
        by rintro ⟨z,e⟩; exact ⟨z,eu.injective ((hf l z).trans (e.trans (hv l x).symm))⟩⟩
  · intro l z t h
    refine Eq.trans ?_ (hv l (z,t)).symm
    exact ((P.block l).J.rimChart (P.block l).j).signed z (P.narrow l (z,t)).2 ((P.cut l).sub h)

theorem rimExists {H : T.Replacement} (fit : P.Fits H) :
    ∃ C : T.RimChart H i, C.zone = ((P.block i).J.rimChart (P.block i).j).zone := by
  let R := (P.block i).J.rimChart (P.block i).j
  let L := P.cut i
  let l := R.left ∘ L.leftIn
  have inside : ∀ x, (l x).1 ∈ ((P.block i).J.tube (P.block i).j) := (P.goodTrim i).choose_spec
  have le : H.width ≤ L.w := fit.1.symm ▸ P.small i
  refine ⟨{
    radius := L.c
    support := R.support
    pos := R.pos
    small := L.sc
    domain := L.domain
    half := L.sub.trans R.half
    openHalf := L.halfOpen
    change := L.change
    chart := L.chart
    emb := R.emb.comp L.enterOpen.toIsEmbedding
    product := fun z r s f t _ => R.product _ r s (L.enter ∘ f) t rfl
    neighborhood := ?_
    edge := fun z => (P.highPatch i (P.cutIn i z)).trans (R.edge (L.enter z))
    collar := ⟨L.w,L.pos,fun _ h => L.collar ⟨Ioo_subset_Ioo (neg_le_neg le) le h.1,h.2⟩⟩
    signed := fit.2 i
    left := P.move i l inside
    right := R.right ∘ L.rightIn
    leftProduct := P.moved i ⟨R.leftProduct.1.comp L.leftOpen,
      fun z r s f t _ => R.leftProduct.2 _ r s (L.leftIn ∘ f) t rfl⟩ inside
    rightProduct := ⟨R.rightProduct.1.comp L.rightOpen,
      fun z r s f t _ => R.rightProduct.2 _ r s (L.rightIn ∘ f) t rfl⟩
    leftFace := fun p => R.leftFace (L.leftIn p)
    rightWall := fun p => R.rightWall (L.rightIn p)
    rightFree := fun p => R.rightFree (L.rightIn p)
    center := fun p h => R.center (L.rightIn p) h
    oldChart := fun p => ((P.block i).cyl ⟨_,inside p⟩ (l p).2).trans (L.leftEq p)
    blockChart := ?_ },L.zoneEq⟩
  · intro z
    apply P.regionLE i (P.cutIn i z)
    exact nhdsWithin_le_of_mem (R.neighborhood (L.enter z)) (inRange R.emb L.enterOpen z)
  · intro p
    rw [← (P.block i).disk]
    exact L.rightEq p

omit P in
theorem rounded : roundedSpec := by
  intro d k q n W T P
  obtain ⟨H,fit⟩ := P.replacement
  choose R zone using fun i => P.rimExists i fit
  refine ⟨{
    dim := P.dim
    H := H
    rimChart := R
    original := ?_
    added := ?_
    glue := ?_
    tube := P.tube
    room := P.room
    collared := P.collar
    apart := P.apart
    inside := P.inside
    localize := ?_
    separate := ?_
    start := P.start
    finish := P.finish
    bottom := P.bottom
    top := P.top
    exterior := P.exterior },rfl⟩
  · intro z out ne
    by_cases h : z.1 ∈ ⋃ l, range (T.foot l)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      apply P.oldRegular i z ((P.room i).2 hi) _ ne
      rw [← zone i]
      exact fun hz => out (mem_iUnion.mpr ⟨i,hz⟩)
    · exact T.product z h
  · intro i p out h
    rw [zone i,← (P.block i).disk] at out
    rw [← (P.block i).disk]
    exact (P.block i).J.added (P.block i).j p out h
  · intro i z out
    apply P.wallTransfer i
    apply (P.block i).J.glue
    rw [← (P.block i).cyl ⟨(P.block i).S.foot (P.block i).j z,((P.block i).J.room (P.block i).j).2 (mem_range_self z)⟩ 1,(P.block i).foot,← zone i]
    exact out
  · intro i z hz
    rw [zone i] at hz
    exact (TubeBlock.cyl_iff T i _ (P.room i).2 z).mp (P.zoneIn i hz)
  · intro i l ne
    rw [zone i]
    apply disjoint_left.mpr
    rintro _ hz ⟨z,rfl⟩
    exact ne ((TubeBlock.disk_iff T i _ (P.away i) l z).mp
      (P.zoneIn i (subset_closure hz))).symm

end LocalRounding
end IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel


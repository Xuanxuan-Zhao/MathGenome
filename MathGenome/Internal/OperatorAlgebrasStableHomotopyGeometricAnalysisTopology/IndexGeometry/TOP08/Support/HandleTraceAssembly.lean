import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Corners.LocalAndResolvedGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleTraceAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Filter Structures Refinement Assembly Admissibility PolyMetric Classical
open scoped ContDiff unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {A : Set (Patch X F)} {K : Mesh E}

omit [T2Space X] [FiniteDimensional ℝ F] in
/-- Evaluate a completed stage directly on a compact region. Charts hitting its
boundary need only be embeddings, since extension takes place in its interior. -/
theorem regionTriangulation (fam : ChartFamily A) {f : E → X} (adm : Admissible A K f)
    (full : univ ⊆ interior (f '' space K)) :
    ∃ h : Triangulation K.toComplex X, RegularFaces A K.toComplex h ∧
      ∀ x, h x = f (eval K x.val) := by
  let : CompactSpace ↥(realization K.toComplex) :=
    isCompact_iff_compactSpace.mp (compact_real K.fin)
  have cv : Continuous (eval K) := by
    change Continuous (fun x => eval K x)
    simp only [eval,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    fun_prop
  have maps : MapsTo (eval K) (realization K.toComplex) (space K) :=
    fun _ h => (eval_space K).subset ⟨_,h,rfl⟩
  let v : ↥(realization K.toComplex) → ↥(space K) := fun x => ⟨_,maps x.property⟩
  have emb : IsEmbedding v := (Continuous.isClosedEmbedding
    ((cv.comp continuous_subtype_val).subtype_mk _)
    (show Function.Injective v from fun x y h =>
      Subtype.ext (eval_inj K x.property y.property (congrArg Subtype.val h)))).isEmbedding
  have e := adm.1.comp emb
  have sur : Function.Surjective ((space K).domRestrict f ∘ v) := by
    intro y
    obtain ⟨z,hz,rfl⟩ := interior_subset (full (mem_univ y))
    obtain ⟨u,hu,rfl⟩ := (eval_space K).symm.subset hz
    exact ⟨⟨u,hu⟩,rfl⟩
  refine ⟨e.toHomeomorphOfSurjective sur,?_,fun _ => rfl⟩
  intro s hs a ha x hx ax
  have bary (y : ↥(realization K.toComplex)) (hy : y.val ∈ faceSet s) :
      eval K y.val ∈ hull s := (eval_hull hs).subset ⟨_,hy,rfl⟩
  obtain ⟨g,⟨dg,eq⟩,rank⟩ := (adm.2 a ha).2 s hs _ (bary x hx) ax
  have cf := continuousOn_iff_continuous_domRestrict.mpr adm.1.continuous
  have dom : ∀ᶠ z in 𝓝[hull s] (eval K x.val), f z ∈ a.dom :=
    (cf.mono (in_space hs) _ (bary x hx)).preimage_mem_nhdsWithin ((fam.2.1 a ha).1.mem_nhds ax)
  have t : Tendsto (baryMap s) (𝓝 (coords s x.val)) (𝓝 (eval K x.val)) := by
    rw [← bary_face hs hx]
    exact (baryMap s).continuous.continuousAt
  obtain ⟨U,hU,o,m⟩ := _root_.mem_nhds_iff.mp
    (t.eventually (dg.and (eventually_nhdsWithin_iff.mp (dom.and eq))))
  refine ⟨U,o,m,g ∘ baryMap s,fun y hy =>
    ((hU hy).1.comp y (baryMap s).contDiff.contDiffAt).contDiffWithinAt,?_,?_⟩
  · change InjOn (fderiv ℝ (g ∘ baryMap s) (coords s x.val)) _
    rw [fderiv_comp _ ((hU m).1.differentiableAt (by simp)) (baryMap s).differentiableAt,
      (baryMap s).fderiv,bary_face hs hx]
    intro u hu w hw h
    have b := rank (bary_dir s hu) (bary_dir s hw) h
    rw [bary_apply,bary_apply] at b
    exact funext fun i => (K.indep s hs).eq_of_sum_eq_sum
      (show ∑ j, u j = ∑ j, w j from Eq.trans hu (Eq.symm hw)) b i (Finset.mem_univ _)
  · intro y hy my
    change coords s y.val ∈ U at my
    have H := (hU my).2
    change baryMap s (coords s y.val) ∈ hull s → _ at H
    rw [bary_face hs hy] at H
    change f (eval K y.val) ∈ a.dom ∧ g (baryMap s (coords s y.val)) = _
    rw [bary_face hs hy]
    exact ⟨(H (bary y hy)).1,(H (bary y hy)).2.symm⟩

variable [CompactSpace X]

/-- Complete a partial triangulation while fixing a finite collection of
smaller panels. The protected subset C can be strictly smaller than R.D. -/
theorem fillPanels (fam : ChartFamily A) (R : Frame X) (p : R.E → X)
    (inv : ∀ x ∈ R.D, p (R.code x) = x)
    (D : Set (Piece X)) (fin : D.Finite)
    (inc : ∀ B ∈ D, R.Includes B.frame)
    {C T : Set X} (sub : C ⊆ R.D) (prot : ∀ B ∈ D, range B.j ⊆ C)
    (ct : IsCompact T) (it : T ⊆ interior R.D)
    (boxes : ∀ x ∈ (interior T)ᶜ, ∃ U, Box A C U ∧ x ∈ interior U)
    (K₀ : Mesh R.E) (init : Admissible A K₀ p) (eq₀ : space K₀ = R.code '' R.D) :
    ∃ Q : Simplices X, RegularFaces A Q.K Q.h ∧ ∀ B ∈ D, Q.Fits B.H B.j := by
  let M := ⋃ B ∈ D, B.marks
  let N := (fun W => R.code '' W) '' M
  have mc : ∀ W ∈ M, W ⊆ C := by
    intro W h
    obtain ⟨B,hb,h⟩ := mem_iUnion₂.mp h
    rcases h with rfl|⟨s,_,rfl⟩
    · exact prot B hb
    exact (image_subset_range _ _).trans (prot B hb)
  have family : Family (R.code '' R.D) N := by
    refine ⟨R.poly,(fin.biUnion fun B _ => B.marks_fin).image _,?_⟩
    rintro _ ⟨W,hw,rfl⟩
    refine ⟨?_,image_mono ((mc W hw).trans sub)⟩
    obtain ⟨B,hb,h⟩ := mem_iUnion₂.mp hw
    exact B.marks_image h (inc B hb)
  have fam₀ : Family (space K₀) N := eq₀.symm ▸ family
  obtain ⟨L,eqL,rl⟩ := common _ _ _ ((family_hulls K₀.fin).union fam₀)
  have el := eqL.trans eq₀
  have adm := Comparison.admissible_sub init
    (sub_of_respects eqL (fun s hs => (rl _ (Or.inl ⟨s,hs,rfl⟩)).1))
  have img (Y : Set X) (hy : Y ⊆ R.D) : p '' (R.code '' Y) = Y := by
    rw [image_image]
    exact (show EqOn (p ∘ R.code) id Y from fun x hx => inv x (hy hx)).image_eq.trans (image_id _)
  have st : Stage A (R.code '' C) p N T := by
    refine ⟨R.E,R.ng,R.ns,R.fd,L,p,id,LinearMap.id,adm,?_,?_,fun _ _ => ⟨rfl,rfl⟩,?_⟩
    · rwa [el,img _ Subset.rfl]
    · rw [el]
      exact image_mono sub
    · intro W hw
      rw [image_id]
      exact (rl W (Or.inr hw)).1
  obtain ⟨V,ng,ns,fd,K,f,j,π,hf,full,mj,ej,res⟩ :=
    assemble fam family.2.1 ct st (by rw [img C sub]; exact boxes)
  obtain ⟨h,r,eh⟩ := regionTriangulation fam hf full
  let Q : Simplices X := ⟨V,K.toComplex,K.fin,h⟩
  have key (x : ↥(realization K.toComplex)) (hx : h x ∈ C) :
      j (R.code (h x)) = eval K x.val := by
    have m := mem_image_of_mem R.code hx
    apply injOn_iff_injective.mpr hf.1.injective (mj m)
      ((eval_space K).subset ⟨_,x.property,rfl⟩)
    rw [(ej _ m).2,inv _ (sub hx),eh]
  refine ⟨Q,r,fun B hb => ?_⟩
  obtain ⟨a,ha⟩ := (inc B hb).2.2
  apply B.fits_of_marks _ (B.read.comp (a.comp (π.comp (eval K))))
  · intro y
    have cy := prot _ hb (mem_range_self y)
    have hx : h (h.symm (B.j y)) ∈ C := by rwa [h.apply_symm_apply]
    change B.read (a (π (eval K (h.symm (B.j y)).val))) = _
    rw [← key _ hx,h.apply_symm_apply,(ej _ (mem_image_of_mem _ cy)).1]
    exact (congrArg B.read (ha (show B.j y ∈ B.frame.D from mem_range_self _))).trans
      (B.read_code y)
  · intro W hw
    have mw : W ∈ M := mem_iUnion₂.mpr ⟨B,hb,hw⟩
    refine ⟨B.closed_mark hw,Assembly.subcomplex K (j '' (R.code '' W)),fun _ hs => hs.1,?_⟩
    intro x
    apply (mem_subcomplex (res _ ⟨W,mw,rfl⟩) x).trans
    change eval K x.val ∈ j '' (R.code '' W) ↔ h x ∈ W
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,e⟩
      have c := mc _ mw hy
      rwa [eh,← e,(ej _ (mem_image_of_mem _ c)).2,inv _ (sub c)]
    exact fun hx => ⟨_,mem_image_of_mem _ hx,key x (mc _ mw hx)⟩

open SmoothManifolds.CornerData SmoothManifolds.ModelData
omit [T2Space X] [CompactSpace X] in
theorem cornerFamily {n : ℕ} (W : CornerManifold n X) :
    ChartFamily (cornerAtlas W) := by
  refine ⟨(describes_corner W).cover,(describes_corner W).chart,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ x ⟨hx,hy⟩
  let e := a.2.symm.trans b.2
  have src (y) (h : y ∈ a.2.source) (k : y ∈ b.2.source) : a.2 y ∈ e.source := by
    refine ⟨a.2.map_source h,?_⟩
    change a.2.symm (a.2 y) ∈ b.2.source
    rwa [a.2.left_inv h]
  have c := W.maximal.1.2 a ha b hb
  obtain ⟨V,o,m,g,dg,ag⟩ := c.1 ⟨_,src x hx hy⟩
  let H : OrthantExtension e.source e (a.2 x) :=
    ⟨V,o,m,g,dg,fun y h hy => ag ⟨y,h⟩ hy⟩
  obtain ⟨u,eq,-⟩ := SmoothManifolds.Corners.transition_cone e c.1 c.2 _ (src x hx hy) H
  refine ⟨g,?_,?_,?_⟩
  · filter_upwards [o.mem_nhds m] with z hz using dg.contDiffAt (o.mem_nhds hz)
  · change Function.Bijective (fderiv ℝ H.map (a.2 x).val)
    rw [← eq]
    exact u.bijective
  have co := continuousAt_subtype_val.comp (a.2.continuousAt hx)
  filter_upwards [a.2.open_source.mem_nhds hx,b.2.open_source.mem_nhds hy,
    co.preimage_mem_nhds (o.mem_nhds m)] with y h k v
  have ep := H.agrees (a.2 y) (src y h k) v
  change g (a.2 y).val = (b.2 (a.2.symm (a.2 y))).val at ep
  rw [a.2.left_inv h] at ep
  exact ep.symm

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ F] in
theorem windowFamily (fam : ChartFamily A) (Y : Set X) :
    ChartFamily (windows (pullPatch (Subtype.val : ↥Y → X) '' A)) := by
  constructor
  · intro x
    obtain ⟨a,ha,hx⟩ := fam.1 x.val
    exact ⟨pullPatch Subtype.val a,⟨(fam.2.1 a ha).1.preimage continuous_subtype_val,
      _,⟨a,ha,rfl⟩,Subset.rfl,rfl⟩,hx⟩
  constructor
  · rintro a ⟨o,_,⟨b,hb,rfl⟩,sub,eq⟩
    refine ⟨o,?_⟩
    rw [eq]
    let j : ↥a.dom → ↥b.dom := fun x => ⟨x.val.val,sub x.property⟩
    have ej : IsEmbedding j := by
      apply IsEmbedding.subtypeVal.of_comp_iff.mp
      exact (IsEmbedding.subtypeVal (p := fun x : X => x ∈ Y)).comp IsEmbedding.subtypeVal
    exact (fam.2.1 b hb).2.comp ej
  rintro a ⟨_,_,⟨u,hu,rfl⟩,su,eu⟩ b ⟨_,_,⟨v,hv,rfl⟩,sv,ev⟩ x ⟨hx,hy⟩
  obtain ⟨g,dg,bij,eq⟩ := fam.2.2 u hu v hv x.val ⟨su hx,sv hy⟩
  rw [eu,ev]
  exact ⟨g,dg,bij,continuous_subtype_val.continuousAt.eventually eq⟩

section Geometry
variable {d : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
  (D : Schedule B L U S c)

omit [CompactSpace X] in
theorem pastInterior (i : Fin (d+2)) {x : X} (hx : x ∈ D.past (i.val+1))
    (away : x ∉ (D.after i).top) :
    D.past (i.val+1) ∈ 𝓝 x ∧ x ∉ U := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [D.full _ (by simp)]
    exact ⟨univ_mem,D.last ▸ away⟩
  | cast i ih =>
    let j := i.succ
    have hp : x ∈ D.past j.val := hx
    have nt : x ∉ (D.trace j).region := by
      intro h
      exact away ((D.next i).subset ((D.meet j).subset ⟨hp,h⟩))
    have nr : x ∉ range (D.after j).map := by
      intro h
      have hi := (D.join j).subset ⟨Or.inl hp,h⟩
      apply nt
      rcases hi with ⟨p,_,rfl⟩|z
      · exact Or.inl (mem_range_self _)
      obtain ⟨k,p,_,rfl⟩ := mem_iUnion.mp z
      exact Or.inr (mem_iUnion.mpr ⟨k,mem_range_self _⟩)
    have hnext : x ∈ D.past (j.val+1) :=
      (D.step j).symm.subset (Or.inl (Or.inl hp))
    obtain ⟨nh,nu⟩ := ih hnext (fun h => nr ((D.after j).top_subset h))
    rw [D.step j] at nh
    refine ⟨?_,nu⟩
    filter_upwards [nh,(region_closed _).isOpen_compl.mem_nhds nt,
      (strip_closed D _ (Or.inr ⟨j,rfl⟩)).isOpen_compl.mem_nhds nr] with y hy ht hr
    exact (hy.resolve_right hr).resolve_right ht

omit [CompactSpace X] in
theorem traceInterior (i : Fin (d+2)) {x : X} (hx : x ∈ (D.trace i).region)
    (lo : x ∉ (D.trace i).low) (hi : x ∉ (D.trace i).high) :
    (D.trace i).region ∈ 𝓝 x ∧ x ∉ L ∪ U := by
  have np : x ∉ D.past i.val := fun h => lo ((D.meet i).subset ⟨h,hx⟩)
  have nr : x ∉ range (D.after i).map := fun h => hi ((D.join i).subset ⟨Or.inr hx,h⟩)
  have inc (n : ℕ) (hn : n ≤ d+2) : L ⊆ D.past n := by
    induction n with
    | zero =>
      rw [D.begin_eq]
      apply D.start.symm.subset.trans
      exact fun y hy => ⟨(⟨y,hy⟩,0),D.initial.zero _⟩
    | succ n ih =>
      let j : Fin (d+2) := ⟨n,by omega⟩
      rw [D.step j]
      exact fun y hy => Or.inl (Or.inl (ih (by omega) hy))
  obtain ⟨nh,nu⟩ := pastInterior D i ((D.step i).symm.subset (Or.inl (Or.inr hx)))
    (fun h => nr ((D.after i).top_subset h))
  refine ⟨?_,fun h => h.elim (fun m => np (inc _ i.isLt.le m)) nu⟩
  rw [D.step i] at nh
  filter_upwards [nh,(past_closed D _).isOpen_compl.mem_nhds np,
    (strip_closed D _ (Or.inr ⟨i,rfl⟩)).isOpen_compl.mem_nhds nr] with y hy hp hr
  exact (hy.resolve_right hr).resolve_left hp
end Geometry

/-- A point in the Euclidean interior of one chart can be covered by
a working box avoiding the closed protected set. -/
theorem windowBox (fam : ChartFamily (windows A)) {Z : Set X} (hz : IsClosed Z)
    {x : X} (hx : x ∉ Z) {a : Patch X F} (ha : a ∈ A)
    (op : IsOpen a.dom) (xa : x ∈ a.dom)
    (int : a.coord '' a.dom ∈ 𝓝 (a.coord x)) :
    ∃ U, Box (windows A) Z U ∧ x ∈ interior U := by
  have aa : a ∈ windows A := ⟨op,a,ha,Subset.rfl,rfl⟩
  let V := interior (a.coord '' a.dom)
  let b : Patch X F := ⟨a.dom ∩ a.coord ⁻¹' V,a.coord⟩
  have ob : IsOpen b.dom := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (op.mem_nhds hy.1)
      ((coord_cont fam aa hy.1).preimage_mem_nhds (isOpen_interior.mem_nhds hy.2))
  have hb : b ∈ windows A := ⟨ob,a,ha,inter_subset_left,rfl⟩
  have xb : x ∈ b.dom := ⟨xa,mem_interior_iff_mem_nhds.mpr int⟩
  have im : b.coord '' b.dom = V := by
    ext z
    constructor
    · rintro ⟨y,h,rfl⟩
      exact h.2
    intro h
    obtain ⟨y,hy,rfl⟩ := interior_subset h
    exact ⟨y,⟨hy,h⟩,rfl⟩
  obtain ⟨H,ch,xh,sh⟩ := exists_compact_subset (ob.inter hz.isOpen_compl) ⟨xb,hx⟩
  let u : Patch X F := ⟨interior H,b.coord⟩
  have sub : closure u.dom ⊆ b.dom ∩ Zᶜ :=
    (closure_minimal interior_subset ch.isClosed).trans sh
  have ub : u.dom ⊆ b.dom := fun _ h => (sh (interior_subset h)).1
  have hu : u ∈ windows A := ⟨isOpen_interior,a,ha,ub.trans inter_subset_left,rfl⟩
  have emb : IsOpenEmbedding (b.dom.domRestrict b.coord) :=
    ⟨(fam.2.1 b hb).2, by rw [range_domRestrict,im]; exact isOpen_interior⟩
  have ou : IsOpen (u.coord '' u.dom) := by
    have o := emb.isOpenMap _ ((isOpen_interior (s := H)).preimage
      (continuous_subtype_val : Continuous (Subtype.val : ↥b.dom → X)))
    rw [image_domRestrict,inter_eq_self_of_subset_left ub] at o
    exact o
  let : Nonempty ↥u.dom := ⟨⟨x,xh⟩⟩
  let f := u.dom.domRestrict u.coord
  let i := Subtype.val ∘ Function.invFun f
  have ef := (fam.2.1 u hu).2
  have left : LeftInvOn i u.coord u.dom := by
    intro y hy
    exact congrArg Subtype.val (Function.leftInverse_invFun ef.injective ⟨y,hy⟩)
  have ci : ContinuousOn i (u.coord '' u.dom) := by
    rw [← range_domRestrict]
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_subtype_val.comp
    apply ef.continuous_iff.mpr
    convert (continuous_subtype_val : Continuous (Subtype.val : ↥(range f) → F)) using 1
    exact funext fun z => Function.invFun_eq z.property
  obtain ⟨R,cr,xr,rv⟩ := exists_compact_subset ou (mem_image_of_mem u.coord
    (show x ∈ u.dom from xh))
  obtain ⟨v,xq,qr⟩ := exists_mem_interior_convexHull_affineBasis
    (mem_interior_iff_mem_nhds.mp (show u.coord x ∈ interior (interior R) by simpa using xr))
  let Q := convexHull ℝ (range v)
  have pq : Refinement.Poly Q := by simpa [hull,Q] using poly_hull (finite_range v).toFinset
  have xi : x ∈ interior (i '' Q) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isOpen_interior.mem_nhds xh,
      (coord_cont fam hu xh).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp xq)]
      with y hy hq using ⟨_,hq,left hy⟩
  obtain ⟨U,cu,xu,su⟩ := exists_compact_subset isOpen_interior xi
  refine ⟨U,⟨u,hu,b,hb,rfl,sub.trans inter_subset_left,by rw [im]; exact isOpen_interior,
    disjoint_left.mpr (fun _ h k => (sub (subset_closure k)).2 h),
    _,i,ou,ci,fun _ h => mem_image_of_mem _ h,fun _ _ => (Function.invFun f _).property,
    ⟨left,?_⟩,Q,R,pq,cr,qr,rv,cu,su⟩,xu⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [left hy]

omit [CompactSpace X] [T2Space X] in
theorem orthantWindow {n : ℕ} {k : Fin (n+1)} {x : Orthant n k}
    (depth : modelDepth x = 0) : orthantSet n k ∈ 𝓝 x.val := by
  have pos (i : Fin n) (h : i.val < k.val) : 0 < x.val i := by
    refine lt_of_le_of_ne (x.property i h) fun e => ?_
    have m : i ∈ activeCoordinates x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,e.symm⟩
    exact (Finset.card_pos.mpr ⟨i,m⟩).ne' depth
  change ∀ᶠ y : Euclidean n in 𝓝 x.val, ∀ i : Fin n, i.val < k.val → 0 ≤ y i
  refine eventually_all.mpr fun i => ?_
  by_cases h : i.val < k.val
  · have co : Continuous (fun y : Euclidean n => y i) := by fun_prop
    filter_upwards [co.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (pos i h))] with y hy
    exact fun _ => le_of_lt hy
  exact Eventually.of_forall fun y hi => (h hi).elim

omit [CompactSpace X] [T2Space X] in
theorem interiorPatch {n : ℕ} (W : CornerManifold n X) {Y : Set X} (x : ↥Y)
    (inner : Y ∈ 𝓝 x.val)
    (depth : ∀ a ∈ W.atlas, x.val ∈ a.2.source → modelDepth (a.2 x.val) = 0) :
    ∃ a ∈ onSet (cornerAtlas W) Y, IsOpen a.dom ∧ x ∈ a.dom ∧
      a.coord '' a.dom ∈ 𝓝 (a.coord x) := by
  obtain ⟨a,ha,hx⟩ := W.maximal.1.1 x.val
  let b : Patch X (Euclidean n) := ⟨a.2.source,fun z => (a.2 z).val⟩
  refine ⟨pullPatch Subtype.val b,⟨b,⟨a,ha,rfl⟩,rfl⟩,
    a.2.open_source.preimage continuous_subtype_val,hx,?_⟩
  have im := a.2.symm.continuousAt (a.2.map_source hx)
  have ny : Y ∈ 𝓝 (a.2.symm (a.2 x.val)) := by rwa [a.2.left_inv hx]
  have h := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin
    (inter_mem (a.2.open_target.mem_nhds (a.2.map_source hx)) (im.preimage_mem_nhds ny))
  rw [Subtype.range_coe,nhdsWithin_eq_nhds.mpr (orthantWindow (depth a ha hx))] at h
  apply mem_of_superset h
  rintro _ ⟨y,⟨hy,hz⟩,rfl⟩
  exact ⟨⟨a.2.symm y,hz⟩,a.2.map_target hy,congrArg Subtype.val (a.2.right_inv hy)⟩

section Initial
variable {d k q m : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

/-- The short collars and the original exterior are compared in a single
coordinate system on a larger neighborhood. No data on its complement. -/
structure InitialPanels (W : CornerManifold (d+1) X) (T : Trace B S k q m) where
  R : Frame ↥T.region
  p : R.E → ↥T.region
  inv : ∀ x ∈ R.D, p (R.code x) = x
  K : Mesh R.E
  eq : space K = R.code '' R.D
  adm : Admissible (windows (onSet (cornerAtlas W) T.region)) K p
  panels : Set (Piece ↥T.region)
  fin : panels.Finite
  inc : ∀ P ∈ panels, R.Includes P.frame
  inner : ∀ P ∈ panels, range P.j ⊆ interior R.D
  ends : ∀ Y, Y = T.low ∨ Y = T.high →
    ∃ V : ProductRegion X, IsEnd B S Y T.region V ∧
      ∃ P ∈ panels, LocalProduct P.H (Subtype.val ∘ P.j) S V
  exterior : ∃ E : T.Enlargement, ∃ P ∈ panels,
    LocalProduct P.H (Subtype.val ∘ P.j) S (exteriorProduct E)

omit [T2Space X] [CompactSpace X] in
theorem panelRange {Y : Set X} {P : Piece ↥Y} {V : ProductRegion X}
    (h : LocalProduct P.H (Subtype.val ∘ P.j) S V) {x : ↥Y} (hx : x.val ∈ range V.map) :
    x ∈ range P.j := by
  obtain ⟨_,_,f,_,e,_⟩ := h
  obtain ⟨z,hz⟩ := hx
  exact ⟨f z,Subtype.ext ((congrFun e z).trans hz)⟩

omit [T2Space X] [CompactSpace X] in
theorem panelTransfer {Y : Set X} {P : Piece ↥Y} {V : ProductRegion X}
    {Q : Simplices ↥Y} (fit : Q.Fits P.H P.j)
    (h : LocalProduct P.H (Subtype.val ∘ P.j) S V) :
    LocalProduct Q Subtype.val S V := by
  obtain ⟨b,g,f,mark,e,u⟩ := h
  exact ⟨b,g,P.j ∘ f,mark,e,fits_comp fit u⟩

omit [CompactSpace X] in
theorem InitialPanels.boundary {W : CornerManifold (d+1) X} {T : Trace B S k q m}
    (I₀ : InitialPanels W T) (x : ↥T.region)
    (hx : x.val ∈ T.low ∨ x.val ∈ T.high ∨ x.val ∈ S) :
    x ∈ ⋃ P ∈ I₀.panels, range P.j := by
  have endMem (Y) (e : Y = T.low ∨ Y = T.high) (hy : x.val ∈ Y) :
      x ∈ ⋃ P ∈ I₀.panels, range P.j := by
    obtain ⟨V,ev,P,hp,h⟩ := I₀.ends Y e
    exact mem_iUnion₂.mpr ⟨P,hp,panelRange h ⟨(⟨_,ev.1.symm.subset hy⟩,0),V.zero _⟩⟩
  rcases hx with hl|hh|hs
  · exact endMem _ (Or.inl rfl) hl
  · exact endMem _ (Or.inr rfl) hh
  obtain ⟨E,P,hp,h⟩ := I₀.exterior
  obtain ⟨z,_,ez⟩ := (exterior_side_eq E).symm.subset ⟨hs,x.property⟩
  exact mem_iUnion₂.mpr ⟨P,hp,panelRange h ⟨z,ez⟩⟩

omit [CompactSpace X] in
theorem finishTrace (da : Describes (tests B) B) (D : Schedule B L U S c)
    (i : Fin (d+2)) (W : CornerManifold (d+1) X)
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x)
    (depth : ∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
      modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0))
    (compact : CompactSpace X) (H : InitialPanels W (D.trace i)) :
    ∃ P : Piece X, TraceMesh B S (D.trace i) P := by
  let T := D.trace i
  let : CompactSpace ↥T.region := isCompact_iff_compactSpace.mp (region_closed T).isCompact
  let C := ⋃ P ∈ H.panels, range P.j
  have cl : IsClosed C := H.fin.isClosed_biUnion fun P _ => P.closed_range
  have inn : C ⊆ interior H.R.D := iUnion₂_subset H.inner
  obtain ⟨V,ov,cv,sv⟩ := cl.isCompact.exists_isOpen_closure_subset
    (isOpen_interior.mem_nhdsSet.mpr inn)
  have fam := windowFamily (cornerFamily W) T.region
  have cover : ∀ x ∈ (interior (closure V))ᶜ, ∃ U,
      Box (windows (onSet (cornerAtlas W) T.region)) C U ∧ x ∈ interior U := by
    intro x hx
    have out : x ∉ C := fun h => hx (interior_maximal subset_closure ov (cv h))
    have away := mt (H.boundary x) out
    obtain ⟨inner,nu⟩ := traceInterior D i x.property
      (fun h => away (.inl h)) (fun h => away (.inr (.inl h)))
    obtain ⟨a,ha,o,m,int⟩ := interiorPatch W x inner (by
      intro a ha h
      rw [depth a ha _ h,ite_eq_right nu,ite_eq_right (show x.val ∉ S from fun h => away (.inr (.inr h)))])
    exact windowBox fam cl out ha o m int
  obtain ⟨Q,r,fit⟩ := fillPanels fam H.R H.p H.inv H.panels H.fin H.inc
    (inn.trans interior_subset) (fun P hp => subset_iUnion₂ (s := fun P _ => range P.j) P hp)
    isClosed_closure.isCompact sv cover H.K H.adm H.eq
  have reg : RegularFaces (onSet (cornerAtlas W) T.region) Q.K Q.h := by
    intro s hs a ha
    exact r s hs a ⟨((describes_set (describes_corner W) T.region).chart a ha).1,
      a,ha,Subset.rfl,rfl⟩
  refine ⟨⟨_,Q,Subtype.val,IsEmbedding.subtypeVal⟩,Subtype.range_coe,?_,?_,?_⟩
  · exact RegularFaces.map (describes_set (describes_corner W) T.region) da
      IsEmbedding.subtypeVal (fun _ n s f x _ => (plots n s _ x).symm)
      Q.finite Q.h.continuous reg
  · intro Y e
    obtain ⟨V,hv,P,hp,h⟩ := H.ends Y e
    exact ⟨V,hv,panelTransfer (fit _ hp) h⟩
  obtain ⟨E,P,hp,h⟩ := H.exterior
  exact ⟨E,panelTransfer (fit _ hp) h⟩
end Initial

section Parametrization

theorem directionLift {s : Finset E} (hs : s ∈ K.faces) {v : E}
    (hv : v ∈ directions (hull s)) :
    ∃ u : ↥s → ℝ, ∑ i, u i = 0 ∧ baryMap s u = v := by
  rw [directions,direction_affineSpan,vectorSpan_def] at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    obtain ⟨u,hu,rfl⟩ := (eval_hull hs).symm.subset hx
    obtain ⟨v,hv,rfl⟩ := (eval_hull hs).symm.subset hy
    exact ⟨coords s u - coords s v,by simp only [Pi.sub_apply,Finset.sum_sub_distrib,
      sum_coords hu,sum_coords hv,sub_self], by rw [map_sub,bary_face hs hu,bary_face hs hv]; rfl⟩
  | zero => exact ⟨0,by simp,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨u,h,rfl⟩ := a
    obtain ⟨v,k,rfl⟩ := b
    exact ⟨u+v,by simp only [Pi.add_apply,Finset.sum_add_distrib,h,k,add_zero],map_add _ _ _⟩
  | smul c x _ a =>
    obtain ⟨u,h,rfl⟩ := a
    exact ⟨c • u,by simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,h,mul_zero],map_smul _ _ _⟩

omit [CompactSpace X] [FiniteDimensional ℝ F] in
theorem panelRank {R : Frame X} {p : R.E → X} (inv : ∀ x ∈ R.D, p (R.code x) = x)
    {P : Piece X} (inc : R.Includes P.frame) (reg : RegularFaces A P.H.K (P.j ∘ P.H.h))
    {M : Mesh R.E} {s : Finset R.E} (hs : s ∈ M.faces)
    {t : Finset P.H.V} (ht : t ∈ P.H.K.faces) (sub : hull s ⊆ R.code '' P.face t)
    {a : Patch X F} (ha : a ∈ A) {x : R.E} (hx : x ∈ hull s) (ax : p x ∈ a.dom) :
    RegularAt (hull s) (a.coord ∘ p) x := by
  obtain ⟨l,hl⟩ := inc.2.2
  let b := ((gather t).comp (P.read.comp l)).toContinuousLinearMap
  have lift (z) (hz : z ∈ hull s) :
      ∃ y : ↥(realization P.H.K), y.val ∈ faceSet t ∧ b z = coords t y.val ∧
        p z = P.j (P.H.h y) ∧ z = R.code (P.j (P.H.h y)) := by
    obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := sub hz
    refine ⟨P.H.h.symm w,hw,?_,?_,?_⟩
    · have e := (congrArg P.read (hl (show P.j w ∈ P.frame.D from mem_range_self _))).trans
        (P.read_code w)
      exact congrArg (gather t) e
    · rw [P.H.h.apply_symm_apply,inv _ (inc.1 (mem_range_self _))]
    rw [P.H.h.apply_symm_apply]
  have ne : s.Nonempty := by
    by_contra! e
    simp [hull,e] at hx
  let d := b.comp (baryMap s)
  let j : (↥s → ℝ) →ᴬ[ℝ] (↥t → ℝ) := d.toContinuousAffineMap
  have mp : MapsTo j (coords s '' faceSet s) (coords t '' faceSet t) := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨y,hy,eq,-⟩ := lift _ ((eval_hull hs).subset ⟨_,hv,rfl⟩)
    refine ⟨_,hy,?_⟩
    change _ = b (baryMap s (coords s v))
    rw [bary_face hs hv,eq]
  have inj : InjOn j (coords s '' faceSet s) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
    change b (baryMap s (coords s u)) = b (baryMap s (coords s v)) at e
    obtain ⟨y,hy,ey,_,zy⟩ := lift _ ((eval_hull hs).subset ⟨_,hu,rfl⟩)
    obtain ⟨w,hw,ew,_,zw⟩ := lift _ ((eval_hull hs).subset ⟨_,hv,rfl⟩)
    rw [bary_face hs hu,bary_face hs hv,ey,ew] at e
    have yy : y = w := Subtype.ext (coords_inj hy hw e)
    rw [yy] at zy
    exact congrArg (coords s) (eval_inj_face hs hu hv (zy.trans zw.symm))
  obtain ⟨maps,one⟩ := affine_tangent j ne mp inj
  obtain ⟨y,hy,ey,py,_⟩ := lift x hx
  obtain ⟨U,o,m,g,dg,ig,ag⟩ := reg t ht a ha y hy (by rwa [Function.comp_apply,← py])
  have hU : b ⁻¹' U ∈ 𝓝 x := b.continuous.continuousAt.preimage_mem_nhds
    (o.mem_nhds (ey.symm ▸ m))
  refine ⟨g ∘ b,⟨?_,?_⟩,?_⟩
  · filter_upwards [hU] with z hz using
      (dg.contDiffAt (o.mem_nhds hz)).comp z b.contDiff.contDiffAt
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with z hz h
    obtain ⟨w,hw,ew,pw,_⟩ := lift z h
    change b z ∈ U at hz
    rw [ew] at hz
    simp only [Function.comp_apply,pw,ew]
    exact (ag w hw hz).2.symm
  have diff := (dg.contDiffAt (o.mem_nhds (show b x ∈ U from ey.symm ▸ m))).differentiableAt
    (by simp)
  rw [fderiv_comp _ diff b.differentiableAt,b.fderiv,ey]
  intro v hv w hw e
  obtain ⟨r,hr,rfl⟩ := directionLift hs hv
  obtain ⟨u,hu,rfl⟩ := directionLift hs hw
  exact congrArg (baryMap s) (one hr hu (ig (maps hr) (maps hu) e))

section

section Estimates
open Metric

omit [FiniteDimensional ℝ E] in
theorem pathsOfGerm {P Q : Set E} {x : E} (e : P =ᶠ[𝓝 x] Q)
    {C ρ : ℝ} (hc : 0 < C) (hρ : 0 < ρ) (short : ShortPaths Q C ρ) :
    PathsNear P x := by
  intro U hu
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hu e)
  have co : ContinuousAt (fun p : E × E => C * dist p.1 p.2 + dist p.1 x) (x,x) := by fun_prop
  have near : ∀ᶠ p : E × E in 𝓝 (x,x), dist p.1 p.2 < ρ ∧
      C * dist p.1 p.2 + dist p.1 x < r :=
    ((show ContinuousAt (fun p : E × E => dist p.1 p.2) (x,x) by fun_prop).eventually
      (gt_mem_nhds (by simpa using hρ))).and (co.eventually (gt_mem_nhds (by simpa using hr)))
  rw [nhds_prod_eq] at near
  obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp near
  refine ⟨A ∩ B ∩ ball x r,inter_mem (inter_mem hA hB) (ball_mem_nhds _ hr),
    C,hc,?_⟩
  rintro y ⟨hy,⟨ya,_⟩,yr⟩ z ⟨hz,⟨_,zb⟩,zr⟩
  obtain ⟨a,b⟩ := h (show (y,z) ∈ A ×ˢ B from ⟨ya,zb⟩)
  obtain ⟨w,u,v,d⟩ := short y ((sub yr).2.mp hy) z ((sub zr).2.mp hz) a
  have wr : w ∈ ball x r := by
    change C * dist y z + dist y x < r at b
    rw [mem_ball]
    linarith [dist_triangle w y x,dist_comm w y,dist_nonneg (x := z) (y := w)]
  have inc : Q ∩ ball x r ⊆ P ∩ U :=
    fun _ h => ⟨(sub h.2).2.mpr h.1,(sub h.2).1⟩
  exact ⟨w,(subset_inter u ((convex_ball x r).segment_subset yr wr)).trans inc,
    (subset_inter v ((convex_ball x r).segment_subset zr wr)).trans inc,d⟩

theorem polyPaths {P : Set E} (poly : Refinement.Poly P) (x : E) : PathsNear P x := by
  obtain ⟨C,ρ,hc,hρ,short⟩ := short_paths poly
  exact pathsOfGerm EventuallyEq.rfl hc hρ short

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem finitePathBound {ι : Type} {D : Set ι} (fin : D.Finite)
    {P : Set E} {f : E → F} {x : E} (paths : PathsNear P x)
    {U : Set E} (hu : U ∈ 𝓝 x) (T : ι → Set E)
    (cl : ∀ i ∈ D, IsClosed (T i))
    (cov : ∀ y ∈ P ∩ U, ∃ i ∈ D, y ∈ T i)
    {C : ℝ} (hc : 0 < C)
    (bound : ∀ i ∈ D, ∀ y ∈ T i, ∀ z ∈ T i, dist (f y) (f z) ≤ C * dist y z) :
    ∃ V ∈ 𝓝 x, ∃ B : ℝ, 0 < B ∧
      ∀ y ∈ P ∩ V, ∀ z ∈ P ∩ V, dist (f y) (f z) ≤ B * dist y z := by
  have localEst (y) (hy : y ∈ P ∩ U) :
      ∀ᶠ z in 𝓝[P ∩ U] y, dist (f y) (f z) ≤ C * dist y z := by
    have near : ∀ᶠ z in 𝓝 y, ∀ i ∈ D, z ∈ T i → y ∈ T i := by
      rw [fin.eventually_all]
      intro i hi
      by_cases h : y ∈ T i
      · exact Eventually.of_forall fun _ _ => h
      filter_upwards [(cl i hi).isOpen_compl.mem_nhds h] with z hz using fun h => (hz h).elim
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz h
    obtain ⟨i,hi,zi⟩ := cov z h
    exact bound i hi y (hz i hi zi) z zi
  have cf : ContinuousOn f (P ∩ U) := by
    intro y hy
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp (localEst y hy)
    refine ⟨min r (ε / C),lt_min hr (div_pos he hc),?_⟩
    intro z hz hd
    rw [dist_comm]
    exact (h ⟨mem_ball.mpr (lt_min_iff.mp hd).1,hz⟩).trans_lt
      (by rw [dist_comm,mul_comm]; exact (lt_div_iff₀ hc).mp (lt_min_iff.mp hd).2)
  have line (y z : E) (seg : segment ℝ y z ⊆ P ∩ U) :
      dist (f y) (f z) ≤ C * dist y z := by
    let g := (AffineMap.lineMap y z : ℝ → E)
    have cg : Continuous g := (AffineMap.lineMap y z : ℝ →ᵃ[ℝ] E).continuous_of_finiteDimensional
    have mg : MapsTo g (Icc 0 1) (P ∩ U) := fun _ h => seg (lineMap_mem_segment ℝ y z h)
    have est (a : ℝ) (ha : a ∈ Ico (0:ℝ) 1) :
        ∀ᶠ b in 𝓝[>] a, dist ((f ∘ g) a) ((f ∘ g) b) ≤ C * dist (g a) (g b) := by
      have t : Tendsto g (𝓝[>] a) (𝓝[P ∩ U] (g a)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨cg.continuousAt.continuousWithinAt,?_⟩
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha.2)]
          with b l u using mg ⟨ha.1.trans (le_of_lt l),le_of_lt u⟩
      exact t.eventually (localEst _ (mg ⟨ha.1,ha.2.le⟩))
    simpa [g] using line_bound (x := y) (y := z) (f ∘ g) (cf.comp cg.continuousOn mg) C est
  obtain ⟨V,hv,B,hb,short⟩ := paths U hu
  refine ⟨V,hv,C*B,mul_pos hc hb,fun y hy z hz => ?_⟩
  obtain ⟨w,a,b,h⟩ := short y hy z hz
  rw [mul_assoc]
  apply (dist_triangle_right _ _ (f w)).trans
  exact (add_le_add (line _ _ a) (line _ _ b)).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hc.le)

theorem faceEstimates {f : E → F} {x : E}
    (reg : ∀ s ∈ K.faces, x ∈ hull s → RegularAt (hull s) f x) :
    ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 x, ∀ s ∈ K.faces,
      ∀ y ∈ hull s ∩ U, ∀ z ∈ hull s ∩ U,
        dist (f y) (f z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f y) (f z) := by
  have near : ∀ᶠ C : ℝ in atTop, ∀ᶠ p : E × E in 𝓝 (x,x),
      ∀ s ∈ K.faces, p.1 ∈ hull s → p.2 ∈ hull s →
        dist (f p.1) (f p.2) ≤ C * dist p.1 p.2 ∧ dist p.1 p.2 ≤ C * dist (f p.1) (f p.2) := by
    simp_rw [K.fin.eventually_all]
    intro s hs
    by_cases h : x ∈ hull s
    · obtain ⟨g,⟨dg,ag⟩,ig⟩ := reg _ hs h
      let d := fderiv ℝ g x
      obtain ⟨c,hc,low⟩ := lower_linear _ d ig
      obtain ⟨T,ht,ap⟩ := (dg.self_of_nhds.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
        (c := ⟨c/2,(half_pos hc).le⟩) (Or.inr (half_pos hc))
      have ev := eventually_nhdsWithin_iff.mp ag
      filter_upwards [eventually_ge_atTop (‖d‖ + c/2),eventually_ge_atTop ((c/2)⁻¹)] with C a b
      filter_upwards [continuousAt_fst.eventually ev,continuousAt_snd.eventually ev,
        continuousAt_fst.preimage_mem_nhds ht,continuousAt_snd.preimage_mem_nhds ht]
        with p e₁ e₂ t₁ t₂
      intro h₁ h₂
      have r := ap _ t₁ _ t₂
      change ‖g p.1 - g p.2 - d (p.1 - p.2)‖ ≤ c/2 * ‖p.1 - p.2‖ at r
      have l := low (p.1 - p.2) (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ h₁) (subset_affineSpan ℝ _ h₂))
      rw [e₁ h₁,e₂ h₂,dist_eq_norm,dist_eq_norm]
      constructor
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right a (norm_nonneg _))
        rw [add_mul]
        linarith [d.le_opNorm (p.1-p.2),(norm_sub_norm_le _ _).trans r]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right b (norm_nonneg _))
      rw [← div_eq_inv_mul,le_div_iff₀ (half_pos hc)]
      linarith [abs_le.mp ((abs_norm_sub_norm_le _ _).trans r)]
    exact Eventually.of_forall fun _ => by
      filter_upwards [continuousAt_fst.preimage_mem_nhds
        ((compact_hull _).isClosed.isOpen_compl.mem_nhds h)] with p hp using fun a => (hp a).elim
  obtain ⟨C,hc,h⟩ := ((eventually_gt_atTop 0).and near).exists
  rw [nhds_prod_eq] at h
  obtain ⟨U,u,V,v,h⟩ := mem_prod_iff.mp h
  exact ⟨C,hc,U ∩ V,inter_mem u v,fun s hs y hy z hz =>
    h (show (y,z) ∈ U ×ˢ V from ⟨hy.2.1,hz.2.2⟩) s hs hy.1 hz.1⟩

theorem pathsBi {f : E → F} {x : E} {D : Set E} (hx : x ∈ space K)
    (sub : D ⊆ space K) (hd : D ∈ 𝓝[space K] x)
    (emb : IsEmbedding (D.domRestrict f))
    (paths : PathsNear (f '' D) (f x))
    (reg : ∀ s ∈ K.faces, x ∈ hull s → RegularAt (hull s) f x) :
    BiAt (space K) f x := by
  obtain ⟨C,hc,U,hu,est⟩ := faceEstimates reg
  obtain ⟨V,hv,mv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hd
  obtain ⟨r,hr,sr⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hv)
  let T := fun s : Finset E => hull s ∩ closedBall x (r/2)
  have tu (s) : T s ⊆ hull s ∩ U := fun _ h =>
    ⟨h.1,(sr (closedBall_subset_ball (half_lt_self hr) h.2)).1⟩
  have td (s) (hs : s ∈ K.faces) : T s ⊆ D := fun _ h =>
    mv ⟨(sr (closedBall_subset_ball (half_lt_self hr) h.2)).2,in_space hs h.1⟩
  have cp (s) : IsCompact (T s) := (compact_hull s).inter_right isClosed_closedBall
  have cov (y) (hy : y ∈ space K ∩ closedBall x (r/2)) : ∃ s ∈ K.faces, y ∈ T s := by
    obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp hy.1
    exact ⟨s,hs,h,hy.2⟩
  have nb := closedBall_mem_nhds x (half_pos hr)
  obtain ⟨W,hw,B,hb,up⟩ := finitePathBound K.fin (polyPaths (poly_space K) x)
    nb T (fun i _ => (cp i).isClosed) cov hc
    (fun i hi _ hy _ hz => (est i hi _ (tu i hy) _ (tu i hz)).1)
  have cf := continuousOn_iff_continuous_domRestrict.mpr emb.continuous
  have inj := injOn_iff_injective.mpr emb.injective
  have xd := mem_of_mem_nhdsWithin hx hd
  have im := emb.isInducing.image_mem_nhdsWithin
    (continuous_subtype_val.continuousAt.preimage_mem_nhds nb :
      Subtype.val ⁻¹' closedBall x (r/2) ∈ 𝓝 (⟨x,xd⟩ : ↥D))
  rw [image_domRestrict,range_domRestrict] at im
  obtain ⟨O,ho,mo⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp im
  let g := Function.invFunOn f D
  obtain ⟨Z,hz,L,hl,low⟩ := finitePathBound (f := g) K.fin paths ho (fun i => f '' T i)
    (fun i hi => ((cp i).image_of_continuousOn (cf.mono (td i hi))).isClosed)
    (fun y hy => by
      obtain ⟨z,h,rfl⟩ := mo ⟨hy.2,hy.1⟩
      obtain ⟨s,hs,t⟩ := cov z ⟨sub h.2,h.1⟩
      exact ⟨s,hs,z,t,rfl⟩) hc (by
        rintro s hs _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
        rw [show g (f y) = y from inj.leftInvOn_invFunOn (td s hs hy),
          show g (f z) = z from inj.leftInvOn_invFunOn (td s hs hz)]
        exact (est s hs _ (tu s hy) _ (tu s hz)).2)
  have loc := (cf x xd).preimage_mem_nhdsWithin hz
  obtain ⟨J,hj,mj⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp loc
  refine ⟨W ∩ V ∩ J,inter_mem (inter_mem hw hv) hj,L⁻¹,B,inv_pos.mpr hl,hb,?_⟩
  rintro y ⟨hy,⟨yw,yv⟩,yj⟩ z ⟨hz,⟨zw,zv⟩,zj⟩
  have yd := mv ⟨yv,hy⟩
  have zd := mv ⟨zv,hz⟩
  refine ⟨?_,up _ ⟨hy,yw⟩ _ ⟨hz,zw⟩⟩
  rw [inv_mul_le_iff₀ hl]
  have l := low _ ⟨mem_image_of_mem f yd,mj ⟨yj,yd⟩⟩ _ ⟨mem_image_of_mem f zd,mj ⟨zj,zd⟩⟩
  rwa [show g (f y) = y from inj.leftInvOn_invFunOn yd,
    show g (f z) = z from inj.leftInvOn_invFunOn zd] at l

end Estimates

omit [CompactSpace X] in
theorem admissibleOfPaths {p : E → X} (fam : ChartFamily A)
    (emb : IsEmbedding ((space K).domRestrict p)) (paths : LocalPaths A (p '' space K))
    (reg : ∀ a ∈ A, ∀ s ∈ K.faces, ∀ x ∈ hull s, p x ∈ a.dom →
      RegularAt (hull s) (a.coord ∘ p) x) :
    Admissible A K p := by
  refine ⟨emb,fun b hb => ⟨?_,reg b hb⟩⟩
  intro x hx xb
  obtain ⟨a,ha,xa,h⟩ := paths _ (mem_image_of_mem _ hx)
  have cp := continuousOn_iff_continuous_domRestrict.mpr emb.continuous
  apply transfer_bi fam ha hb hx cp ⟨xa,xb⟩
  let D := space K ∩ p ⁻¹' a.dom
  have hd : D ∈ 𝓝[space K] x :=
    inter_mem self_mem_nhdsWithin ((cp _ hx).preimage_mem_nhdsWithin
      ((fam.2.1 a ha).1.mem_nhds xa))
  have ad : p '' D = (p '' space K) ∩ a.dom := image_inter_preimage _ _ _
  rw [← ad,← image_comp] at h
  let i : ↥D → ↥a.dom := fun y => ⟨p y.val,y.property.2⟩
  have ei : IsEmbedding i := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact emb.comp (IsEmbedding.inclusion inter_subset_left)
  exact pathsBi hx inter_subset_left hd ((fam.2.1 a ha).2.comp ei) h
    (fun s hs u => reg a ha s hs x u xa)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem boxPaths {U V : Set E} {S T : Set F} (u : Convex ℝ U) (v : Convex ℝ V)
    (s : Convex ℝ S) (t : Convex ℝ T) (uv : U ⊆ V) (ts : T ⊆ S)
    {P : Set (E × F)} {x : E × F} (eq : P =ᶠ[𝓝 x] (U ×ˢ S ∪ V ×ˢ T)) :
    PathsNear P x := by
  apply pathsOfGerm eq (C := 2) (ρ := 1) (by norm_num) (by norm_num)
  have cross (a : E × F) (ha : a ∈ U ×ˢ S) (b : E × F) (hb : b ∈ V ×ˢ T) :
      segment ℝ a (a.1,b.2) ⊆ U ×ˢ S ∪ V ×ˢ T ∧
      segment ℝ b (a.1,b.2) ⊆ U ×ˢ S ∪ V ×ˢ T ∧
      dist a (a.1,b.2) + dist b (a.1,b.2) ≤ 2 * dist a b := by
    refine ⟨((u.prod s).segment_subset ha (show (a.1,b.2) ∈ U ×ˢ S from ⟨ha.1,ts hb.2⟩)).trans subset_union_left,
      ((v.prod t).segment_subset hb (show (a.1,b.2) ∈ V ×ˢ T from ⟨uv ha.1,hb.2⟩)).trans subset_union_right,?_⟩
    simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,max_eq_left dist_nonneg]
    rw [dist_comm b.1 a.1,two_mul]
    exact add_le_add (le_max_right ..) (le_max_left ..)
  rintro a (ha|ha) b (hb|hb) _
  · exact ⟨a,by simpa using Or.inl ha,((u.prod s).segment_subset hb ha).trans subset_union_left,
      by rw [dist_self,zero_add,dist_comm b a]; linarith [dist_nonneg (x:=a) (y:=b)]⟩
  · exact ⟨_,cross _ ha _ hb⟩
  · obtain ⟨l,r,d⟩ := cross _ hb _ ha
    exact ⟨_,r,l,by rw [add_comm,dist_comm a b]; exact d⟩
  exact ⟨a,by simpa using Or.inr ha,((v.prod t).segment_subset hb ha).trans subset_union_right,
    by rw [dist_self,zero_add,dist_comm b a]; linarith [dist_nonneg (x:=a) (y:=b)]⟩

end

theorem panelAdmissible (R : Frame X) (p : R.E → X)
    (inv : ∀ x ∈ R.D, p (R.code x) = x)
    (D : Set (Piece X)) (fin : D.Finite)
    (cover : ∀ x ∈ R.D, ∃ P ∈ D, x ∈ range P.j)
    (inc : ∀ P ∈ D, R.Includes P.frame)
    (reg : ∀ P ∈ D, RegularFaces A P.H.K (P.j ∘ P.H.h))
    (family : ChartFamily A) (paths : LocalPaths A R.D) :
    ∃ K : Mesh R.E, space K = R.code '' R.D ∧ Admissible A K p := by
  let N := (fun W => R.code '' W) '' (⋃ P ∈ D, P.face '' P.H.K.faces)
  have fam : Family (R.code '' R.D) N := by
    refine ⟨R.poly,(fin.biUnion fun P _ => P.H.finite.image P.face).image _,?_⟩
    rintro _ ⟨W,hw,rfl⟩
    obtain ⟨P,hp,t,ht,rfl⟩ := mem_iUnion₂.mp hw
    exact ⟨P.marks_image (Or.inr ⟨t,ht,rfl⟩) (inc P hp),
      image_mono ((image_subset_range _ _).trans (inc P hp).1)⟩
  obtain ⟨M,eq,res⟩ := common _ _ _ fam
  have im : p '' space M = R.D := by
    rw [eq,image_image]
    exact (show EqOn (p ∘ R.code) id R.D from inv).image_eq.trans (image_id _)
  refine ⟨M,eq,admissibleOfPaths family ?_ (by rwa [im]) ?_⟩
  · rw [eq,← range_domRestrict]
    let : CompactSpace ↥R.D := isCompact_iff_compactSpace.mp R.cl.isCompact
    have e := ((continuousOn_iff_continuous_domRestrict.mp R.cont).isClosedEmbedding
      (injOn_iff_injective.mp R.inj)).isEmbedding
    have iden : (range (R.D.domRestrict R.code)).domRestrict p =
        Subtype.val ∘ e.toHomeomorph.symm := by
      apply e.toHomeomorph.surjective.injective_comp_right
      funext x
      simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
      exact inv x.val x.property
    rw [iden]
    exact IsEmbedding.subtypeVal.comp e.toHomeomorph.symm.isEmbedding
  intro a ha s hs x hx ax
  have ne : s.Nonempty := by
    by_contra! h
    simp [hull,h] at hx
  obtain ⟨y,hy,ey⟩ := eq.subset (in_space hs (s.centroid_mem_convexHull ne))
  obtain ⟨P,hp,z,rfl⟩ := cover y hy
  obtain ⟨t,ht,hz⟩ := mem_iUnion₂.mp (P.H.h.symm z).property
  have h : R.code '' P.face t ∈ N := ⟨_,mem_iUnion₂.mpr ⟨P,hp,t,ht,rfl⟩,rfl⟩
  exact panelRank inv (inc P hp) (reg P hp) hs ht
    (hull_of_centroid_mem (res _ h).1 hs ne ⟨_,⟨z,hz,rfl⟩,ey⟩) ha hx ax

end Parametrization

section Reduction
variable {d k q m : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

def panelUnion {Y : Type} [TopologicalSpace Y] (D : Set (Piece Y)) :=
  ⋃ P ∈ D, range P.j


omit [T2Space X] [CompactSpace X] in
/-- Relative PL coordinates in a common ambient frame give pairwise
matching on the exact overlaps, including partial overlaps. -/
theorem matchInFrame {P Q R : Frame X} (pr : P.D ⊆ R.D) (qr : Q.D ⊆ R.D)
    (a : P.MatchOn R P.D) (b : Q.MatchOn R Q.D) : P.Matches Q := by
  obtain ⟨g,hg,eg⟩ := a
  have h : Refinement.Poly (R.code '' Q.D) := by
    obtain ⟨j,hj,-⟩ := b.symm Subset.rfl qr
    exact Comparison.domain_poly hj
  have e : P.code '' (P.D ∩ Q.D) = (P.code '' P.D) ∩ g ⁻¹' (R.code '' Q.D) := by
    ext z
    constructor
    · rintro ⟨y,⟨hy,hq⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hy,y,hq,(eg hy).symm⟩
    rintro ⟨⟨y,hy,rfl⟩,w,hw,ew⟩
    have eq := R.inj (qr hw) (pr hy) (ew.trans (eg hy))
    exact ⟨y,⟨hy,eq ▸ hw⟩,rfl⟩
  have sub : P.MatchOn R (P.D ∩ Q.D) := by
    refine ⟨g,?_,eg.mono inter_subset_left⟩
    exact Comparison.restrict_pl hg (by rw [e]; exact inverseImage _ _ _ _ _ hg h)
      (image_mono inter_subset_left)
  exact sub.trans (b.symm Subset.rfl qr) inter_subset_right

omit [CompactSpace X] in
theorem joinSubpanels (D G : Set (Piece X)) (fd : D.Finite) (fg : G.Finite)
    (matchD : ∀ P ∈ D, ∀ Q ∈ D, P.frame.Matches Q.frame)
    (inD : ∀ P ∈ G, ∃ Q ∈ D, range P.j ⊆ range Q.j ∧ P.frame.MatchOn Q.frame (range P.j)) :
    ∃ R : Frame X, R.D = panelUnion D ∧ (∀ P ∈ D, R.Includes P.frame) ∧
      ∀ P ∈ G, R.Includes P.frame := by
  let f := fun P : Piece X => P.frame
  obtain ⟨R,e,inc⟩ := Frame.join_finite (fd.image f) (by
    rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hq,rfl⟩
    exact matchD _ hp _ hq)
  have h (P) (hp : P ∈ D ∪ G) : P.frame.D ⊆ R.D ∧ P.frame.MatchOn R P.frame.D := by
    rcases hp with h|h
    · have i := inc _ (mem_image_of_mem f h)
      exact ⟨i.1,i.2.1⟩
    obtain ⟨Q,hq,sub,m⟩ := inD P h
    have i := inc _ (mem_image_of_mem f hq)
    exact ⟨sub.trans i.1,m.trans i.2.1 sub⟩
  obtain ⟨S,d,b⟩ := Frame.join_finite ((fd.union fg).image f) (by
    rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hq,rfl⟩
    exact matchInFrame (h P hp).1 (h Q hq).1 (h P hp).2 (h Q hq).2)
  refine ⟨S,?_,fun P hp => b _ ⟨P,.inl hp,rfl⟩,fun P hp => b _ ⟨P,.inr hp,rfl⟩⟩
  rw [d,biUnion_image]
  apply Subset.antisymm
  · have er : R.D = panelUnion D := by rw [e,biUnion_image]; rfl
    exact (iUnion₂_subset fun P hp => (h P hp).1).trans er.subset
  exact iUnion₂_mono' fun P hp => ⟨P,Or.inl hp,Subset.rfl⟩

/-- The geometric data still needed before any chart assembly. Large panels
cover a neighborhood of the small ones. Only the small ones are fixed. -/
structure CompatiblePanels (W : CornerManifold (d+1) X) (T : Trace B S k q m) where
  large : Set (Piece ↥T.region)
  fin : large.Finite
  joint : ∀ P ∈ large, ∀ Q ∈ large, P.frame.Matches Q.frame
  smooth : ∀ P ∈ large, RegularFaces B P.H.K ((Subtype.val ∘ P.j) ∘ P.H.h)
  paths : LocalPaths (windows (onSet (cornerAtlas W) T.region)) (panelUnion large)
  small : Set (Piece ↥T.region)
  finiteSmall : small.Finite
  inside : ∀ P ∈ small, ∃ Q ∈ large, range P.j ⊆ range Q.j ∧ P.frame.MatchOn Q.frame (range P.j)
  inner : ∀ P ∈ small, range P.j ⊆ interior (panelUnion large)
  ends : ∀ Y, Y = T.low ∨ Y = T.high →
    ∃ V : ProductRegion X, IsEnd B S Y T.region V ∧
      ∃ P ∈ small, LocalProduct P.H (Subtype.val ∘ P.j) S V
  exterior : ∃ E : T.Enlargement, ∃ P ∈ small,
    LocalProduct P.H (Subtype.val ∘ P.j) S (exteriorProduct E)

omit [CompactSpace X] in
theorem initializePanels (da : Describes (tests B) B) {W : CornerManifold (d+1) X}
    (plots : ∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x)
    {T : Trace B S k q m} (cpt : CompactSpace X) (pos : m ≠ 0) (J : CompatiblePanels W T) :
    Nonempty (InitialPanels W T) := by
  let : CompactSpace ↥T.region := isCompact_iff_compactSpace.mp (region_closed T).isCompact
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero pos⟩
  let z : JointTopology.HandleData.Handle k q := (⟨0,by simp⟩,⟨0,by simp⟩)
  let : Nonempty ↥T.region := ⟨⟨T.disk i z,Or.inr (mem_iUnion.mpr ⟨i,mem_range_self _⟩)⟩⟩
  obtain ⟨R,ed,included,smaller⟩ :=
    joinSubpanels J.large J.small J.fin J.finiteSmall J.joint J.inside
  let p := Function.invFunOn R.code R.D
  have inv : ∀ x ∈ R.D, p (R.code x) = x := fun _ h => R.inj.leftInvOn_invFunOn h
  have fam := windowFamily (cornerFamily W) T.region
  have reg (P) (hp : P ∈ J.large) :
      RegularFaces (windows (onSet (cornerAtlas W) T.region)) P.H.K (P.j ∘ P.H.h) := by
    have core : RegularFaces (cornerAtlas W) P.H.K ((Subtype.val ∘ P.j) ∘ P.H.h) :=
      RegularFaces.map da (describes_corner W) IsEmbedding.id (fun _ n s f x _ => plots n s f x)
        P.H.finite ((continuous_subtype_val.comp P.emb.continuous).comp P.H.h.continuous)
        (J.smooth P hp)
    rintro s hs a ⟨o,_,⟨b,hb,rfl⟩,sub,eq⟩ x hx ax
    obtain ⟨V,ov,mv,g,dg,ig,ag⟩ := core s hs b hb x hx (sub ax)
    have cn := (P.emb.continuous.comp P.H.h.continuous).continuousAt.preimage_mem_nhds
      (o.mem_nhds ax)
    obtain ⟨U,ou,mu,u⟩ := face_near P.H.finite hx cn
    refine ⟨V ∩ U,ov.inter ou,⟨mv,mu⟩,g,dg.mono inter_subset_left,ig,?_⟩
    intro y hy h
    rw [eq]
    exact ⟨u y hy h.2,(ag y hy h.1).2⟩
  obtain ⟨K,eq,adm⟩ := panelAdmissible R p inv J.large J.fin
    (by rw [ed]; intro x h; obtain ⟨P,hp,hx⟩ := mem_iUnion₂.mp h; exact ⟨P,hp,hx⟩) included reg fam (by rw [ed]; exact J.paths)
  exact ⟨⟨R,p,inv,K,eq,adm,J.small,J.finiteSmall,smaller,by rw [ed]; exact J.inner,J.ends,J.exterior⟩⟩

omit [T2Space X] [CompactSpace X] in
theorem zeroMultiplicity (da : Describes (tests B) B) {T : Trace B S k q m}
    (h : Rounded T) (e : m = 0) : ∃ P : Piece X, TraceMesh B S T P := by
  subst m
  exact vacant_trace da h.some

omit [CompactSpace X] in
/-- Reduction for the whole schedule. Only the positive multiplicities
need local geometric work. There is no compatibility requirement between
different traces here. -/
theorem traceMeshesOfPanels (da : Describes (tests B) B) (D : Schedule B L U S c)
    (smooth : SmoothSchedule D)
    (build : ∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → AttachmentCharts (D.trace i) →
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        Nonempty (CompatiblePanels W (D.trace i))) :
    ∀ i : Fin (d+2), ∃ P : Piece X, TraceMesh B S (D.trace i) P := by
  intro i
  by_cases e : c i.val = 0
  · exact zeroMultiplicity da (smooth.2.1 i) e
  obtain ⟨W,plots,depth⟩ := smooth.1.2.2.1
  obtain ⟨low,high⟩ := smooth.2.2.2 i
  obtain ⟨J⟩ := build W plots depth i e (smooth.2.1 i).some low high
  obtain ⟨H⟩ := initializePanels da plots smooth.1.1 e J
  exact finishTrace da D i W plots depth smooth.1.1 H

end Reduction

section ProductComparisons
open Panels Comparison
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

omit [CompactSpace X] in
theorem Piece.matchCoordinates (P : Piece X) (Q : Frame X)
    (aff : ∀ s ∈ P.H.K.faces, ∃ a : (P.H.V → ℝ) →ᵃ[ℝ] Q.E,
      ∀ y, (P.H.h.symm y).val ∈ faceSet s → a (P.H.h.symm y).val = Q.code (P.j y)) :
    P.frame.MatchOn Q (range P.j) := by
  have aux (L : Set (Finset P.H.V)) (sub : L ⊆ P.H.K.faces) :
      P.frame.MatchOn Q (⋃ s ∈ L, P.face s) := by
    induction L,P.H.finite.subset sub using Set.Finite.induction_on with
    | empty => simpa using Frame.MatchOn.empty P.frame Q
    | @insert s L _ _ ih =>
      rw [biUnion_insert]
      apply Frame.MatchOn.union
      · obtain ⟨a,ha⟩ := aff s (sub (.inl rfl))
        let v := a.comp P.read.toAffineMap
        obtain ⟨M,hM,eM⟩ := P.face_poly (sub (.inl rfl))
        refine ⟨v,⟨M,hM,eM,fun _ _ => ⟨v,fun _ _ => rfl⟩⟩,?_⟩
        rintro _ ⟨y,hy,rfl⟩
        change a (P.read (P.code (P.j y))) = _
        rw [P.read_code,ha _ hy]
      · exact ih (fun _ h => sub (.inr h))
      exact union_subset (image_subset_range ..) (iUnion₂_subset fun _ _ => image_subset_range ..)
  have e : range P.j = ⋃ s ∈ P.H.K.faces, P.face s := by
    apply Subset.antisymm _ (iUnion₂_subset fun _ _ => image_subset_range ..)
    rintro _ ⟨y,rfl⟩
    obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp (P.H.h.symm y).property
    exact mem_iUnion₂.mpr ⟨s,hs,y,h,rfl⟩
  rw [e]
  exact aux _ Subset.rfl

def cylinderPiece {B : Simplices Y} (H : CylinderMesh B)
    {j : Y × I → X} (ej : IsEmbedding j) : Piece X :=
  ⟨_,H.toSimplices,j,ej⟩

omit [CompactSpace X] in
theorem straightFrame {B : Simplices Y} (H : CylinderMesh B)
    {j : Y × I → X} (ej : IsEmbedding j) :
    ∃ Q : Frame X, Q.D = range j ∧
      ∀ {Z : Type} [TopologicalSpace Z] {C : Simplices Z}
        (G : CylinderMesh C) {k : Z × I → X} (ek : IsEmbedding k)
        (u : Z → Y) (t : I → I) (l : ℝ →ᵃ[ℝ] ℝ),
        (∀ r : I, height (t r) = l r.val) →
        (∀ z, j (u z.1,t z.2) = k z) →
        (∀ s ∈ C.K.faces, ∃ a : (C.V → ℝ) →ᵃ[ℝ] (B.V → ℝ),
          ∀ z, (C.h.symm z).val ∈ faceSet s →
            a (C.h.symm z).val = (B.h.symm (u z)).val) →
        (cylinderPiece G ek).frame.MatchOn Q (range k) := by
  let : CompactSpace ↥(realization B.K) := isCompact_iff_compactSpace.mp (compact_real B.finite)
  obtain ⟨S,sub,emb⟩ := finite_coordinates B.finite
  let f := Function.extend j (pack B.h S) (fun _ => 0)
  have atj : ∀ z, f (j z) = pack B.h S z := fun _ => ej.injective.extend_apply _ _ _
  have cont : ContinuousOn f (range j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply ej.toHomeomorph.isQuotientMap.continuous_iff.mpr
    rw [show (range j).domRestrict f ∘ ej.toHomeomorph = pack B.h S from funext atj]
    exact (pack_emb B.h emb).continuous
  have inj : InjOn f (range j) := by
    rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ h
    rw [atj,atj] at h
    exact congrArg j ((pack_emb B.h emb).injective h)
  have pol : Refinement.Poly (f '' range j) := by
    rw [← range_comp,show f ∘ j = pack B.h S from funext atj,pack_range]
    exact tube_poly B.finite _ zero_le_one
  let Q : Frame X := ⟨Plane S,range j,(cylinderPiece H ej).closed_range,f,cont,inj,pol⟩
  refine ⟨Q,rfl,?_⟩
  intro Z _ C G k ek u t l ht e af
  apply Piece.matchCoordinates
  intro s hs
  obtain ⟨r,hr,b,hb⟩ := G.affine s hs
  obtain ⟨a,ha⟩ := af r hr
  let v := (LinearMap.fst ℝ (C.V → ℝ) ℝ).toAffineMap
  let d := (LinearMap.snd ℝ (C.V → ℝ) ℝ).toAffineMap
  refine ⟨((((gather S).toAffineMap.comp a).comp v).prod (l.comp d)).comp b,?_⟩
  intro z hz
  have h := hb (G.h.symm z) hz
  erw [G.h.apply_symm_apply] at h
  change (gather S (a (b (G.h.symm z).val).1),l (b (G.h.symm z).val).2) = f (k z)
  rw [h.2,← e z,atj]
  exact Prod.ext (congrArg (gather S) (ha z.1 h.1)) (ht z.2).symm

omit [CompactSpace X] in
/-- A base parametrization affine on each simplex and an affine change of
time suffice even for independently chosen staircase triangulations. -/
theorem cylinderMatch {B : Simplices Y} (H : CylinderMesh B)
    {j : Y × I → X} (ej : IsEmbedding j)
    {C : Simplices Z} (G : CylinderMesh C) {k : Z × I → X} (ek : IsEmbedding k)
    (u : Z → Y) (t : I → I) (l : ℝ →ᵃ[ℝ] ℝ)
    (ht : ∀ r : I, height (t r) = l r.val)
    (e : ∀ z, j (u z.1,t z.2) = k z)
    (af : ∀ s ∈ C.K.faces, ∃ a : (C.V → ℝ) →ᵃ[ℝ] (B.V → ℝ),
      ∀ z, (C.h.symm z).val ∈ faceSet s →
        a (C.h.symm z).val = (B.h.symm (u z)).val) :
    (cylinderPiece G ek).frame.MatchOn (cylinderPiece H ej).frame (range k) := by
  obtain ⟨Q,eq,h⟩ := straightFrame H ej
  have a := h G ek u t l ht e af
  let v : ℝ →ᵃ[ℝ] ℝ := (2:ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1
  have b := h H ej id id v (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => ⟨AffineMap.id ℝ _,fun _ _ => rfl⟩)
  apply a.trans (b.symm Subset.rfl eq.symm.subset)
  rintro _ ⟨z,rfl⟩
  exact ⟨_,e z⟩

omit [CompactSpace X] in
theorem rectangularMatch (P Q R : Piece X)
    (eq : range P.j ∩ range Q.j = range R.j)
    (l : R.frame.MatchOn P.frame (range R.j))
    (r : R.frame.MatchOn Q.frame (range R.j)) :
    P.frame.Matches Q.frame := by
  change P.frame.MatchOn Q.frame (range P.j ∩ range Q.j)
  rw [eq]
  exact (l.symm Subset.rfl (eq.symm.subset.trans inter_subset_left)).trans r Subset.rfl

end ProductComparisons

section ShortCollars
open JointTopology HandleData
variable {n : ℕ} {B : Atlas X (n+1)} {S Y V : Set X} {R : ProductRegion X}
  {r : ℝ}

omit [CompactSpace X] [T2Space X] in
theorem shortEnd (h : IsEnd B S Y V R) (hr : r ∈ Ioo 0 1) :
    IsEnd B S Y V (shortened R hr) := by
  refine ⟨h.1,?_,?_,?_,fun z => h.2.2.2.2 (z.1,scaleTime hr z.2)⟩
  · intro z d s f x _
    have eq : ambient Subtype.val s (Prod.snd ∘ f) x ↔
        ambient Subtype.val s (scaleTime hr ∘ Prod.snd ∘ f) x := by
      constructor
      · rintro ⟨U,o,m,g,dg,e⟩
        exact ⟨U,o,m,fun u => r*g u,contDiffOn_const.mul dg,
          e.mono fun _ he => congrArg (r * ·) he⟩
      rintro ⟨U,o,m,g,dg,e⟩
      refine ⟨U,o,m,fun u => r⁻¹*g u,contDiffOn_const.mul dg,?_⟩
      filter_upwards [e] with y hy
      change g y.val = r * (f y).2.val at hy
      rw [hy,inv_mul_cancel_left₀ hr.1.ne']
      rfl
    exact (and_congr Iff.rfl eq).trans
      (h.2.1 _ d s (fun y => ((f y).1,scaleTime hr (f y).2)) x rfl)
  · rintro _ ⟨z,rfl⟩
    exact h.2.2.1 (mem_range_self _)
  intro y hy
  let a : ↥R.base := ⟨y,h.1.symm.subset hy⟩
  have nb : {z : ↥R.base × I | z.2.val < r} ∈ 𝓝 (a,0) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
      (gt_mem_nhds hr.1)
  have im := R.emb.isInducing.image_mem_nhdsWithin nb
  rw [R.zero] at im
  apply mem_of_superset (nhdsWithin_le_of_mem (h.2.2.2.1 y hy) im)
  rintro _ ⟨⟨b,t⟩,m,rfl⟩
  have lt : t.val < r := m
  let u : I := ⟨t.val/r,div_nonneg t.property.1 hr.1.le,(div_le_one hr.1).mpr lt.le⟩
  have e : scaleTime hr u = t := Subtype.ext (mul_div_cancel₀ _ hr.1.ne')
  exact ⟨(b,u),congrArg (fun v => R.map (b,v)) e⟩

omit [CompactSpace X] [T2Space X] in
theorem shortRange (h : IsEnd B S Y V R) (cp : IsCompact R.base)
    (P : Piece ↥V) (sub : range R.map ⊆ range (Subtype.val ∘ P.j)) :
    ∃ r : ℝ, ∃ hr : r ∈ Ioo 0 1, range (shortened R hr).map ⊆ Subtype.val '' interior (range P.j) := by
  let g : ↥R.base × I → ↥V := fun z => ⟨R.map z,h.2.2.1 (mem_range_self _)⟩
  have cg : Continuous g := R.emb.continuous.subtype_mk _
  have start (x : ↥R.base) : g (x,0) ∈ interior (range P.j) := by
    rw [mem_interior_iff_mem_nhds]
    have m : range R.map ∈ 𝓝[V] (g (x,0)).val := by
      change range R.map ∈ 𝓝[V] (R.map (x,0))
      rw [R.zero]
      exact h.2.2.2.1 _ (h.1.subset x.property)
    have pre : Tendsto (Subtype.val : ↥V → X) (𝓝 (g (x,0))) (𝓝[V] (g (x,0)).val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun y => y.property⟩
    filter_upwards [pre m] with y hy
    obtain ⟨z,hz⟩ := sub hy
    exact ⟨z,Subtype.ext hz⟩
  let : CompactSpace ↥R.base := isCompact_iff_compactSpace.mp cp
  obtain ⟨U,Z,_,oz,su,sz,subz⟩ := generalized_tube_lemma
    (isCompact_univ (X := ↥R.base)) (isCompact_singleton (x := (0:I)))
    (isOpen_interior.preimage cg) (by rintro ⟨x,t⟩ ⟨_,ht⟩; change t = 0 at ht; subst t; exact start x)
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (oz.mem_nhds (sz (mem_singleton _)))
  obtain ⟨r,hr,hmin⟩ := exists_between (lt_min he zero_lt_one)
  have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr,(lt_min_iff.mp hmin).2⟩
  refine ⟨r,hr',?_⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  have m : scaleTime hr' t ∈ Z := by
    apply ball
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:I).val = (0:ℝ) from rfl,sub_zero,
      abs_of_nonneg (scaleTime hr' t).property.1]
    exact (mul_le_of_le_one_right hr.le t.property.2).trans_lt (lt_min_iff.mp hmin).1
  exact ⟨g (x,scaleTime hr' t),subz ⟨su (mem_univ x),m⟩,rfl⟩

omit [CompactSpace X] in
theorem protectEnd (h : IsEnd B S Y V R) (P : Piece ↥V)
    (prod : LocalProduct P.H (Subtype.val ∘ P.j) S R) :
    ∃ (Q : Piece ↥V) (W : ProductRegion X), IsEnd B S Y V W ∧
      LocalProduct Q.H (Subtype.val ∘ Q.j) S W ∧ range Q.j ⊆ interior (range P.j) ∧
      Q.frame.MatchOn P.frame (range Q.j) := by
  obtain ⟨A,H,f,mark,eq,fit⟩ := prod
  let : CompactSpace ↥(realization A.K) := isCompact_iff_compactSpace.mp (compact_real A.finite)
  have cp : IsCompact R.base := isCompact_iff_compactSpace.mpr A.h.compactSpace
  have sub : range R.map ⊆ range (Subtype.val ∘ P.j) := by
    rw [← eq]
    exact range_comp_subset_range _ _
  obtain ⟨r,hr,into⟩ := shortRange h cp P sub
  let j := P.j ∘ f
  let ej := P.emb.comp fit.1
  let F := cylinderPiece H ej
  have m : P.frame.MatchOn F.frame (range j) := match_of_fit P F (f := f) rfl fit
  have jf : range j ⊆ range P.j := range_comp_subset_range _ _
  let k : ↥R.base × I → ↥V := fun z => j (z.1,scaleTime hr z.2)
  have ek : IsEmbedding k := ej.comp (IsEmbedding.id.prodMap (scaleEmbedding hr))
  let Q := cylinderPiece H ek
  have kj : range k ⊆ range j := by rintro _ ⟨z,rfl⟩; exact mem_range_self _
  have e : Subtype.val ∘ k = (shortened R hr).map :=
    funext fun z => congrFun eq (z.1,scaleTime hr z.2)
  refine ⟨Q,shortened R hr,shortEnd h hr,⟨A,H,id,mark,e,fits_id H.toSimplices⟩,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨w,hw,ew⟩ := into ⟨z,rfl⟩
    change k z ∈ interior (range P.j)
    exact (show w = k z from Subtype.ext (ew.trans (congrFun e z).symm)) ▸ hw
  let l : ℝ →ᵃ[ℝ] ℝ := (2*r) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1
  have ht (t : I) : Panels.height (scaleTime hr t) = l t.val := by
    change 2*(r*t.val)-1 = (2*r)*t.val-1
    rw [mul_assoc]
  have cm := cylinderMatch H ej H ek id (scaleTime hr) l ht (fun _ => rfl)
    (fun _ _ => ⟨AffineMap.id ℝ _,fun _ _ => rfl⟩)
  exact cm.trans (m.symm jf Subset.rfl) kj

end ShortCollars

section Exterior
open JointTopology HandleData
open private support_inside carries_of_dense from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing
variable {d k q m : ℕ} {B : Atlas X (d+1)} {S : Set X} {T : Trace B S k q m}
  {F₀ E₀ : T.Enlargement}

omit [CompactSpace X] [T2Space X] in
theorem restrictMarkedRegular {Y : Type} [TopologicalSpace Y] (A : Simplices X) {u : Y → X}
    (emb : IsEmbedding u) (mark : A.carries (range u)) {D : Set X} (hD : A.carries D) :
    ∃ C : Simplices Y, C.carries (u ⁻¹' D) ∧
      (∀ {n} (B : Atlas X n), SmoothTriangulation B A.K A.h → RegularFaces B C.K (u ∘ C.h)) ∧
      ∃ a : (C.V → ℝ) →ₗ[ℝ] (A.V → ℝ), ∀ z, a (C.h.symm z).val = (A.h.symm (u z)).val := by
  obtain ⟨_,L,sub,test⟩ := mark
  have inc : realization L ⊆ realization A.K := by
    exact iUnion₂_subset fun s hs => subset_iUnion₂ (s := fun s _ => faceSet s) s (sub hs)
  let j := Set.inclusion inc
  let e := A.h.isEmbedding.comp (IsEmbedding.inclusion inc)
  have im : range (A.h ∘ j) = range u := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (test (j y)).mp y.property
    intro h
    have m := (test (A.h.symm x)).mpr (by rwa [A.h.apply_symm_apply])
    exact ⟨⟨_,m⟩,A.h.apply_symm_apply x⟩
  let f : Triangulation L Y :=
    e.toHomeomorph.trans ((Homeomorph.setCongr im).trans emb.toHomeomorph.symm)
  have eq (x) : u (f x) = A.h (j x) :=
    congrArg Subtype.val (emb.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr im (e.toHomeomorph x)))
  let C : Simplices Y := ⟨_,L,A.finite.subset sub,f⟩
  refine ⟨C,?_,?_,LinearMap.id,?_⟩
  · apply carries_of_dense (hD.1.preimage emb.continuous) subset_closure
    intro x hx s hs _ pos y hy
    change u (f x) ∈ D at hx
    change u (f y) ∈ D
    rw [eq] at hx ⊢
    exact support_inside hD hx (s := s) pos (j y) hy
  · intro n B reg s hs b hb x hx m
    change u (f x) ∈ b.dom at m
    rw [eq] at m
    obtain ⟨U,o,mem,g,dg,inj,localEq⟩ := reg s (sub hs) b hb (j x) hx m
    refine ⟨U,o,mem,g,dg,inj,?_⟩
    intro y hy my
    change u (f y) ∈ b.dom ∧ g _ = b.coord (u (f y))
    rw [eq]
    exact localEq (j y) hy my
  intro z
  change (j (f.symm z)).val = _
  exact congrArg Subtype.val (A.h.injective (by rw [A.h.apply_symm_apply,← eq,f.apply_symm_apply]))

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
omit [CompactSpace X] in
theorem exteriorInterior (sub : E₀.outside ⊆ interior F₀.outside) :
    Subtype.val ⁻¹' E₀.exterior ⊆ interior ((Subtype.val : ↥T.region → X) ⁻¹' F₀.exterior) := by
  let : CompactSpace T.N.X := T.compact
  let Z := {z : T.N.X × I | z.1 ∉ interior F₀.outside}
  have cz : IsClosed (T.cyl '' Z) :=
    ((isOpen_interior.isClosed_compl.preimage continuous_fst).isCompact.image
      T.cylinder.continuous).isClosed
  let H := ⋃ i, range (T.disk i)
  have ch : IsClosed H := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (T.disks i).continuous).isClosed
  have away : Subtype.val ⁻¹' E₀.exterior ⊆
      (Subtype.val : ↥T.region → X) ⁻¹' (T.cyl '' Z ∪ H)ᶜ := by
    intro x hx h
    obtain ⟨z,hz,e⟩ := hx
    rcases h with ⟨w,hw,ew⟩|h
    · exact hw (T.cylinder.injective (e.trans ew.symm) ▸ sub hz)
    obtain ⟨i,y,ey⟩ := mem_iUnion.mp h
    obtain ⟨w,eq,_⟩ := (T.glue i z y).mp (e.trans ey.symm)
    exact hz (mem_iUnion.mpr ⟨i,Widen.foot_inside E₀ i ⟨w,(congrArg Prod.fst eq).symm⟩⟩)
  refine away.trans (interior_maximal ?_ ((cz.union ch).isOpen_compl.preimage continuous_subtype_val))
  intro x hx
  obtain ⟨z,hz⟩ := x.property.resolve_right (fun h => hx (Or.inr h))
  have h : z.1 ∈ interior F₀.outside := by
    by_contra hn
    exact hx (Or.inl ⟨z,hn,hz⟩)
  exact ⟨z,show z.1 ∈ F₀.outside from interior_subset h,hz⟩

omit [CompactSpace X] [T2Space X] in
theorem exteriorInclusion (sub : E₀.outside ⊆ interior F₀.outside) :
    ∃ u : ↥(exteriorProduct E₀).base → ↥(exteriorProduct F₀).base,
      IsEmbedding u ∧ (∀ x, (u x).val = x.val) ∧
      range u = {x | x.val ∈ (exteriorProduct E₀).base} ∧
      ∀ z, (exteriorProduct F₀).map (u z.1,z.2) = (exteriorProduct E₀).map z := by
  have s : E₀.outside ⊆ F₀.outside := sub.trans interior_subset
  let u := (floorCoord F₀) ∘ Set.inclusion s ∘ (floorCoord E₀).symm
  have eq (x) : (u x).val = x.val :=
    congrArg Subtype.val ((floorCoord E₀).apply_symm_apply x)
  refine ⟨u,(floorCoord F₀).isEmbedding.comp ((IsEmbedding.inclusion s).comp
    (floorCoord E₀).symm.isEmbedding),eq,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      change (u y).val ∈ (exteriorProduct E₀).base
      erw [eq]; exact y.property
    exact fun h => ⟨⟨_,h⟩,Subtype.ext (eq _)⟩
  rintro ⟨x,t⟩
  obtain ⟨y,rfl⟩ := (floorCoord E₀).surjective x
  have ey : u (floorCoord E₀ y) = floorCoord F₀ (Set.inclusion s y) :=
    congrArg (floorCoord F₀ ∘ Set.inclusion s) ((floorCoord E₀).symm_apply_apply y)
  exact (congrArg (fun w => (exteriorProduct F₀).map (w,t)) ey).trans
    ((exterior_at F₀ _ _).trans (exterior_at E₀ _ _).symm)

omit [CompactSpace X] in
theorem protectExterior (sub : E₀.outside ⊆ interior F₀.outside) (P : Piece ↥T.region)
    {A : Simplices ↥(exteriorProduct F₀).base} (H : CylinderMesh A)
    (mark : A.carries {x | x.val ∈ S}) (inner : A.carries {x | x.val ∈ (exteriorProduct E₀).base})
    {f : ↥(exteriorProduct F₀).base × I → P.Y} (eq : (Subtype.val ∘ P.j) ∘ f =
      (exteriorProduct F₀).map) (fit : P.H.Fits H.toSimplices f) :
    ∃ Q : Piece ↥T.region, LocalProduct Q.H (Subtype.val ∘ Q.j) S (exteriorProduct E₀) ∧
      range Q.j ⊆ interior (range P.j) ∧ Q.frame.MatchOn P.frame (range Q.j) := by
  obtain ⟨u,eu,pu,im,up⟩ := exteriorInclusion sub
  obtain ⟨C,m,_,a,ea⟩ := restrictMarkedRegular A eu (by rwa [im]) mark
  obtain ⟨G⟩ := cylinderMesh_exists C
  let j := P.j ∘ f
  let ej := P.emb.comp fit.1
  let F := cylinderPiece H ej
  have jf : range j ⊆ range P.j := range_comp_subset_range _ _
  have m₀ : P.frame.MatchOn F.frame (range j) := match_of_fit P F (f := f) rfl fit
  let k := j ∘ Prod.map u (id : I → I)
  let ek : IsEmbedding k := ej.comp (eu.prodMap IsEmbedding.id)
  let Q := cylinderPiece G ek
  have e : Subtype.val ∘ k = (exteriorProduct E₀).map :=
    funext fun z => (congrFun eq (u z.1,z.2)).trans (up z)
  have markC : C.carries {x | x.val ∈ S} := by
    have d : u ⁻¹' {x | x.val ∈ S} = {x | x.val ∈ S} := by
      ext x
      exact (show (u x).val ∈ S ↔ x.val ∈ S by rw [pu])
    rwa [← d]
  refine ⟨Q,⟨C,G,id,markC,e,fits_id G.toSimplices⟩,?_,?_⟩
  · have inc : Subtype.val ⁻¹' F₀.exterior ⊆ range P.j := by
      rw [← exterior_range,← eq]
      rintro x ⟨y,h⟩
      exact ⟨f y,Subtype.ext h⟩
    apply Subset.trans _ ((exteriorInterior sub).trans (interior_mono inc))
    rintro _ ⟨z,rfl⟩
    rw [← exterior_range]
    exact ⟨z,(congrFun e z).symm⟩
  let l : ℝ →ᵃ[ℝ] ℝ := (2:ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1
  have cm := cylinderMatch H ej G ek u id l (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => ⟨a.toAffineMap,fun z _ => ea z⟩)
  exact cm.trans (m₀.symm jf Subset.rfl) (range_comp_subset_range _ _)

end Exterior

section Wide
variable {d k q m : ℕ} {B : Atlas X (d+1)} {S L U : Set X} {T : Trace B S k q m}
    {W : CornerManifold (d+1) X} {c : ℕ → ℕ}

/-- Data only on the wider exterior and the two end collars. -/
structure WidePanels (W : CornerManifold (d+1) X) (T : Trace B S k q m)
    (F E : T.Enlargement) where
  pieces : Set (Piece ↥T.region)
  fin : pieces.Finite
  joint : ∀ P ∈ pieces, ∀ Q ∈ pieces, P.frame.Matches Q.frame
  smooth : ∀ P ∈ pieces, RegularFaces B P.H.K ((Subtype.val ∘ P.j) ∘ P.H.h)
  paths : LocalPaths (windows (onSet (cornerAtlas W) T.region)) (panelUnion pieces)
  ends : ∀ Y, Y = T.low ∨ Y = T.high →
    ∃ V : ProductRegion X, IsEnd B S Y T.region V ∧
      ∃ P ∈ pieces, LocalProduct P.H (Subtype.val ∘ P.j) S V
  outside : ∃ P ∈ pieces, ∃ (A : Simplices ↥(exteriorProduct F).base)
      (H : CylinderMesh A) (f : ↥(exteriorProduct F).base × I → P.Y),
      A.carries {x | x.val ∈ S} ∧ A.carries {x | x.val ∈ (exteriorProduct E).base} ∧
      (Subtype.val ∘ P.j) ∘ f = (exteriorProduct F).map ∧ P.H.Fits H.toSimplices f

omit [CompactSpace X] in
theorem WidePanels.protect {F E : T.Enlargement} (h : WidePanels W T F E)
    (sub : E.outside ⊆ interior F.outside) : Nonempty (CompatiblePanels W T) := by
  let inner := fun Q : Piece ↥T.region => ∃ P ∈ h.pieces,
    range Q.j ⊆ interior (range P.j) ∧ Q.frame.MatchOn P.frame (range Q.j)
  have pick (Y) (e : Y = T.low ∨ Y = T.high) :
      ∃ (Q : Piece ↥T.region) (V : ProductRegion X), inner Q ∧ IsEnd B S Y T.region V ∧
        LocalProduct Q.H (Subtype.val ∘ Q.j) S V := by
    obtain ⟨V,hv,P,hp,hprod⟩ := h.ends Y e
    obtain ⟨Q,R,hr,p,s,a⟩ := protectEnd hv P hprod
    exact ⟨Q,R,⟨P,hp,s,a⟩,hr,p⟩
  obtain ⟨P,R,ip,hr,pr⟩ := pick T.low (.inl rfl)
  obtain ⟨Q,V,iq,hv,pv⟩ := pick T.high (.inr rfl)
  obtain ⟨Z,hz,A,H,f,mark,wall,eq,fit⟩ := h.outside
  obtain ⟨G,pg,sg,ag⟩ := protectExterior sub Z H mark wall eq fit
  let D : Set (Piece ↥T.region) := {P,Q,G}
  have all (J) (hj : J ∈ D) : inner J := by
    rcases hj with rfl|rfl|h
    · exact ip
    · exact iq
    have ej : J = G := h
    exact ej.symm ▸ (show inner G from ⟨Z,hz,sg,ag⟩)
  refine ⟨⟨h.pieces,h.fin,h.joint,h.smooth,h.paths,D,by simp [D],?_,?_,?_,
    E,G,by simp [D],pg⟩⟩
  · intro J hj
    obtain ⟨M,hm,s,a⟩ := all J hj
    exact ⟨M,hm,s.trans interior_subset,a⟩
  · intro J hj
    obtain ⟨M,hm,s,_⟩ := all J hj
    exact s.trans (interior_mono (subset_iUnion₂ (s := fun M _ => range M.j) M hm))
  rintro Y (rfl|rfl)
  · exact ⟨R,hr,P,by simp [D],pr⟩
  exact ⟨V,hv,Q,by simp [D],pv⟩

omit [CompactSpace X] in
theorem traceMeshesOfWide (da : Describes (tests B) B) (D : Schedule B L U S c)
    (smooth : SmoothSchedule D)
    (build : ∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → ∀ C : AttachmentCharts (D.trace i),
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        ∀ F E : (D.trace i).Enlargement,
        (∀ j z, (D.trace i).cyl z ∈ closure (C.rimChart j).zone → z.1 ∈ interior (F.footprint j)) →
        (∀ j, F.footprint j ⊆ interior (E.footprint j)) →
        (∀ j, E.footprint j ⊆ C.tube j) → E.outside ⊆ interior F.outside →
        Nonempty (WidePanels W (D.trace i) F E)) :
    ∀ i : Fin (d+2), ∃ P : Piece X, TraceMesh B S (D.trace i) P := by
  apply traceMeshesOfPanels da D smooth
  intro W plots depth i pos C lo hi
  obtain ⟨F,E,zone,feet,tubes,sub⟩ := nested C
  obtain ⟨p⟩ := build W plots depth i pos C lo hi F E zone feet tubes sub
  exact p.protect sub

end Wide

section ThreeProducts
open Panels
variable {R V : ProductRegion X} {D : Set X}
    {A : Simplices ↥R.base} {C : Simplices ↥V.base}

def insideMap (h : range R.map ⊆ D) (z : ↥R.base × I) : ↥D :=
  ⟨R.map z,h (mem_range_self _)⟩

omit [T2Space X] [CompactSpace X] in
theorem insideEmb (h : range R.map ⊆ D) : IsEmbedding (insideMap h) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp R.emb

def insidePiece (h : range R.map ⊆ D) (H : CylinderMesh A) : Piece ↥D :=
  cylinderPiece H (insideEmb h)

omit [T2Space X] [CompactSpace X] in
theorem insideImage (h : range R.map ⊆ D) (H : CylinderMesh A) :
    range (insidePiece h H).j = Subtype.val ⁻¹' range R.map := by
  ext x
  exact ⟨fun ⟨z,e⟩ => ⟨z,congrArg Subtype.val e⟩,fun ⟨z,e⟩ => ⟨z,Subtype.ext e⟩⟩

/-- The exterior base lies at one end of the collar. The overlap uses
the entire collar interval over this base, and an affine time interval
in the exterior product. -/
def EndRectangle (R V : ProductRegion X) (A : Simplices ↥R.base)
    (C : Simplices ↥V.base) :=
  ∃ (u : ↥R.base → ↥V.base) (t : I → I) (l : ℝ →ᵃ[ℝ] ℝ), IsEmbedding u ∧
    (∀ z : ↥R.base × I, V.map (u z.1,z.2) = R.map (z.1,t z.2)) ∧
    range R.map ∩ range V.map = range (fun z : ↥R.base × I => V.map (u z.1,z.2)) ∧
    (∀ r : I, height (t r) = l r.val) ∧
    ∀ s ∈ A.K.faces, ∃ a : (A.V → ℝ) →ᵃ[ℝ] (C.V → ℝ),
      ∀ z, (A.h.symm z).val ∈ faceSet s →
        a (A.h.symm z).val = (C.h.symm (u z)).val

omit [CompactSpace X] in
theorem EndRectangle.matchPieces (h : EndRectangle R V A C) (hr : range R.map ⊆ D)
    (hv : range V.map ⊆ D) (H : CylinderMesh A) (G : CylinderMesh C) :
    (insidePiece hr H).frame.Matches (insidePiece hv G).frame := by
  obtain ⟨u,t,l,eu,eq,overlap,ht,aff⟩ := h
  let j := insideMap hv ∘ Prod.map u (id : I → I)
  have ej : IsEmbedding j := (insideEmb hv).comp (eu.prodMap IsEmbedding.id)
  apply rectangularMatch _ _ (cylinderPiece H ej)
  · rw [insideImage,insideImage,← preimage_inter,overlap]
    ext x
    exact ⟨fun ⟨z,e⟩ => ⟨z,Subtype.ext e⟩,fun ⟨z,e⟩ => ⟨z,congrArg Subtype.val e⟩⟩
  · exact cylinderMatch H (insideEmb hr) H ej id t l ht
      (fun z => Subtype.ext (eq z).symm) (fun _ _ => ⟨AffineMap.id ℝ _,fun _ _ => rfl⟩)
  let l₀ : ℝ →ᵃ[ℝ] ℝ := (2:ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1
  exact cylinderMatch G (insideEmb hv) H ej u id l₀ (fun _ => rfl) (fun _ => rfl) aff

variable {d k q m : ℕ} {B : Atlas X (d+1)} {S : Set X} {T : Trace B S k q m}
    {W : CornerManifold (d+1) X}

omit [CompactSpace X] in
theorem threeProducts (da : Describes (tests B) B) (F E : T.Enlargement)
    {L U : ProductRegion X} (lo : IsEnd B S T.low T.region L)
    (hi : IsEnd B S T.high T.region U) (sep : Disjoint (range L.map) (range U.map))
    (ext : MarkedBase B S (exteriorProduct F)) (a : MarkedBase B S L) (b : MarkedBase B S U)
    (wall : ext.mesh.carries {x | x.val ∈ (exteriorProduct E).base})
    (left : EndRectangle (exteriorProduct F) L ext.mesh a.mesh)
    (right : EndRectangle (exteriorProduct F) U ext.mesh b.mesh)
    (paths : LocalPaths (windows (onSet (cornerAtlas W) T.region))
      (Subtype.val ⁻¹' (F.exterior ∪ range L.map ∪ range U.map))) :
    Nonempty (WidePanels W T F E) := by
  obtain ⟨H⟩ := cylinderMesh_exists ext.mesh
  obtain ⟨G⟩ := cylinderMesh_exists a.mesh
  obtain ⟨J⟩ := cylinderMesh_exists b.mesh
  have incl : range (exteriorProduct F).map ⊆ T.region := by
    rw [exterior_range]
    rintro _ ⟨z,_,rfl⟩
    exact Or.inl (mem_range_self _)
  let P := insidePiece incl H
  let Q := insidePiece lo.2.2.1 G
  let R := insidePiece hi.2.2.1 J
  let D : Set (Piece ↥T.region) := {P,Q,R}
  have casesD (Z) (h : Z ∈ D) : Z = P ∨ Z = Q ∨ Z = R := by simpa [D] using h
  have pq := left.matchPieces incl lo.2.2.1 H G
  have pr := right.matchPieces incl hi.2.2.1 H J
  have qr : Q.frame.Matches R.frame := by
    apply Frame.disjoint
    change Disjoint (range (insidePiece lo.2.2.1 G).j) (range (insidePiece hi.2.2.1 J).j)
    rw [insideImage,insideImage]
    exact sep.preimage _
  refine ⟨⟨D,by simp [D],?_,?_,?_,?_,P,by simp [D],ext.mesh,H,id,ext.side,wall,rfl,
    fits_id H.toSimplices⟩⟩
  · intro Z hz Y hy
    rcases casesD Z hz with rfl|rfl|rfl <;> rcases casesD Y hy with rfl|rfl|rfl
    · exact Frame.refl _
    · exact pq
    · exact pr
    · exact Frame.reverse pq
    · exact Frame.refl _
    · exact qr
    · exact Frame.reverse pr
    · exact Frame.reverse qr
    exact Frame.refl _
  · intro Z hz
    rcases casesD Z hz with rfl|rfl|rfl
    · exact cylinder_regular da (exterior_regular F) ext.regular H
    · exact cylinder_regular da lo.2.1 a.regular G
    exact cylinder_regular da hi.2.1 b.regular J
  · have eq : panelUnion D = Subtype.val ⁻¹' (F.exterior ∪ range L.map ∪ range U.map) := by
      simp only [panelUnion,D,biUnion_insert,biUnion_singleton,P,Q,R,insideImage,
        exterior_range,preimage_union,union_assoc]
    rwa [eq]
  rintro Y (rfl|rfl)
  · exact ⟨L,lo,Q,by simp [D],a.mesh,G,id,a.side,rfl,fits_id G.toSimplices⟩
  exact ⟨U,hi,R,by simp [D],b.mesh,J,id,b.side,rfl,fits_id J.toSimplices⟩

end ThreeProducts

section Rectangles
open Panels JointTopology HandleData
variable {R V : ProductRegion X} {d k q m : ℕ} {B : Atlas X (d+1)}
  {S Y D : Set X} {T : Trace B S k q m}

omit [T2Space X] [CompactSpace X] in
theorem shortenInto (V : ProductRegion X) (cp : IsCompact V.base)
    {O : Set X} (op : IsOpen O) (sub : V.base ⊆ O) :
    ∃ r : ℝ, ∃ hr : r ∈ Ioo 0 1, range (shortened V hr).map ⊆ O := by
  let : CompactSpace ↥V.base := isCompact_iff_compactSpace.mp cp
  obtain ⟨U,Z,_,oz,su,sz,subz⟩ := generalized_tube_lemma
    (isCompact_univ (X := ↥V.base)) (isCompact_singleton (x := (0:I)))
    (op.preimage V.emb.continuous) (by
      rintro ⟨x,t⟩ ⟨_,ht⟩
      change t = 0 at ht
      subst t
      exact show V.map (x,0) ∈ O by rw [V.zero]; exact sub x.property)
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (oz.mem_nhds (sz (mem_singleton _)))
  obtain ⟨r,hr,hmin⟩ := exists_between (lt_min he zero_lt_one)
  have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hr,(lt_min_iff.mp hmin).2⟩
  refine ⟨r,hr',?_⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  have m : scaleTime hr' t ∈ Z := by
    apply ball
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show (0:I).val = (0:ℝ) from rfl,sub_zero,
      abs_of_nonneg (scaleTime hr' t).property.1]
    exact (mul_le_of_le_one_right hr.le t.property.2).trans_lt (lt_min_iff.mp hmin).1
  exact subz (show (x,scaleTime hr' t) ∈ U ×ˢ Z from ⟨su (mem_univ x),m⟩)

omit [CompactSpace X] in
theorem EndAgreement.shorten (h : EndAgreement R V)
    (cr : IsCompact R.base) (cv : IsCompact V.base)
    {O : Set X} (op : IsOpen O) (sub : V.base ⊆ O) :
    ∃ r : ℝ, ∃ hr : r ∈ Ioo 0 1, range (shortened V hr).map ⊆ O ∧
      ∀ (A : Simplices ↥R.base) (C : Simplices ↥V.base),
        (∀ s ∈ A.K.faces, ∃ a : (A.V → ℝ) →ᵃ[ℝ] (C.V → ℝ),
          ∀ z, (A.h.symm z).val ∈ faceSet s →
            a (A.h.symm z).val = (C.h.symm (h.u z)).val) →
        EndRectangle R (shortened V hr) A C := by
  let : CompactSpace ↥R.base := isCompact_iff_compactSpace.mp cr
  let bad := R.map '' (Prod.snd ⁻¹' (interior (range h.time))ᶜ)
  have cl : IsClosed bad := ((isOpen_interior.isClosed_compl.preimage
    continuous_snd).isCompact.image R.emb.continuous).isClosed
  have ok : V.base ⊆ O ∩ badᶜ := by
    intro x hx
    refine ⟨sub hx,?_⟩
    rintro ⟨z,hz,rfl⟩
    exact hz (mem_interior_iff_mem_nhds.mpr (h.near z hx))
  obtain ⟨r,hr,into⟩ := shortenInto V cv (op.inter cl.isOpen_compl) ok
  refine ⟨r,hr,into.trans inter_subset_left,?_⟩
  intro A C aff
  refine ⟨h.u,h.time ∘ scaleTime hr,h.affine.comp (r • AffineMap.id ℝ ℝ),h.emb,
    fun z => h.agree _ _,?_,fun t => h.coord (scaleTime hr t),aff⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨x,t⟩,rfl⟩,⟨⟨y,s⟩,e⟩⟩
    have mem : t ∈ interior (range h.time) := by
      by_contra hn
      exact (into ⟨(y,s),e⟩).2 ⟨(x,t),hn,rfl⟩
    obtain ⟨v,rfl⟩ := interior_subset mem
    have eq := V.emb.injective (e.trans (h.agree x v).symm)
    have ey : y = h.u x := congrArg Prod.fst eq
    subst y
    exact ⟨(x,s),e⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  exact ⟨⟨(x,h.time (scaleTime hr t)),(h.agree _ _).symm⟩,mem_range_self _⟩


omit [T2Space X] [CompactSpace X] in
theorem agreementOfCoordinates (F : T.Enlargement) (V : ProductRegion X)
    (t : I → I) (l : ℝ →ᵃ[ℝ] ℝ) (ht : ∀ s, height (t s) = l s.val)
    (near : range t ∈ 𝓝 (t 0))
    (level : ∀ z, T.cyl z ∈ V.base → z.2 = t 0)
    (eq : ∀ x ∈ F.outside, ∀ s, ∃ y : ↥V.base, y.val = T.cyl (x,t 0) ∧
      V.map (y,s) = T.cyl (x,t s)) :
    Nonempty (EndAgreement (exteriorProduct F) V) := by
  let b := fun x : ↥(exteriorProduct F).base => ((floorCoord F).symm x).val
  have hb : IsEmbedding b := IsEmbedding.subtypeVal.comp (floorCoord F).symm.isEmbedding
  have ex (x : ↥(exteriorProduct F).base) (s : I) :=
    eq (b x) ((floorCoord F).symm x).property s
  choose u hu using fun x => ex x 0
  have eu : IsEmbedding u := by
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    rw [show Subtype.val ∘ u = T.cyl ∘ (fun x => (x,t 0)) ∘ b from funext fun x => (hu x).1]
    exact T.cylinder.comp ((isEmbedding_graph continuous_const).comp hb)
  refine ⟨⟨u,eu,t,l,ht,?_,?_⟩⟩
  · intro x s
    obtain ⟨y,hy,e⟩ := ex x s
    rw [show u x = y from Subtype.ext ((hu x).1.trans hy.symm)]
    exact e
  intro z hz
  rw [show z.2 = t 0 from level (b z.1,z.2) hz]
  exact near

omit [T2Space X] [CompactSpace X] in
theorem exteriorAgreements (C : AttachmentCharts T) (F : T.Enlargement)
    (off : ∀ x ∈ F.outside, x ∉ ⋃ i, C.tube i) :
    Nonempty (EndAgreement (exteriorProduct F) C.start) ∧
    Nonempty (EndAgreement (exteriorProduct F) C.finish) := by
  obtain ⟨a,ha,small,agree⟩ := C.exterior
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨ha,by linarith⟩
  let f := scaleTime ha'
  let g : I → I := fun s => ⟨1-(f s).val,sub_nonneg.mpr (f s).property.2,
    sub_le_self _ (f s).property.1⟩
  have f0 : f 0 = 0 := Subtype.ext (mul_zero a)
  have g0 : g 0 = 1 := by
    apply Subtype.ext
    change 1-a*0 = (1:ℝ)
    ring
  constructor
  · apply agreementOfCoordinates F C.start f
      ((2*a) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1)
    · intro s
      change 2*(a*s.val)-1 = 2*a*s.val-1
      ring
    · rw [f0]
      have nb : {s : I | s.val < a} ∈ 𝓝 (0:I) :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (gt_mem_nhds ha)
      filter_upwards [nb] with s hs
      exact ⟨⟨s.val/a,div_nonneg s.property.1 ha.le,(div_le_one ha).mpr
        (show s.val < a from hs).le⟩,Subtype.ext (mul_div_cancel₀ _ ha.ne')⟩
    · intro z hz
      rw [C.bottom.1] at hz
      obtain ⟨x,e⟩ := hz
      rw [f0]
      exact congrArg Prod.snd (T.cylinder.injective e.symm)
    intro x hx s
    obtain ⟨y,hy,h⟩ := (agree x (off x hx) s).1
    exact ⟨y,by rwa [f0],h _ rfl⟩
  apply agreementOfCoordinates F C.finish g
    (AffineMap.const ℝ ℝ 1 - (2*a) • AffineMap.id ℝ ℝ)
  · intro s
    change 2*(1-a*s.val)-1 = 1-2*a*s.val
    ring
  · rw [g0]
    have nb : {s : I | 1-a < s.val} ∈ 𝓝 (1:I) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (lt_mem_nhds (show 1-a < (1:ℝ) by linarith))
    filter_upwards [nb] with s hs
    change 1-a < s.val at hs
    refine ⟨⟨(1-s.val)/a,div_nonneg (sub_nonneg.mpr s.property.2) ha.le,
      (div_le_one ha).mpr (by linarith)⟩,Subtype.ext ?_⟩
    change 1-a*((1-s.val)/a) = s.val
    rw [mul_div_cancel₀ _ ha.ne',sub_sub_cancel]
  · intro z hz
    rw [C.top.1] at hz
    rw [g0]
    rcases hz with ⟨w,hw,e⟩|hz
    · exact (congrArg Prod.snd (T.cylinder.injective e.symm)).trans hw.1
    obtain ⟨i,y,_,e⟩ := mem_iUnion.mp hz
    obtain ⟨w,p,_⟩ := (T.glue i z y).mp e.symm
    exact congrArg Prod.snd p
  intro x hx s
  obtain ⟨y,hy,h⟩ := (agree x (off x hx) s).2
  exact ⟨y,by rwa [g0],h _ rfl⟩

omit [T2Space X] [CompactSpace X] in
theorem rimlessAgreements (C : AttachmentCharts T) (F : T.Enlargement)
    (dim : k = 0 ∨ q = 0) :
    Nonempty (EndAgreement (exteriorProduct F) C.start) ∧
    Nonempty (EndAgreement (exteriorProduct F) C.finish) := by
  apply exteriorAgreements C F
  intro x hx h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨f,_,_,_,_,eq⟩ := C.collared i
  rw [eq] at hi
  rcases hi with foot|⟨z,_⟩
  · exact hx (mem_iUnion.mpr ⟨i,Widen.foot_inside F i foot⟩)
  have none (y : HandleData.Sphere 0) : False := by
    have h := y.property
    rw [Subsingleton.elim y.val 0,norm_zero] at h
    exact zero_ne_one h
  rcases dim with rfl|rfl
  · exact none z.1.1
  exact none z.1.2
variable {F₁ : T.Enlargement}

omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.plots (p : EndAgreement R V) (reg : R.regular B) :
    ∀ x, matchesAt (restricted B R.base) (restricted B V.base) p.u x := by
  intro x n s f z _
  let g : s → ↥R.base × I := fun y => (f y,p.time 0)
  have eq : R.map ∘ g = Subtype.val ∘ p.u ∘ f := by
    funext y
    exact (p.agree (f y) 0).symm.trans (V.zero _)
  have h := reg _ n s g z rfl
  rw [eq] at h
  have ht : ambient Subtype.val s (Prod.snd ∘ g) z :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => (p.time 0).val,contDiffOn_const,
      Eventually.of_forall fun _ => rfl⟩
  exact (show restricted B R.base s f z ↔ restricted B R.base s f z ∧ ambient Subtype.val s (Prod.snd ∘ g) z from ⟨fun h => ⟨h,ht⟩,And.left⟩).trans h

omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.side (p : EndAgreement (exteriorProduct F₁) V)
    (x) : (p.u x).val ∈ S ↔ x.val ∈ S := by
  rw [← V.zero, p.agree]
  exact exterior_side _ _

omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.transport (p : EndAgreement (exteriorProduct F₁) V)
    (da : Describes (tests B) B) (full : Function.Surjective p.u)
    (a : MarkedBase B S (exteriorProduct F₁)) :
    ∃ b : MarkedBase B S V, ∃ l : (a.mesh.V → ℝ) →ₗ[ℝ] (b.mesh.V → ℝ),
      ∀ x, l (a.mesh.h.symm x).val = (b.mesh.h.symm (p.u x)).val := by
  let e := p.emb.toHomeomorph.trans ((Homeomorph.setCongr (range_eq_univ.mpr full)).trans
    (Homeomorph.Set.univ _))
  have side : a.mesh.carries (e ⁻¹' {x | x.val ∈ S}) := by
    rw [show e ⁻¹' {x | x.val ∈ S} = {x | x.val ∈ S} from Set.ext p.side]
    exact a.side
  have reg := RegularFaces.map (describes_set da _) (describes_set da _) p.emb
    (p.plots (exterior_regular F₁)) a.mesh.finite a.mesh.h.continuous a.regular
  refine ⟨⟨moveBase a.mesh e,reg,move_mark side⟩,LinearMap.id,?_⟩
  intro x
  change (a.mesh.h.symm x).val = (a.mesh.h.symm (e.symm (e x))).val
  rw [e.symm_apply_apply]

open private empty_mark from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleMeshGluing
omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.restrictBase (p : EndAgreement (exteriorProduct F₁) V)
    (da : Describes (tests B) B) (cl : IsClopen (range p.u))
    (a : MarkedBase B S V) :
    ∃ b : MarkedBase B S (exteriorProduct F₁), ∃ l : (b.mesh.V → ℝ) →ₗ[ℝ] (a.mesh.V → ℝ),
      ∀ x, l (b.mesh.h.symm x).val = (a.mesh.h.symm (p.u x)).val := by
  have car : a.mesh.carries (range p.u) :=
    closed_mark cl.isClosed (by rw [cl.frontier_eq]; exact empty_mark _)
  obtain ⟨H,m,reg,l,hl⟩ := restrictMarkedRegular a.mesh p.emb car a.side
  rw [show p.u ⁻¹' {x | x.val ∈ S} = {x | x.val ∈ S} from Set.ext p.side] at m
  have sm : RegularFaces (pullPatch p.u '' onSet B V.base) H.K H.h := by
    rintro s hs _ ⟨b,hb,rfl⟩
    exact reg _ a.regular s hs b hb
  have test := p.plots (exterior_regular F₁)
  exact ⟨⟨H, RegularFaces.map ((describes_set da _).pull p.emb test)
    (describes_set da _) IsEmbedding.id (fun _ _ _ _ _ _ => Iff.rfl)
    H.finite H.h.continuous sm,m⟩,l,hl⟩

omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.pairBases {U : ProductRegion X}
    (p : EndAgreement (exteriorProduct F₁) V) (h : EndAgreement (exteriorProduct F₁) U)
    (da : Describes (tests B) B) (cl : IsClopen (range p.u)) (full : Function.Surjective h.u)
    (pv : HasPanel B S V) :
    ∃ (ext : MarkedBase B S (exteriorProduct F₁)) (a : MarkedBase B S V) (b : MarkedBase B S U),
      (∃ l : (ext.mesh.V → ℝ) →ₗ[ℝ] (a.mesh.V → ℝ),
        ∀ x, l (ext.mesh.h.symm x).val = (a.mesh.h.symm (p.u x)).val) ∧
      (∃ l : (ext.mesh.V → ℝ) →ₗ[ℝ] (b.mesh.V → ℝ),
        ∀ x, l (ext.mesh.h.symm x).val = (b.mesh.h.symm (h.u x)).val) := by
  obtain ⟨M,_,sm,mark,_⟩ := pv
  let a : MarkedBase B S V := ⟨M,sm,mark⟩
  obtain ⟨ext,l,el⟩ := p.restrictBase da cl a
  obtain ⟨b,r,er⟩ := h.transport da full ext
  exact ⟨ext,a,b,⟨l,el⟩,r,er⟩
omit [T2Space X] [CompactSpace X] in
theorem rimlessOutside (F : T.Enlargement) (dim : k = 0 ∨ q = 0) (x : T.N.X) :
    x ∈ F.outside ↔ x ∉ ⋃ i, range (T.foot i) := by
  constructor
  · intro hx h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hx (mem_iUnion.mpr ⟨i,Widen.foot_inside F i hi⟩)
  intro hx h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  rcases interior_subset hi with foot|⟨z,_⟩
  · exact hx (mem_iUnion.mpr ⟨i,foot⟩)
  have none (y : HandleData.Sphere 0) : False := by
    have h := y.property
    rw [Subsingleton.elim y.val 0,norm_zero] at h
    exact zero_ne_one h
  rcases dim with rfl|rfl
  · exact none z.1.1
  exact none z.1.2

omit [T2Space X] [CompactSpace X] in
theorem highTime {z} (h : T.cyl z ∈ T.high) : z.2 = 1 := by
  rcases h with ⟨w,hw,e⟩|hz
  · exact (congrArg Prod.snd (T.cylinder.injective e.symm)).trans hw.1
  obtain ⟨i,y,_,e⟩ := mem_iUnion.mp hz
  obtain ⟨w,p,_⟩ := (T.glue i z y).mp e.symm
  exact congrArg Prod.snd p

omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.atBase (p : EndAgreement (exteriorProduct F₁) V)
    {t : I} (time : ∀ z, T.cyl z ∈ V.base → z.2 = t) (x : ↥F₁.outside) :
    (p.u (floorCoord F₁ x)).val = T.cyl (x.val,t) := by
  have e := (V.zero (p.u (floorCoord F₁ x))).symm.trans
    ((p.agree _ _).trans (exterior_at F₁ x _))
  have h : p.time 0 = t := time (x.val,p.time 0) (e ▸ (p.u (floorCoord F₁ x)).property)
  rwa [h] at e

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

omit [CompactSpace X] in
theorem EndAgreement.clopen (p : EndAgreement (exteriorProduct F₁) V)
    (dim : k = 0 ∨ q = 0) (inc : range V.map ⊆ T.region)
    {t : I} (time : ∀ z, T.cyl z ∈ V.base → z.2 = t) : IsClopen (range p.u) := by
  let : CompactSpace T.N.X := T.compact
  let feet := ⋃ i, range (T.foot i)
  have cf : IsCompact feet := isCompact_iUnion fun i =>
    isCompact_range (T.framed i).1.continuous
  let Z := T.cyl '' (feet ×ˢ (univ : Set I)) ∪ ⋃ i, range (T.disk i)
  have cz : IsClosed Z := ((cf.prod isCompact_univ).image T.cylinder.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_range (T.disks i).continuous).isClosed)
  have eq : range p.u = Subtype.val ⁻¹' Zᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨w,rfl⟩ := (floorCoord F₁).surjective x
      change (p.u (floorCoord F₁ w)).val ∉ Z
      rw [p.atBase time]
      have away := (rimlessOutside F₁ dim w.val).mp w.property
      rintro (⟨z,hz,e⟩|h)
      · have hz1 : z.1 = w.val := congrArg Prod.fst (T.cylinder.injective e)
        exact away (hz1 ▸ hz.1)
      obtain ⟨i,v,e⟩ := mem_iUnion.mp h
      obtain ⟨u,hu,_⟩ := (T.glue i (w.val,t) v).mp e.symm
      exact away (mem_iUnion.mpr ⟨i,u,(congrArg Prod.fst hu).symm⟩)
    intro h
    obtain ⟨z,e⟩ := (inc ⟨(y,0),V.zero y⟩).resolve_right (fun he => h (Or.inr he))
    have away : z.1 ∉ feet := fun m => h (Or.inl ⟨z,⟨m,mem_univ _⟩,e⟩)
    have ht := time z (e.symm ▸ y.property)
    refine ⟨floorCoord F₁ ⟨z.1,(rimlessOutside F₁ dim _).mpr away⟩,Subtype.ext ?_⟩
    rw [p.atBase time,← ht]
    exact e
  have co : IsCompact F₁.outside := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl.isCompact
  let : CompactSpace ↥F₁.outside := isCompact_iff_compactSpace.mp co
  let : CompactSpace ↥(exteriorProduct F₁).base := (floorCoord F₁).compactSpace
  exact ⟨(isCompact_range p.emb.continuous).isClosed,by rw [eq]; exact cz.isOpen_compl.preimage continuous_subtype_val⟩

omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.fullLow (p : EndAgreement (exteriorProduct F₁) V)
    (lo : V.base = T.low) (hk : k = 0) : Function.Surjective p.u := by
  have time (z) (hz : T.cyl z ∈ V.base) : z.2 = 0 := by
    obtain ⟨x,e⟩ := lo.subset hz
    exact congrArg Prod.snd (T.cylinder.injective e.symm)
  intro y
  obtain ⟨x,e⟩ := lo.subset y.property
  have out : x ∈ F₁.outside := by
    apply (rimlessOutside F₁ (Or.inl hk) x).mpr
    intro h
    obtain ⟨i,z,_⟩ := mem_iUnion.mp h
    subst k
    have bad := z.1.property
    rw [Subsingleton.elim z.1.val 0,norm_zero] at bad
    exact zero_ne_one bad
  exact ⟨floorCoord F₁ ⟨x,out⟩,Subtype.ext ((p.atBase time _).trans e)⟩

omit [T2Space X] [CompactSpace X] in
theorem EndAgreement.fullHigh (p : EndAgreement (exteriorProduct F₁) V)
    (hi : V.base = T.high) (hq : q = 0) : Function.Surjective p.u := by
  subst q
  have time (z) (hz : T.cyl z ∈ V.base) : z.2 = 1 := highTime (hi.subset hz)
  intro y
  rcases hi.subset y.property with ⟨⟨x,t⟩,⟨ht,hx⟩,e⟩|h
  · change t = 1 at ht
    subst t
    have out : x ∈ F₁.outside := by
      apply (rimlessOutside F₁ (Or.inr rfl) x).mpr
      intro h
      obtain ⟨i,z,ez⟩ := mem_iUnion.mp h
      apply hx
      exact mem_iUnion.mpr ⟨i,z,show ‖z.2.val‖ < 1 by
        rw [Subsingleton.elim z.2.val 0,norm_zero]; exact zero_lt_one,ez⟩
    exact ⟨floorCoord F₁ ⟨x,out⟩,Subtype.ext ((p.atBase time _).trans e)⟩
  obtain ⟨i,z,hz,_⟩ := mem_iUnion.mp h
  change ‖z.2.val‖ = 1 at hz
  rw [Subsingleton.elim z.2.val 0,norm_zero] at hz
  exact (zero_ne_one hz).elim

omit [T2Space X] [CompactSpace X] in
theorem MarkedBase.compact (a : MarkedBase B S R) : IsCompact R.base := by
  let : CompactSpace ↥(realization a.mesh.K) := isCompact_iff_compactSpace.mp
    (compact_real a.mesh.finite)
  exact isCompact_iff_compactSpace.mpr a.mesh.h.compactSpace

theorem productsOfAgreement {W : CornerManifold (d+1) X}
    (da : Describes (tests B) B) (F E : T.Enlargement)
    {L U : ProductRegion X} (lo : IsEnd B S T.low T.region L)
    (hi : IsEnd B S T.high T.region U)
    (p : EndAgreement (exteriorProduct F) L) (q' : EndAgreement (exteriorProduct F) U)
    (ext : MarkedBase B S (exteriorProduct F)) (a : MarkedBase B S L) (b : MarkedBase B S U)
    (wall : ext.mesh.carries {x | x.val ∈ (exteriorProduct E).base})
    (left : ∀ s ∈ ext.mesh.K.faces, ∃ l : (ext.mesh.V → ℝ) →ᵃ[ℝ] (a.mesh.V → ℝ),
      ∀ z, (ext.mesh.h.symm z).val ∈ faceSet s →
        l (ext.mesh.h.symm z).val = (a.mesh.h.symm (p.u z)).val)
    (right : ∀ s ∈ ext.mesh.K.faces, ∃ l : (ext.mesh.V → ℝ) →ᵃ[ℝ] (b.mesh.V → ℝ),
      ∀ z, (ext.mesh.h.symm z).val ∈ faceSet s →
        l (ext.mesh.h.symm z).val = (b.mesh.h.symm (q'.u z)).val)
    (paths : ∀ {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1),
      Disjoint (range (shortened L hr).map) (range (shortened U hs).map) →
      LocalPaths (windows (onSet (cornerAtlas W) T.region))
        (Subtype.val ⁻¹' (F.exterior ∪ range (shortened L hr).map ∪
          range (shortened U hs).map))) :
    Nonempty (WidePanels W T F E) := by
  have sep : Disjoint L.base U.base := by rw [lo.1,hi.1]; exact trace_separated T
  obtain ⟨O,P,op,pp,so,sp,dis⟩ := normal_separation a.compact.isClosed b.compact.isClosed sep
  obtain ⟨r,hr,lr,rl⟩ := p.shorten ext.compact a.compact op so
  obtain ⟨s,hs,us,ru⟩ := q'.shorten ext.compact b.compact pp sp
  exact threeProducts da F E (shortEnd lo hr) (shortEnd hi hs) (dis.mono lr us)
    ext ⟨a.mesh,a.regular,a.side⟩ ⟨b.mesh,b.regular,b.side⟩ wall
    (rl _ _ left) (ru _ _ right) (paths hr hs (dis.mono lr us))

/-- For separate balls and whole-component attachments the only remaining
local condition is metric control in charts of the union. -/
theorem rimlessProducts {W : CornerManifold (d+1) X}
    (da : Describes (tests B) B) (C : AttachmentCharts T) (F E : T.Enlargement)
    (dim : k = 0 ∨ q = 0)
    (paths : ∀ {r s : ℝ} (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1),
      Disjoint (range (shortened C.start hr).map) (range (shortened C.finish hs).map) →
      LocalPaths (windows (onSet (cornerAtlas W) T.region))
        (Subtype.val ⁻¹' (F.exterior ∪ range (shortened C.start hr).map ∪
          range (shortened C.finish hs).map))) :
    Nonempty (WidePanels W T F E) := by
  obtain ⟨⟨p⟩,⟨h⟩⟩ := rimlessAgreements C F dim
  have wall (ext : MarkedBase B S (exteriorProduct F)) :
      ext.mesh.carries {x | x.val ∈ (exteriorProduct E).base} := by
    have eq : {x : ↥(exteriorProduct F).base | x.val ∈ (exteriorProduct E).base} = univ := by
      apply eq_univ_of_forall
      rintro ⟨_,x,rfl⟩
      exact ⟨⟨x.val,(rimlessOutside E dim _).mpr ((rimlessOutside F dim _).mp x.property)⟩,rfl⟩
    rw [eq]
    exact ⟨isClosed_univ,ext.mesh.K,Subset.rfl,fun x => iff_of_true x.property (mem_univ _)⟩
  obtain ⟨lo,hi⟩ := end_panels da C
  rcases dim with hk|hq
  · have cl := h.clopen (Or.inl hk) C.top.2.2.1 (t := 1)
      (fun _ hz => highTime (C.top.1.subset hz))
    obtain ⟨ext,b,a,⟨r,er⟩,l,el⟩ := h.pairBases p da cl (p.fullLow C.bottom.1 hk) hi
    exact productsOfAgreement da F E C.bottom C.top p h ext a b (wall ext)
      (fun _ _ => ⟨l.toAffineMap,fun x _ => el x⟩)
      (fun _ _ => ⟨r.toAffineMap,fun x _ => er x⟩) paths
  have cl := p.clopen (Or.inr hq) C.bottom.2.2.1 (t := 0) (by
    intro z hz
    obtain ⟨x,e⟩ := C.bottom.1.subset hz
    exact congrArg Prod.snd (T.cylinder.injective e.symm))
  obtain ⟨ext,a,b,⟨l,el⟩,r,er⟩ := p.pairBases h da cl (h.fullHigh C.top.1 hq) lo
  exact productsOfAgreement da F E C.bottom C.top p h ext a b (wall ext)
    (fun _ _ => ⟨l.toAffineMap,fun x _ => el x⟩)
    (fun _ _ => ⟨r.toAffineMap,fun x _ => er x⟩) paths

end Rectangles

section Inward
open Metric
variable {P Q : Set E} {x v : E}

/-- A common open cone of displacements preserves membership locally. -/
def Inward (P : Set E) (x v : E) : Prop :=
  ∀ᶠ p : (E × E) × E in 𝓝 ((x,x),v), ∀ t : ℝ, 0 ≤ t →
    p.1.2 - p.1.1 = t • p.2 → p.1.1 ∈ P → p.1.2 ∈ P

omit [FiniteDimensional ℝ E] in
theorem Inward.inter (h : Inward P x v) (k : Inward Q x v) :
    Inward (P ∩ Q) x v := by
  filter_upwards [h,k] with p a b t ht e m using ⟨a t ht e m.1,b t ht e m.2⟩

omit [FiniteDimensional ℝ E] in
theorem Inward.union (h : Inward P x v) (k : Inward Q x v) :
    Inward (P ∪ Q) x v := by
  filter_upwards [h,k] with p a b t ht e m using m.imp (a t ht e) (b t ht e)

omit [FiniteDimensional ℝ E] in
theorem Inward.congr (h : Inward P x v) (e : P =ᶠ[𝓝 x] Q) : Inward Q x v := by
  filter_upwards [h,(continuousAt_fst.comp continuousAt_fst).eventually e,
    (continuousAt_snd.comp continuousAt_fst).eventually e] with p a b c t ht eq m
  exact c.mp (a t ht eq (b.mpr m))

omit [FiniteDimensional ℝ E] in
theorem inwardNonneg {f : E → ℝ} {L : E →L[ℝ] ℝ}
    (df : HasStrictFDerivAt f L x) (pos : 0 < L v) : Inward {y | 0 ≤ f y} x v := by
  let c := L v / (‖v‖ + 1)
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨U,hu,ap⟩ := df.approximates_deriv_on_nhds (c := ⟨c,cp.le⟩) (Or.inr cp)
  have ev : ∀ᶠ u in 𝓝 v, c * ‖u‖ < L u := by
    apply (continuous_const.mul continuous_norm).continuousAt.eventually_lt L.continuous.continuousAt
    have he : c * (‖v‖ + 1) = L v := div_mul_cancel₀ _ (by positivity)
    change c * ‖v‖ < L v
    linarith
  filter_upwards [(continuousAt_fst.comp continuousAt_fst).preimage_mem_nhds hu,
    (continuousAt_snd.comp continuousAt_fst).preimage_mem_nhds hu,
    continuousAt_snd.eventually ev] with p a b d t ht e m
  have r := ap _ b _ a
  change ‖f p.1.2 - f p.1.1 - L (p.1.2 - p.1.1)‖ ≤ c * ‖p.1.2 - p.1.1‖ at r
  rw [e,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg ht,Real.norm_eq_abs,abs_le] at r
  change 0 ≤ f p.1.1 at m
  change 0 ≤ f p.1.2
  linarith [mul_le_mul_of_nonneg_left d.le ht]

omit [FiniteDimensional ℝ E] in
theorem Inward.paths (h : Inward P x v) : PathsNear P x := by
  intro U hu
  unfold Inward at h
  rw [nhds_prod_eq] at h
  obtain ⟨B,b,D,d,step⟩ := mem_prod_iff.mp h
  rw [nhds_prod_eq] at b
  obtain ⟨M,m,N,n,inc⟩ := mem_prod_iff.mp b
  obtain ⟨ε,he,dir⟩ := Metric.mem_nhds_iff.mp d
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp (inter_mem hu (inter_mem m n))
  have line (y w : E) (hy : y ∈ P ∩ ball x r) (hw : w ∈ ball x r)
      (t : ℝ) (ht : 0 ≤ t) (u : E) (du : u ∈ D) (e : w-y = t • u) :
      segment ℝ y w ⊆ P ∩ U := by
    intro z hz
    have hz' := small ((convex_ball x r).segment_subset hy.2 hw hz)
    refine ⟨?_,hz'.1⟩
    rw [segment_eq_image'] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    exact step (show ((y,y + a • (w-y)),u) ∈ B ×ˢ D from
      ⟨inc ⟨(small hy.2).2.1,hz'.2.2⟩,du⟩) (a*t) (mul_nonneg ha.1 ht)
      (by simp [e,mul_smul]) hy.1
  let c := (ε/2)⁻¹
  have cp : 0 < c := by unfold c; positivity
  let mid := fun p : E × E => p.1 + (c * dist p.1 p.2) • v
  have co : Continuous mid := by unfold mid; fun_prop
  have nb : ∀ᶠ p in 𝓝 (x,x), mid p ∈ ball x r :=
    co.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [mid,hr]))
  rw [nhds_prod_eq] at nb
  obtain ⟨A,ha,C,hc,hit⟩ := mem_prod_iff.mp nb
  refine ⟨ball x r ∩ (A ∩ C),inter_mem (ball_mem_nhds _ hr) (inter_mem ha hc),
    1 + 2*c*‖v‖,by positivity,?_⟩
  rintro y ⟨py,byr,ay,_⟩ z ⟨pz,bzr,_,cz⟩
  by_cases eq : y = z
  · subst z
    exact ⟨y,by simpa using And.intro py (small byr).1,by simpa using And.intro py (small byr).1,
      by simp⟩
  let t := c * dist y z
  have tp := mul_pos cp (dist_pos.mpr eq)
  let w := mid (y,z)
  have hw : w ∈ ball x r := hit (show (y,z) ∈ A ×ˢ C from ⟨ay,cz⟩)
  have wy : w-y = t • v := add_sub_cancel_left _ _
  let u := v + t⁻¹ • (y-z)
  have du : u ∈ D := by
    apply dir
    rw [mem_ball,dist_eq_norm]
    dsimp [u]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_pos.mpr tp).le,
      ← dist_eq_norm,← div_eq_inv_mul,div_lt_iff₀ tp]
    have e : ε*c = 2 := by unfold c; field_simp
    change dist y z < ε*(c*dist y z)
    rw [← mul_assoc,e]
    linarith [dist_pos.mpr eq]
  have wz : w-z = t • u := by
    unfold u
    rw [smul_add,smul_inv_smul₀ tp.ne',← wy]
    abel
  refine ⟨w,line y w ⟨py,byr⟩ hw t tp.le v (mem_of_mem_nhds d) wy,
    line z w ⟨pz,bzr⟩ hw t tp.le u du wz,?_⟩
  have distw : dist y w = c * dist y z * ‖v‖ := by
    rw [dist_comm,dist_eq_norm w y,wy,norm_smul,Real.norm_of_nonneg tp.le]
  linarith [dist_triangle z y w,dist_comm z y]

omit [FiniteDimensional ℝ E] in
theorem inwardUniv (x v : E) : Inward univ x v :=
  Eventually.of_forall fun _ _ _ _ _ => mem_univ _

omit [FiniteDimensional ℝ E] in
theorem inwardFinite {ι : Type} {D : Set ι} (fin : D.Finite) {A : ι → Set E}
    (h : ∀ i ∈ D, Inward (A i) x v) : Inward (⋂ i ∈ D, A i) x v := by
  have near := fin.eventually_all.mpr h
  filter_upwards [near] with p hp t ht e m
  exact mem_iInter₂.mpr fun i hi => hp i hi t ht e (mem_iInter₂.mp m i hi)

omit [FiniteDimensional ℝ E] in
/-- A union of two corners described by smooth inequalities in one ambient
chart. The same direction must increase all active defining functions. -/
theorem cornerUnionPaths {ι : Type} {D H : Set ι} (fin : (D ∪ H).Finite)
    {f : ι → E → ℝ} {L : ι → E →L[ℝ] ℝ}
    (df : ∀ i ∈ D ∪ H, HasStrictFDerivAt (f i) (L i) x)
    (pos : ∀ i ∈ D ∪ H, f i x = 0 → 0 < L i v)
    (eq : P =ᶠ[𝓝 x] ((⋂ i ∈ D, {y | 0 ≤ f i y}) ∪ (⋂ i ∈ H, {y | 0 ≤ f i y}))) :
    PathsNear P x := by
  have one (i) (hi : i ∈ D ∪ H) : Inward {y | 0 ≤ f i y} x v := by
    rcases lt_trichotomy (f i x) 0 with neg|zero|plus
    · filter_upwards [(continuousAt_fst.comp continuousAt_fst).eventually
        ((df i hi).continuousAt.eventually (gt_mem_nhds neg))] with p hp t ht e m
      exact (hp.not_ge m).elim
    · exact inwardNonneg (df i hi) (pos i hi zero)
    filter_upwards [(continuousAt_snd.comp continuousAt_fst).eventually
      ((df i hi).continuousAt.eventually (lt_mem_nhds plus))] with p hp t ht e m
    exact hp.le
  apply Inward.paths (v := v)
  apply Inward.congr _ eq.symm
  exact (inwardFinite (fin.subset subset_union_left) (fun i hi => one i (Or.inl hi))).union
    (inwardFinite (fin.subset subset_union_right) (fun i hi => one i (Or.inr hi)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Inward.preimage {f : E → F} {L : E →L[ℝ] F} {S : Set F}
    (h : Inward S (f x) (L v)) (df : HasStrictFDerivAt f L x) :
    Inward (f ⁻¹' S) x v := by
  unfold Inward at h
  rw [nhds_prod_eq] at h
  obtain ⟨U,hu,D,hd,step⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hd
  let c := r / (‖v‖ + 1)
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨W,hw,ap⟩ := df.approximates_deriv_on_nhds (c := ⟨c,cp.le⟩) (Or.inr cp)
  have near : ∀ᶠ u in 𝓝 v, c * ‖u‖ + dist (L u) (L v) < r := by
    have co : Continuous (fun u => c * ‖u‖ + dist (L u) (L v)) := by fun_prop
    apply co.continuousAt.eventually (gt_mem_nhds _)
    change c * ‖v‖ + dist (L v) (L v) < r
    rw [dist_self]
    have e : c * (‖v‖ + 1) = r := div_mul_cancel₀ _ (by positivity)
    linarith
  have co : ContinuousAt (fun p : (E × E) × E => (f p.1.1,f p.1.2)) ((x,x),v) :=
    (df.continuousAt.comp (continuousAt_fst.comp continuousAt_fst)).prodMk_nhds
      (df.continuousAt.comp (continuousAt_snd.comp continuousAt_fst))
  filter_upwards [co.preimage_mem_nhds hu,(continuousAt_fst.comp continuousAt_fst).preimage_mem_nhds hw,
    (continuousAt_snd.comp continuousAt_fst).preimage_mem_nhds hw,
    continuousAt_snd.eventually near] with p pu a b d t ht e m
  rcases ht.eq_or_lt with ht|ht
  · rw [← ht,zero_smul,sub_eq_zero] at e
    rwa [e]
  let u := t⁻¹ • (f p.1.2 - f p.1.1)
  have bound : dist u (L p.2) ≤ c * ‖p.2‖ := by
    have g := ap _ b _ a
    change ‖f p.1.2 - f p.1.1 - L (p.1.2 - p.1.1)‖ ≤ c * ‖p.1.2 - p.1.1‖ at g
    rw [e,map_smul,norm_smul,Real.norm_of_nonneg ht.le] at g
    rw [dist_eq_norm,show u - L p.2 = t⁻¹ • (f p.1.2 - f p.1.1 - t • L p.2) by
      rw [smul_sub,inv_smul_smul₀ ht.ne'],norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,
      ← div_eq_inv_mul,div_le_iff₀ ht]
    linarith
  have du : u ∈ D := ball (mem_ball.mpr ((dist_triangle u (L p.2) (L v)).trans_lt
    ((add_le_add_left bound _).trans_lt d)))
  exact step (show ((f p.1.1,f p.1.2),u) ∈ U ×ˢ D from ⟨pu,du⟩) t ht.le
    (smul_inv_smul₀ ht.ne' _).symm m

omit [FiniteDimensional ℝ F] in
theorem Inward.image {f : E → F} {L : E ≃L[ℝ] F} (h : Inward P x v) (m : x ∈ P)
    (df : HasStrictFDerivAt f (L : E →L[ℝ] F) x) (emb : IsEmbedding (P.domRestrict f)) :
    Inward (f '' P) (f x) (L v) := by
  let g := df.localInverse f L x
  have inv : Inward (g ⁻¹' P) (f x) (L v) := by
    apply Inward.preimage _ df.to_localInverse
    simpa using h
  have le : ∀ᶠ z : ↥P in 𝓝 (⟨x,m⟩ : ↥P), g (f z.val) = z.val :=
    (show Tendsto (Subtype.val : ↥P → E) (𝓝 ⟨x,m⟩) (𝓝 x) from continuous_subtype_val.continuousAt).eventually df.eventually_left_inverse
  have im := emb.isInducing.image_mem_nhdsWithin le
  rw [show range (P.domRestrict f) = f '' P from range_domRestrict f P] at im
  change _ ∈ 𝓝[f '' P] (f x) at im
  apply inv.congr
  filter_upwards [eventually_nhdsWithin_iff.mp (show ∀ᶠ y in 𝓝[f '' P] (f x), _ from im),
    df.eventually_right_inverse] with y hy ey
  apply propext
  constructor
  · intro my
    exact ⟨g y,my,ey⟩
  intro my
  obtain ⟨z,hz,rfl⟩ := hy my
  change g (f z.val) ∈ P
  change g (f z.val) = z.val at hz
  rw [hz]; exact z.property

omit [FiniteDimensional ℝ E] in
theorem inwardNeighborhood (v : E) (h : P ∈ 𝓝 x) : Inward P x v := by
  filter_upwards [(continuousAt_snd.comp continuousAt_fst).preimage_mem_nhds h]
    with p m t ht e a using m

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Inward.prod {S : Set F} {y w : F} (h : Inward P x v) (k : Inward S y w) :
    Inward (P ×ˢ S) (x,y) (v,w) := by
  exact (h.preimage (x := (x,y)) (v := (v,w)) (ContinuousLinearMap.fst ℝ E F).hasStrictFDerivAt).inter
    (k.preimage (x := (x,y)) (v := (v,w)) (ContinuousLinearMap.snd ℝ E F).hasStrictFDerivAt)

theorem inwardInterval {a b : ℝ} (lt : a < b) (t : ℝ) :
    ∃ v, Inward (Icc a b) t v := by
  let v : ℝ := if t = b then -1 else 1
  have lo : Inward {s : ℝ | 0 ≤ s-a} t v := by
    by_cases h : t = a
    · apply inwardNonneg ((hasStrictFDerivAt_id (𝕜 := ℝ) t).sub_const a)
      change 0 < v
      simp [v,h,lt.ne]
    by_cases e : a < t
    · exact inwardNeighborhood _ (by
        filter_upwards [lt_mem_nhds e] with y hy using sub_nonneg.mpr hy.le)
    have neg := lt_of_le_of_ne (not_lt.mp e) h
    filter_upwards [(continuousAt_fst.comp continuousAt_fst).eventually (gt_mem_nhds neg)]
      with p hp r hr eq m
    exact (hp.not_ge (sub_nonneg.mp m)).elim
  have hi : Inward {s : ℝ | 0 ≤ b-s} t v := by
    by_cases h : t = b
    · apply inwardNonneg ((hasStrictFDerivAt_id (𝕜 := ℝ) t).const_sub b)
      change 0 < -v
      simp [v,h]
    by_cases e : t < b
    · exact inwardNeighborhood _ (by
        filter_upwards [gt_mem_nhds e] with y hy using sub_nonneg.mpr hy.le)
    have pos := lt_of_le_of_ne (not_lt.mp e) (Ne.symm h)
    filter_upwards [(continuousAt_fst.comp continuousAt_fst).eventually (lt_mem_nhds pos)]
      with p hp r hr eq m
    exact (hp.not_ge (sub_nonneg.mp m)).elim
  exact ⟨v,(lo.inter hi).congr (Eventually.of_forall fun y => propext
    (show 0 ≤ y-a ∧ 0 ≤ b-y ↔ a ≤ y ∧ y ≤ b by simp))⟩

theorem inwardOrthant {n : ℕ} (k : Fin (n+1)) (x : Euclidean n) :
    ∃ v, Inward (orthantSet n k) x v := by
  let v : Euclidean n := fun _ => 1
  let s := {i : Fin n | i.val < k.val}
  have eq : orthantSet n k = ⋂ i ∈ s, {y : Euclidean n | 0 ≤ y i} := by
    ext y
    rw [mem_iInter₂]; rfl
  rw [eq]
  refine ⟨v,inwardFinite (Set.toFinite s) ?_⟩
  intro i hi
  let L : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact inwardNonneg (L := L) (f := L) L.hasStrictFDerivAt (show (0:ℝ) < 1 from zero_lt_one)

end Inward

section AssemblyFromProducts
variable {d : ℕ} {B : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}

/-- Assemble all traces from aligned collars, marked bases and local path bounds.
The panel reduction handles vacant traces separately. -/
theorem traceMeshesFromProducts (da : Describes (tests B) B) (D : Schedule B L U S c)
    (smooth : SmoothSchedule D)
    (build : ∀ (W : CornerManifold (d+1) X),
      (∀ n (s : Set (Euclidean n)) f x, tests B s f x ↔ tests (cornerAtlas W) s f x) →
      (∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
        modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) →
      ∀ i : Fin (d+2), c i.val ≠ 0 → ∀ C : AttachmentCharts (D.trace i),
        JointCut B S (D.trace i).low (range (Before D.initial D.after i).map) (D.trace i).region →
        JointCut B S (D.trace i).high (D.trace i).region (range (D.after i).map) →
        ∃ J : TraceCollars C, Nonempty (TraceBases J) ∧ TracePaths W J) :
    ∀ i : Fin (d+2), ∃ P : Piece X, TraceMesh B S (D.trace i) P := by
  apply traceMeshesOfPanels da D smooth
  intro W plots depth i pos C low high
  obtain ⟨J, ⟨M⟩, paths⟩ := build W plots depth i pos C low high
  obtain ⟨panels⟩ := productsOfAgreement (W := W) da J.F J.E J.lo J.hi J.p J.h
    M.ext M.a M.b M.wall M.left M.right paths
  exact panels.protect J.sub

end AssemblyFromProducts
end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing

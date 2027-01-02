import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_A4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_A5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_2

noncomputable section
open scoped ContDiff
open Classical Filter Topology Set SmoothManifolds.ModelData IndexGeometry.GEO12
namespace IndexGeometry.TOP08.Triangulations
open Structures Refinement PolyMetric Comparison Admissibility Links
set_option maxHeartbeats 1500000

theorem comparison : Specs.IndexGeometry.TOP08.Triangulations.comparison :=
  commonChartComparison

theorem uniqueness : Specs.IndexGeometry.TOP08.Triangulations.uniqueness := by
  intro M hm V W K L f g hf hg
  obtain ⟨h,_⟩ := commonChartComparison V W K L hf.1 hg.1 M hm.1 f g hf.2 hg.2
    ∅ ∅ isClosed_empty (empty_subset _) (empty_agreement f g) univ isOpen_univ (fun _ => trivial)
  exact ⟨h⟩

variable {M : Manifold} {V : Type} {K : Structures.Complex V} {v : V}

lemma sphere_of_pieces {n : ℕ} (hv : {v} ∈ K.faces) (c : CoordChart K n)
    (hc : vertex K v hv ∈ c.source) {Q : Set (Euclidean n)}
    (near : Q ∈ 𝓝 (coord c (vertex K v hv))) (sub : Q ⊆ coord c '' c.source)
    {S : Finset V} {u : Euclidean n → (↥S → ℝ)} (pl : Piecewise Q u)
    (eq : ∀ y ∈ Q, pad S (u y) = (back c y).val) :
    Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary n)) := by
  let p := coord c (vertex K v hv)
  have hp : PLOn Q id u :=
    Piecewise.plOn (a := id) (D := Q) (f := u) (by rw [image_id]; exact pl)
  obtain ⟨T,ht,hf,hU⟩ := incidentPieces hp (mem_of_mem_nhds near)
  simp only [image_id] at hf hU
  simp only [id_eq] at hf hU
  rw [nhdsWithin_eq_nhds.mpr near] at hU
  have cb : ContinuousAt (back c) p :=
    (c.continuousAt_symm (c.map_source hc)).comp_of_eq
      (show ContinuousAt (fun y : Euclidean n => (⟨y,Set.mem_univ _⟩ :
        ModelSpace n .euclidean)) p from (continuous_id.subtype_mk _).continuousAt) rfl
  have hs : ∀ᶠ y in 𝓝 p, 0 < (back c y).val v := by
    have e : 0 < (back c p).val v := by simp [p,back_coord c hc]
    exact ((continuous_apply v).continuousAt.comp
      (continuous_subtype_val.continuousAt.comp cb)).eventually (lt_mem_nhds e)
  obtain ⟨r,hr,h⟩ := smallBoundary p (inter_mem hU hs)
  suffices Nonempty (SectionData c hv) from this.some.sphere hc
  refine ⟨r,hr,T,ht,?_,fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩
  intro s hs
  obtain ⟨a,b,A,hA⟩ := hf s hs
  exact ⟨a,b.trans sub,(pad S).toAffineMap.comp A,fun y hy => ((congrArg (pad S) (hA y (b hy) hy)).trans (eq y (b hy))).symm⟩

lemma open_patch {a : Patch M (Euclidean M.dim)} (ha : a ∈ charts M)
    (safe : ∀ y ∈ a.dom, y ∉ M.model.boundary M) :
    IsOpen (a.coord '' a.dom) := by
  obtain ⟨op,c,hc,sub,eq⟩ := ha
  rw [eq,show (fun x => (c x).val) = Subtype.val ∘ c from rfl,image_comp]
  have h := c.isOpen_image_of_subset_source op sub
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hi : (c x).val ∈ interior (modelSet M.dim M.kind) := by
    by_contra hn
    apply safe x hx
    rw [Assembly.boundary_eq]
    exact (SmoothManifolds.intrinsicBoundary_iff_chart M.presentation c
      (M.compatible hc) x (sub hx)).mpr
        ((SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr hn)
  have hh := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin
    (h.mem_nhds (mem_image_of_mem c hx))
  rwa [Subtype.range_val,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at hh

lemma chart_of_patch (g : Triangulation K M)
    (a : Patch M (Euclidean M.dim)) (ha : a ∈ charts M)
    (safe : ∀ y ∈ a.dom, y ∉ M.model.boundary M) :
    ∃ c : CoordChart K M.dim, c.source = g ⁻¹' a.dom ∧ coord c = a.coord ∘ g := by
  have opened := open_patch ha safe
  obtain ⟨op,d,hd,sub,eq⟩ := ha
  have ha' : a ∈ Assembly.charts M := ⟨op,d,M.compatible hd,sub,eq⟩
  let b := (d.extend M.model).symm
  have e (x : M) : d.extend M.model x = a.coord x := by
    rw [eq,OpenPartialHomeomorph.extend_coe,Function.comp_apply,M.inclusion]
  have left (x : M) (hx : x ∈ a.dom) : b (a.coord x) = x := by
    rw [← e]; exact d.extend_left_inv (sub hx)
  let c : CoordChart K M.dim := {
    toFun := fun x => ⟨a.coord (g x),mem_univ _⟩
    invFun := fun y => g.symm (b y.val)
    source := g ⁻¹' a.dom
    target := Subtype.val ⁻¹' (a.coord '' a.dom)
    map_source' := fun x hx => ⟨g x,hx,rfl⟩
    map_target' := by
      rintro y ⟨x,hx,hy⟩
      change g (g.symm (b y.val)) ∈ a.dom
      rwa [← hy,left _ hx,g.apply_symm_apply]
    left_inv' := by
      intro x hx
      exact (congrArg g.symm (left (g x) hx)).trans (g.symm_apply_apply x)
    right_inv' := by
      rintro y ⟨x,hx,hy⟩
      apply Subtype.ext
      change a.coord (g (g.symm (b y.val))) = y.val
      rw [← hy,left _ hx,g.apply_symm_apply]
    open_source := op.preimage g.continuous
    open_target := opened.preimage continuous_subtype_val
    continuousOn_toFun := by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      exact (continuousOn_iff_continuous_domRestrict.mpr
        (Assembly.chart_embed ha').continuous).comp g.continuous.continuousOn (fun _ h => h)
    continuousOn_invFun := by
      have cb : ContinuousOn b (a.coord '' a.dom) := by
        apply (d.continuousOn_extend_symm («I» := M.model)).mono
        rw [d.extend_target_eq_image_source]
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨x,sub hx,e x⟩
      exact g.symm.continuous.comp_continuousOn
        (cb.comp continuous_subtype_val.continuousOn (fun _ h => h)) }
  exact ⟨c,rfl,rfl⟩

lemma vertex_sphere [CompactSpace M] (f : Triangulation K M) (hf : Assembly.RegularTri M K f)
    (hv : {v} ∈ K.faces) (int : f (vertex K v hv) ∉ M.model.boundary M) :
    Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary M.dim)) := by
  let x := vertex K v hv
  have : Nonempty M := ⟨f x⟩
  obtain ⟨S,L,u,a⟩ := encode hf.1 hf.2
  have : TopologicalSpace.MetrizableSpace M := (a.emb.comp f.symm.isEmbedding).metrizableSpace
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨w,hw⟩ := work_at (M.model.isClosed_boundary (M := M) (n := ∞) (by simp)) (f x) int
  obtain ⟨ε,he,small⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw)
  obtain ⟨δ,hd,ctrl⟩ := w.control ε he
  obtain ⟨P,D,j,p,d,old,_⟩ := initial a a (empty_agreement f f)
  obtain ⟨N,_,H,_,_,s,_⟩ := pairInterpolation _ _ _ M _ (chart_family M) w.chart w.mem _
    w.height w.V w.box w.win L L u u a.adm a.adm a.surj a.surj a.bd a.bd P D j p d old δ hd
  have close := (step_route s w.safe he ctrl).2 _ (a.mem x)
  rw [a.eq,dist_comm] at close
  obtain ⟨adm,sur,_⟩ := s.slices 1 (right_mem_Icc.mpr zero_le_one)
  have emb : IsEmbedding ((space L).domRestrict (H 1)) := by rw [← s.sub.1]; exact adm.1
  have onto : Function.Surjective ((space L).domRestrict (H 1)) := by
    intro y
    obtain ⟨z,hz,e⟩ := sur (mem_univ y)
    exact ⟨⟨z,hz⟩,e⟩
  let g := a.homeo.trans (emb.toHomeomorphOfSurjective onto)
  have gx : g x ∈ interior (region w.chart w.box) := small close
  obtain ⟨c,src,ec⟩ := chart_of_patch g w.chart w.mem w.safe
  have hc : x ∈ c.source := src.symm ▸ (show g x ∈ w.chart.dom from (interior_subset gx).1)
  have near : w.box ∈ 𝓝 (coord c x) := by
    let b : Patch M (Euclidean M.dim) := ⟨interior (region w.chart w.box),w.chart.coord⟩
    obtain ⟨_,e,he',se,eq⟩ := w.mem
    have hb : b ∈ charts M :=
      ⟨isOpen_interior,e,he',fun _ h => se (interior_subset h).1,eq⟩
    rw [ec]
    apply mem_of_superset ((open_patch hb (fun y hy => w.safe y (interior_subset hy).1)).mem_nhds (mem_image_of_mem b.coord gx))
    rintro _ ⟨y,hy,rfl⟩
    exact (interior_subset hy).2
  have sub : w.box ⊆ coord c '' c.source := by
    intro y hy
    obtain ⟨z,hz,ez⟩ := w.win.inside hy
    rw [src,ec]
    exact ⟨g.symm z,by simp [hz],by simp [ez]⟩
  refine sphere_of_pieces hv c hc near sub (inverse_pl s.affine s.onto) ?_
  intro y hy
  obtain ⟨z,hz,rfl⟩ := sub hy
  rw [back_coord c hz]
  have dom : g z ∈ w.chart.dom := by rwa [src] at hz
  rw [ec] at hy ⊢
  have t : R S z ∈ tiles L (H 1) w.chart w.box := ⟨a.mem z,dom,hy⟩
  exact (congrArg (pad S) (s.onto.injOn.leftInvOn_invFunOn t)).trans (a.pad_eq z)

theorem closed : Specs.IndexGeometry.TOP08.Triangulations.closed := by
  intro M hm
  obtain ⟨V,K,f,hf⟩ := Assembly.closed M hm
  have : CompactSpace M := hm.1
  exact ⟨V,K,f,hf,fun _ hv => vertex_sphere f hf hv (by rw [hm.2]; simp)⟩

/-- Restrict faces to a closed side of a triangulated separating subspace. -/
def side (K : Structures.Complex V) (A : Set (V → ℝ)) : Structures.Complex V where
  faces := {s ∈ K.faces | faceSet s ⊆ A}
  empty := ⟨K.empty,fun _ h => by simpa using h.2.2⟩
  down := fun h sub => ⟨K.down h.1 sub,(face_mono sub).trans h.2⟩
  finiteStar v := (K.finiteStar v).subset fun _ h => ⟨h.1.1,h.2⟩

lemma side_real {S : Structures.Complex V} {A B : Set (V → ℝ)}
    (ca : IsClosed A) (cb : IsClosed B) (cover : realization K = A ∪ B)
    (seam : A ∩ B = realization S) : realization (side K A) = A := by
  refine Subset.antisymm (iUnion₂_subset fun _ h => h.2) ?_
  intro x hx
  have mx : x ∈ realization K := cover.symm ▸ Or.inl hx
  obtain ⟨s,hs,hx',pos⟩ := support_face (⟨x,mx⟩ : ↥(realization K))
  refine mem_iUnion₂.mpr ⟨s,⟨hs,?_⟩,hx'⟩
  intro y hy
  have sub : segment ℝ x y ⊆ A ∪ B := by
    rw [← cover]
    exact ((convex_face s).segment_subset hx' hy).trans
      (fun _ h => mem_iUnion₂.mpr ⟨s,hs,h⟩)
  by_contra hn
  have by' := (sub (right_mem_segment ℝ x y)).resolve_left hn
  obtain ⟨z,hz,hab⟩ := isPreconnected_closed_iff.mp (convex_segment x y).isPreconnected
    A B ca cb sub ⟨x,left_mem_segment ℝ x y,hx⟩ ⟨y,right_mem_segment ℝ x y,by'⟩
  rw [seam] at hab
  obtain ⟨t,ht,zt⟩ := mem_iUnion₂.mp hab
  obtain ⟨a,b,ha,hb,e,rfl⟩ := hz
  have ap : 0 < a := by
    rcases ha.eq_or_lt with eq|lt
    · subst a
      simp at e
      subst b
      apply False.elim
      apply hn
      have m : (0 : ℝ) • x + (1 : ℝ) • y ∈ realization S := mem_iUnion₂.mpr ⟨t,ht,zt⟩
      rw [← seam] at m
      simpa using m.1
    exact lt
  have st : s ⊆ t := by
    intro i hi
    by_contra ni
    exact (add_pos_of_pos_of_nonneg (mul_pos ap (pos i hi))
      (mul_nonneg hb (hy.1 i))).ne' (zt.2.1 i ni)
  have m : y ∈ realization S := mem_iUnion₂.mpr ⟨s,S.down ht st,hy⟩
  rw [← seam] at m
  exact hn m.1

def traceSide {D : Manifold} (h : Triangulation K D) (i : M → D) :=
  range (fun x => (h.symm (i x)).val)

lemma restrict_side {D : Manifold} (h : Triangulation K D) {i : M → D}
    (hi : IsEmbedding i) {L : Structures.Complex V} (e : realization L = traceSide h i) :
    ∃ g : Triangulation L M, ∀ x : ↥(realization L), (h.symm (i (g x))).val = x.val := by
  have emb := IsEmbedding.subtypeVal.comp (h.symm.isEmbedding.comp hi)
  let u := emb.toHomeomorph.trans (Homeomorph.setCongr e.symm)
  exact ⟨u.symm,fun x => congrArg Subtype.val (u.apply_symm_apply x)⟩

open IndexGeometry.TOP05.CollarSpec SmoothManifolds.CollarData
open Specs.IndexGeometry.TOP08.Triangulations (strip CombinatorialPair)
variable {B D : Manifold} {W : Type} {L : Structures.Complex W}

lemma trace_iff (h : Triangulation L D) (i : M → D) (x : ↥(realization L)) :
    x.val ∈ traceSide h i ↔ h x ∈ range i := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,(h.apply_symm_apply _).symm.trans (congrArg h (Subtype.ext hy))⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,by dsimp only; rw [hy,h.symm_apply_apply]⟩

lemma real_mono {J : Structures.Complex W} (s : J.faces ⊆ L.faces) :
    realization J ⊆ realization L := by
  intro x hx
  obtain ⟨q,hq,m⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨q,s hq,m⟩

lemma restrict_strip [CompactSpace M] (a : Face B M) (b : Triangulation K B) (c : Collar M)
    (i j : M → D) (hi : IsEmbedding i) (hj : IsEmbedding j)
    (cov : range i ∪ range j = univ)
    (meet : ∀ x y, i x = j y ↔ ∃ z, (a.incl z).val = x ∧ (a.incl z).val = y)
    (f : B × ℝ → D)
    (neg : ∀ x t, f (x, -(t : CollarTime).val) = i (atTime c (a.incl x) t))
    (pos : ∀ x t, f (x, (t : CollarTime).val) = j (atTime c (a.incl x) t))
    (h : Triangulation L D) (fin : L.faces.Finite)
    {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (prod : Assembly.ProductStrip b f h r) :
    ∃ (N : Structures.Complex W) (g : Triangulation N M), N.faces ⊆ L.faces ∧
      (∀ x : ↥(realization N), (h.symm (j (g x))).val = x.val) ∧ strip a b c g := by
  obtain ⟨C,S,sc,cl,seam,band,aff⟩ := prod
  let A := traceSide h j
  let E := traceSide h i
  have ca : IsClosed A := (isCompact_range
    (continuous_subtype_val.comp (h.symm.continuous.comp hj.continuous))).isClosed
  have ce : IsClosed E := (isCompact_range
    (continuous_subtype_val.comp (h.symm.continuous.comp hi.continuous))).isClosed
  have cover : realization L = A ∪ E := by
    apply Subset.antisymm
    · intro x hx
      let y : ↥(realization L) := ⟨x,hx⟩
      have m : h y ∈ range i ∪ range j := cov.symm ▸ mem_univ _
      exact m.elim (fun z => Or.inr ((trace_iff h i y).mpr z))
        (fun z => Or.inl ((trace_iff h j y).mpr z))
    exact union_subset (range_subset_iff.mpr fun x => (h.symm (j x)).property)
      (range_subset_iff.mpr fun x => (h.symm (i x)).property)
  have both : A ∩ E = realization S := by
    apply Subset.antisymm
    · intro x hx
      let y : ↥(realization L) := ⟨x,cover.symm ▸ Or.inl hx.1⟩
      obtain ⟨p,hp⟩ := (trace_iff h j y).mp hx.1
      obtain ⟨q,hq⟩ := (trace_iff h i y).mp hx.2
      obtain ⟨z,_,hz⟩ := (meet q p).mp (hq.trans hp.symm)
      apply (seam y).mpr
      refine ⟨z,?_⟩
      change f (z,timeZero.val) = _
      rw [pos]
      exact (congrArg j ((c.zero_section _).trans hz)).trans hp
    intro x hx
    let y : ↥(realization L) := ⟨x,real_mono (sc.trans cl) hx⟩
    obtain ⟨z,hz⟩ := (seam y).mp hx
    have e : f (z,timeZero.val) = h y := hz
    rw [pos] at e
    refine ⟨(trace_iff h j y).mpr ⟨_,e⟩,(trace_iff h i y).mpr ⟨(a.incl z).val,?_⟩⟩
    exact ((meet _ _).mpr ⟨z,rfl,(c.zero_section _).symm⟩).trans e
  let N := side L A
  obtain ⟨g,eg⟩ := restrict_side h hj (L := N) (side_real ca ce cover both)
  have cc := (Assembly.compact_real (fin.subset cl)).isClosed
  have sub : realization C ⊆ A ∪ E := cover ▸ real_mono cl
  have inc : A ∩ E ⊆ realization C := both.symm ▸ real_mono sc
  have eq : realization (side C (A ∩ realization C)) = A ∩ realization C :=
    side_real (ca.inter cc) (ce.inter cc) (by grind) (S := S) (by grind)
  refine ⟨N,g,fun _ m => m.1,eg,r,hr,side C (A ∩ realization C),
    fun _ m => ⟨cl m.1,fun _ z => (m.2 z).1⟩,?_,?_⟩
  · intro x
    rw [eq,← eg x]
    constructor
    · intro hx
      obtain ⟨⟨z,t⟩,⟨_,ht⟩,et⟩ := (band _).mp hx.2
      rw [h.apply_symm_apply] at et
      change t ∈ Icc (-r) r at ht
      by_cases ht' : 0 ≤ t
      · let u : CollarTime := ⟨t,ht',ht.2.trans_lt hr.2⟩
        exact ⟨z,u,ht.2,hj.injective (et.symm.trans (pos z u))⟩
      let u : CollarTime := ⟨-t,by constructor <;> linarith [ht.1,hr.2]⟩
      have en := neg z u
      simp only [u,neg_neg] at en
      obtain ⟨w,_,hw⟩ := (meet _ _).mp (en.symm.trans et)
      exact ⟨w,timeZero,hr.1.le,hw.symm.trans (c.zero_section _).symm⟩
    · rintro ⟨z,t,ht,e⟩
      refine ⟨mem_range_self (g x),(band _).mpr ⟨(z,t.val),⟨trivial,?_,ht⟩,?_⟩⟩
      · exact (neg_nonpos.mpr hr.1.le).trans t.property.1
      rw [pos,h.apply_symm_apply,e]
  intro s hs
  obtain ⟨q,hq,p,ep⟩ := aff s hs.1
  refine ⟨q,hq,p,?_⟩
  intro x hx
  obtain ⟨y,hy,ey,et,e⟩ := ep (h.symm (j (g x))) (by rwa [eg])
  rw [h.apply_symm_apply,eg] at e
  rw [eg] at ey et
  let t := (p x.val).2
  have nn : 0 ≤ t := by
    by_contra hn
    let u : CollarTime := ⟨-t,by change t ∈ Icc (-r) r at et; constructor <;> linarith [et.1,hr.2]⟩
    have en := neg (b y) u
    simp only [u,neg_neg] at en
    obtain ⟨z,hz,_⟩ := (meet _ _).mp (en.symm.trans e.symm)
    have same : (a.incl z,timeZero) = (a.incl (b y),u) :=
      c.toHomeomorph.injective (Subtype.ext ((c.zero_section _).trans hz))
    have zt : 0 = -t := congrArg (fun p : ↥(IndexGeometry.TOP05.CollarSpec.Boundary M) × CollarTime =>
      p.2.val) same
    linarith
  let u : CollarTime := ⟨t,nn,et.2.trans_lt hr.2⟩
  exact ⟨y,hy,u,et.2,Prod.ext ey rfl,hj.injective (e.trans (pos _ u))⟩

/-- Topological restriction, retaining the regular triangulation of the
double and the smooth embedding for the differential check. -/
theorem relative_topological (M : Manifold) [CompactSpace M] (B : Manifold)
    (hb : Closed B) (a : Face B M) (sur : Function.Surjective a.incl)
    (b : Triangulation K B) (reg : Assembly.RegularTri B K b) (c : Collar M) :
    ∃ (W : Type) (N : Structures.Complex W) (g : Triangulation N M),
      N.faces.Finite ∧ strip a b c g ∧
      (∃ S : Structures.Complex W, S.faces ⊆ N.faces ∧
        ∀ x : ↥(realization N), x.val ∈ realization S ↔ g x ∈ M.model.boundary M) ∧
      ∃ (D : Manifold) (j : M → D) (L : Structures.Complex W) (h : Triangulation L D),
        Closed D ∧ D.dim = M.dim ∧ Embedding M D j ∧ Assembly.RegularTri D L h ∧
        N.faces ⊆ L.faces ∧ ∀ x : ↥(realization N), (h.symm (j (g x))).val = x.val := by
  obtain ⟨D,i,j,hd,dim,ei,ej,cov,meet,f,neg,pos,_,_,_,W,L,h,rh,r,hr,prod⟩ :=
    Assembly.double M B hb a sur V K b reg c
  obtain ⟨N,g,sub,eg,st⟩ := restrict_strip a b c i j ei.2 ej.2 cov meet f neg pos h rh.1 hr prod
  exact ⟨W,N,g,rh.1.subset sub,st,boundary_complex g,D,j,L,h,hd,dim,ej,rh,sub,eg⟩

lemma vertex_in_subcomplex {S : Structures.Complex V} (hv : {v} ∈ K.faces) :
    (vertex K v hv).val ∈ realization S ↔ {v} ∈ S.faces := by
  constructor
  · intro h
    obtain ⟨s,hs,m⟩ := mem_iUnion₂.mp h
    apply S.down hs
    apply Finset.singleton_subset_iff.mpr
    by_contra hn
    simpa [vertex] using m.2.1 v hn
  exact fun h => mem_iUnion₂.mpr ⟨_,h,apex hv (Finset.mem_singleton_self _)⟩

lemma closed_pair (M : Manifold) (hm : Closed M) :
    ∃ (V : Type) (K : Structures.Complex V) (h : Triangulation K M), CombinatorialPair h := by
  obtain ⟨V,K,h,r,sph⟩ := closed M hm
  obtain ⟨S,sub,e⟩ := boundary_complex h
  refine ⟨V,K,h,r,S,sub,e,fun v hv => ⟨fun _ => sph v hv,fun hs => ?_⟩⟩
  have bad := (e _).mp ((vertex_in_subcomplex hv).mpr hs)
  rw [hm.2] at bad
  exact bad.elim

namespace HalfSection
open Specs.IndexGeometry.TOP08.Triangulations (simplex)
variable {n : ℕ} (k : Fin n)

/-- The minimum barycentric coordinate becomes the normal coordinate.
On each cone where a fixed coordinate is minimal this is linear. -/
def least (x : Euclidean n) : ℝ :=
  Finset.univ.inf' ⟨k,Finset.mem_univ k⟩ x

lemma minimum (x : Euclidean n) : ∃ i, least k x = x i ∧ ∀ j, x i ≤ x j := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image x ⟨k,Finset.mem_univ _⟩
  exact ⟨i,le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
    (Finset.le_inf' _ _ hi),fun j => hi j (Finset.mem_univ j)⟩

def ray (x : Euclidean n) : Euclidean n :=
  fun i => if i = k then least k x else x i - x k

def flatten (y : Euclidean n) : Euclidean n := fun i => if i = k then 0 else y i

def restore (y : Euclidean n) : Euclidean n :=
  fun i => flatten k y i - least k (flatten k y) + y k

lemma restore_ray (x : Euclidean n) : restore k (ray k x) = x := by
  have e (i) : flatten k (ray k x) i = x i - x k := by
    by_cases hi : i = k <;> simp [flatten,ray,hi]
  obtain ⟨i,hi,mi⟩ := minimum k x
  obtain ⟨j,hj,mj⟩ := minimum k (flatten k (ray k x))
  have h := mj i
  rw [e,e] at h
  funext t
  unfold restore
  rw [e,hj,e,show ray k x k = least k x by simp [ray],hi]
  linarith [mi j]

lemma ray_restore (y : Euclidean n) : ray k (restore k y) = y := by
  obtain ⟨i,hi,mi⟩ := minimum k (flatten k y)
  obtain ⟨j,hj,mj⟩ := minimum k (restore k y)
  funext t
  by_cases ht : t = k
  · subst t
    have m := mj i
    rw [show ray k (restore k y) k = least k (restore k y) by simp [ray],hj]
    unfold restore at m ⊢
    linarith [mi j]
  simp [ray,ht,restore,flatten]

lemma least_scale (x : Euclidean n) {r : ℝ} (hr : 0 ≤ r) :
    least k (r • x) = r * least k x := by
  obtain ⟨i,hi,mi⟩ := minimum k x
  obtain ⟨j,hj,mj⟩ := minimum k (r • x)
  rw [hj,hi]
  exact le_antisymm (mj i) (mul_le_mul_of_nonneg_left (mi j) hr)

lemma ray_scale (x : Euclidean n) {r : ℝ} (hr : 0 ≤ r) :
    ray k (r • x) = r • ray k x := by
  funext i
  simp [ray,least_scale k x hr,mul_sub,mul_ite]

lemma simplex_iff {x : Euclidean n} : x ∈ realization (simplex n) ↔
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  constructor
  · intro hx
    obtain ⟨s,_,m⟩ := mem_iUnion₂.mp hx
    exact ⟨m.1,(face_mono (Finset.subset_univ s) m).2.2⟩
  exact fun h => mem_iUnion₂.mpr ⟨Finset.univ,trivial,h.1,by simp,h.2⟩

lemma edge {x : Euclidean n} (hx : x ∈ realization (simplex n)) :
    0 ≤ ray k x k ∧ (ray k x k = 0 ↔ ∃ i, x i = 0) := by
  obtain ⟨i,hi,mi⟩ := minimum k x
  rw [show ray k x k = x i by simp [ray,hi]]
  have p := (simplex_iff.mp hx).1 i
  exact ⟨p,fun h => ⟨i,h⟩,by rintro ⟨j,hj⟩; exact le_antisymm ((mi j).trans_eq hj) p⟩

lemma unique {x y : Euclidean n} (hx : x ∈ realization (simplex n))
    (hy : y ∈ realization (simplex n)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eq : a • ray k x = b • ray k y) : a = b ∧ (0 < a → x = y) := by
  rw [← ray_scale k x ha,← ray_scale k y hb] at eq
  have e := congrArg (restore k) eq
  rw [restore_ray,restore_ray] at e
  have h := congrArg (fun z : Euclidean n => ∑ i, z i) e
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,(simplex_iff.mp hx).2,
    (simplex_iff.mp hy).2,mul_one] at h
  subst b
  exact ⟨rfl,fun hp => smul_right_injective _ hp.ne' e⟩

lemma covers (y : Euclidean n) (hy : 0 ≤ y k) (ne : y ≠ 0) :
    ∃ x ∈ realization (simplex n), ∃ r : ℝ, 0 < r ∧ y = r • ray k x := by
  let z := restore k y
  have hp (j) : 0 ≤ z j := by
    obtain ⟨i,hi,mi⟩ := minimum k (flatten k y)
    exact add_nonneg (sub_nonneg.mpr (hi.trans_le (mi j))) hy
  let r := ∑ i, z i
  have hr : 0 < r := by
    refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hp i)) ?_
    intro h
    have hz : z = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp h.symm i (Finset.mem_univ _)
    apply ne
    calc
      y = ray k z := (ray_restore k y).symm
      _ = ray k ((0:ℝ) • z) := by rw [zero_smul,hz]
      _ = 0 := by rw [ray_scale k z le_rfl,zero_smul]
  refine ⟨r⁻¹ • z,simplex_iff.mpr ⟨fun i => mul_nonneg (inv_nonneg.mpr hr.le) (hp i),?_⟩,r,hr,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ hr.ne'
  rw [← ray_scale k _ hr.le,smul_inv_smul₀ hr.ne']
  exact (ray_restore k y).symm

lemma poly_simplex (n : ℕ) : Poly (realization (simplex n)) := by
  let e := fun i j : Fin n => @ite ℝ (i = j) (Classical.propDecidable _) 1 0
  have h : realization (simplex n) = faceSet Finset.univ := by
    ext x
    rw [simplex_iff]
    simp [faceSet]
  rw [h,Links.face_hull]
  simpa only [hull,Finset.coe_image,e] using poly_hull (Finset.univ.image e)

def differences (i : Fin n) : Euclidean n →ₗ[ℝ] Euclidean n where
  toFun x j := x j - x i
  map_add' x y := by ext j; simp; ring
  map_smul' a x := by ext j; simp [mul_sub]

def branch (i : Fin n) : Euclidean n →ₗ[ℝ] Euclidean n where
  toFun x j := if j = k then x i else x j - x k
  map_add' x y := by ext j; by_cases h : j = k <;> simp [h] ; ring
  map_smul' a x := by ext j; by_cases h : j = k <;> simp [h,mul_sub]

lemma piecewise_ray : Piecewise (realization (simplex n)) (ray k) := by
  let Q : Set (Euclidean n) := univ.pi (fun _ => Icc (0:ℝ) 1)
  have pq : Poly Q := box_poly (fun _ => 0) (fun _ => 1) (fun _ => zero_le_one)
  let P := realization (simplex n)
  have part (i : Fin n) : Poly (P ∩ differences i ⁻¹' Q) := by
    apply inverseImage _ _ _ _ (differences i) _ pq
    obtain ⟨T,ht,et⟩ := poly_simplex n
    exact ⟨T,ht,et,fun _ _ => ⟨(differences i).toAffineMap,fun _ _ => rfl⟩⟩
  choose T fin eq using part
  refine ⟨⋃ i, T i,finite_iUnion fin,?_,?_⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hs
      exact ((eq i).subset (mem_iUnion₂.mpr ⟨s,hi,hx⟩)).1
    intro x hx
    obtain ⟨i,_,mi⟩ := minimum k x
    obtain ⟨hp,hs⟩ := simplex_iff.mp hx
    have hq : differences i x ∈ Q := by
      intro j _
      have u := (Finset.single_le_sum (f := x) (fun t _ => hp t) (Finset.mem_univ j)).trans_eq hs
      exact ⟨sub_nonneg.mpr (mi j),(sub_le_self _ (hp i)).trans u⟩
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp ((eq i).symm.subset ⟨hx,hq⟩)
    exact mem_iUnion₂.mpr ⟨s,mem_iUnion.mpr ⟨i,hs⟩,hm⟩
  intro s hs
  obtain ⟨i,hi⟩ := mem_iUnion.mp hs
  refine ⟨(branch k i).toAffineMap,?_⟩
  intro x hx
  have m := ((eq i).subset (mem_iUnion₂.mpr ⟨s,hi,hx⟩)).2
  obtain ⟨j,hj,mj⟩ := minimum k x
  have e := hj.trans (le_antisymm (mj i) (sub_nonneg.mp (m j trivial).1))
  funext t
  change ray k x t = if t = k then x i else x t - x k
  rw [ray,e]

end HalfSection

/-- Local ambient inverses suffice even at a face on the seam. -/
def InverseCharts (M D : Manifold) (j : M → D) : Prop :=
  ∀ a ∈ patches M.presentation.smoothStructure.val, ∀ x ∈ a.dom,
    ∃ d ∈ patches D.presentation.smoothStructure.val, j x ∈ d.dom ∧
      ∃ p : Euclidean D.dim → Euclidean M.dim, ∃ U : Set (Euclidean D.dim),
        IsOpen U ∧ d.coord (j x) ∈ U ∧ ContDiffOn ℝ ∞ p U ∧
        Function.Injective (fderiv ℝ p (d.coord (j x))) ∧
        ∀ᶠ y in 𝓝 x, y ∈ a.dom ∧ p (d.coord (j y)) = a.coord y

lemma regular_restriction {N : Structures.Complex W} (g : Triangulation N M)
    (j : M → D) (h : Triangulation L D) (rh : Assembly.RegularTri D L h)
    (sub : N.faces ⊆ L.faces) (eg : ∀ x : ↥(realization N), (h.symm (j (g x))).val = x.val)
    (inv : InverseCharts M D j) : Assembly.RegularTri M N g := by
  refine ⟨rh.1.subset sub,?_⟩
  intro s hs a ha x hx mx r
  obtain ⟨d,hd,md,p,U,ou,mu,cp,ip,ep⟩ := inv a ha _ mx
  let z := fun y : ↥(realization N) => h.symm (j (g y))
  have ez (y) : h (z y) = j (g y) := h.apply_symm_apply _
  have er (y) : (fun i : ↥s => (z y).val i.val) = r y := by
    unfold z; rw [eg]
  obtain ⟨T,ot,mt,F,cf,hf,ef⟩ := rh.2 s (sub hs) d hd (z x)
    (by unfold z; rwa [eg]) (by rwa [ez])
  dsimp only at mt hf ef
  rw [er] at mt hf
  have ef' (y : ↥(realization N)) (hy : y.val ∈ faceSet s) (my : r y ∈ T) :
      F (r y) = d.coord (j (g y)) := by
    have e := ef (z y) (by unfold z; rwa [eg]) (by rwa [er])
    rw [er,ez] at e
    exact e.2
  have m : F (r x) ∈ U := by rwa [ef' x hx mt]
  let read : (↥s → ℝ) → (W → ℝ) :=
    fun w i => if hi : i ∈ s then w ⟨i,hi⟩ else 0
  have cr : Continuous read := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [read,dite_eq_left hi]; exact continuous_apply _
    simp only [read,dite_eq_right hi]; exact continuous_const
  have read_eq (y : ↥(realization N)) (hy : y.val ∈ faceSet s) : read (r y) = y.val := by
    funext i
    by_cases hi : i ∈ s
    · simp [read,hi,r]
    simp [read,hi,hy.2.1 i hi]
  have near := g.continuous.continuousAt.eventually ep
  rw [IsInducing.subtypeVal.nhds_eq_comap] at near
  obtain ⟨A,na,sa⟩ := mem_comap.mp near
  have hA : read ⁻¹' A ∈ 𝓝 (r x) := cr.continuousAt.preimage_mem_nhds (by rwa [read_eq x hx])
  have hU := (cf.continuousOn.continuousAt (ot.mem_nhds mt)).preimage_mem_nhds (ou.mem_nhds m)
  obtain ⟨V,hV,oV,mV⟩ := mem_nhds_iff.mp (inter_mem (ot.mem_nhds mt) (inter_mem hA hU))
  refine ⟨V,oV,mV,p ∘ F,cp.comp (cf.mono (fun _ hv => (hV hv).1)) (fun _ hv => (hV hv).2.2),?_,?_⟩
  · rw [fderiv_comp _ (cp.contDiffAt (ou.mem_nhds m) |>.differentiableAt (by simp))
      (cf.contDiffAt (ot.mem_nhds mt) |>.differentiableAt (by simp)),ef' x hx mt]
    exact fun _ h₁ _ h₂ e => hf h₁ h₂ (ip e)
  intro y hy my
  have ny : y.val ∈ A := read_eq y hy ▸ (show read (r y) ∈ A from (hV my).2.1)
  rw [Function.comp_apply,ef' y hy (hV my).1]
  exact sa (show y ∈ Subtype.val ⁻¹' A from ny)


namespace HalfSection
open Specs.IndexGeometry.TOP08.Triangulations (simplex)
variable {n : ℕ}
abbrev Delta (n : ℕ) := realization (simplex n)

/-- Cone an injective simplex map on the open positive orthant. -/
lemma positive_map (f : ↥(Delta n) ≃ₜ ↥(Delta n)) (x : ↥(Delta n))
    (hx : ∀ i, 0 < x.val i) : ∀ i, 0 < (f x).val i := by
  let U : Set (Euclidean n) := {y | ∀ i, 0 < y i}
  have op : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hn : Nonempty (Fin n) := by
    by_contra! he
    have h := (simplex_iff.mp x.property).2
    simp at h
  let r (y : ↥U) := ∑ i, y.val i
  have hr (y : ↥U) : 0 < r y :=
    Finset.sum_pos (fun i _ => y.property i) Finset.univ_nonempty
  have cr : Continuous r := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp continuous_subtype_val
  let d : ↥U → ↥(Delta n) := fun y => ⟨(r y)⁻¹ • y.val, simplex_iff.mpr
    ⟨fun i => mul_nonneg (inv_nonneg.mpr (hr y).le) (y.property i).le,by
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]; exact inv_mul_cancel₀ (hr y).ne'⟩⟩
  have cd : Continuous d :=
    ((cr.inv₀ (fun y => (hr y).ne')).smul continuous_subtype_val).subtype_mk _
  let g : ↥U → Euclidean n := fun y => r y • (f (d y)).val
  have cg : Continuous g := cr.smul (continuous_subtype_val.comp (f.continuous.comp cd))
  have sg (y : ↥U) : ∑ i, g y i = r y := by
    simp only [g,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
      (simplex_iff.mp (f (d y)).property).2,mul_one]
  have ig : Function.Injective g := by
    intro y z h
    have e : r y = r z := by rw [← sg y,← sg z,h]
    unfold g at h
    rw [e] at h
    have a := congrArg Subtype.val (f.injective (Subtype.ext
      (smul_right_injective _ (hr z).ne' h)))
    change (r y)⁻¹ • y.val = (r z)⁻¹ • z.val at a
    rw [e] at a
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (hr z).ne') a)
  let y : ↥U := ⟨x.val,hx⟩
  have ey : r y = 1 := (simplex_iff.mp x.property).2
  have dy : d y = x := Subtype.ext (by change (r y)⁻¹ • x.val = _; rw [ey,inv_one,one_smul])
  have mem : (f x).val ∈ range g := ⟨y,by simp [g,ey,dy]⟩
  intro i
  have near := (open_range op g cg ig).mem_nhds mem
  have sub : range g ⊆ {z | 0 ≤ z i} := by
    rintro _ ⟨z,rfl⟩
    exact mul_nonneg (hr z).le ((simplex_iff.mp (f (d z)).property).1 i)
  have co : Continuous (fun t : ℝ => fun j : Fin n => (f x).val j + t) :=
    continuous_pi fun _ => continuous_const.add continuous_id
  have ev : ∀ᶠ t : ℝ in 𝓝 0, (fun j => (f x).val j + t) ∈ range g :=
    (co.continuousAt (x := 0)).preimage_mem_nhds (by simp only [add_zero]; exact near)
  obtain ⟨t,ht,m⟩ := (eventually_mem_nhdsWithin.and
    (ev.filter_mono (nhdsWithin_le_nhds (s := Iio (0:ℝ))))).exists
  exact lt_of_lt_of_le (neg_pos.mpr ht) (neg_le_iff_add_nonneg.mpr (sub m))

lemma edge_map (f : ↥(Delta n) ≃ₜ ↥(Delta n)) (x : ↥(Delta n)) :
    (∃ i, (f x).val i = 0) ↔ ∃ i, x.val i = 0 := by
  have aux (g : ↥(Delta n) ≃ₜ ↥(Delta n)) (y : ↥(Delta n))
      (h : ∃ i, (g y).val i = 0) : ∃ i, y.val i = 0 := by
    by_contra! he
    obtain ⟨i,hi⟩ := h
    exact (positive_map g y (fun j =>
      lt_of_le_of_ne ((simplex_iff.mp y.property).1 j) (he j).symm) i).ne' hi
  exact ⟨aux f x,fun h => aux f.symm (f x) (by simpa using h)⟩

variable (k : Fin n)
lemma ray_cont : Continuous (ray k) := by
  have h : Continuous (least k) :=
    Continuous.finset_inf'_apply (f := fun i (x : Euclidean n) => x i)
      ⟨k,Finset.mem_univ _⟩ (fun i _ => continuous_apply i)
  apply continuous_pi
  intro i
  by_cases hi : i = k
  · simp only [ray,ite_eq_left hi]; exact h
  simp only [ray,ite_eq_right hi]
  exact (continuous_apply i).sub (continuous_apply k)

lemma small_rays (r : ℝ) (hr : 0 < r) :
    ∀ᶠ y in 𝓝 (0 : Euclidean n), 0 ≤ y k → y ≠ 0 →
      ∃ x ∈ Delta n, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ y = t • (r • ray k x) := by
  have c : Continuous (fun y => ∑ i, restore k y i) := by
    have cf : Continuous (flatten k) := by
      apply continuous_pi
      intro i
      by_cases hi : i = k
      · simp only [flatten,ite_eq_left hi]; exact continuous_const
      simp only [flatten,ite_eq_right hi]; exact continuous_apply _
    have h : Continuous (least k) :=
      Continuous.finset_inf'_apply (f := fun i (x : Euclidean n) => x i)
        ⟨k,Finset.mem_univ _⟩ (fun i _ => continuous_apply i)
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp cf).sub (h.comp cf)).add (continuous_apply k)
  have ez : ray k 0 = 0 := by simpa using ray_scale k (0 : Euclidean n) (le_refl (0:ℝ))
  have hz : restore k 0 = 0 := by simpa only [ez] using restore_ray k 0
  have z : ∑ i, restore k 0 i < r := by simpa [hz]
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds z)] with y h pos ne
  obtain ⟨x,hx,a,ha,rfl⟩ := covers k y pos ne
  refine ⟨x,hx,a/r,div_pos ha hr,(div_le_one hr).mpr ?_,by rw [smul_smul,div_mul_cancel₀ _ hr.ne']⟩
  change ∑ i, restore k (a • ray k x) i < r at h
  rw [← ray_scale k x ha.le,restore_ray] at h
  simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,(simplex_iff.mp hx).2,mul_one] using h.le

variable {k} (hv : {v} ∈ K.faces)

/-- The small half-space section, expressed in barycentric coordinates.
The local radial identity retains the same affine parametrization along
every segment from the origin. -/
structure Fan (hv : {v} ∈ K.faces) (k : Fin n) where
  r : ℝ
  pos : 0 < r
  u : Euclidean n → ↥(realization K)
  center : u 0 = vertex K v hv
  star : ∀ x ∈ Delta n, 0 < (u (r • ray k x)).val v
  local_inj : ∀ x ∈ Delta n, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Delta n, ∀ s ∈ Icc (0:ℝ) 1,
    u (t • (r • ray k x)) = u (s • (r • ray k y)) → t = s ∧ (0 < t → x = y)
  linear : ∀ x ∈ Delta n, ∀ t ∈ Icc (0:ℝ) 1,
    (u (t • (r • ray k x))).val - (vertex K v hv).val =
      t • ((u (r • ray k x)).val - (vertex K v hv).val)
  near : ∀ᶠ z in 𝓝 (vertex K v hv), z ≠ vertex K v hv →
    ∃ x ∈ Delta n, ∃ t ∈ Ioc (0:ℝ) 1, u (t • (r • ray k x)) = z
  pieces : ∃ S : Finset V, ∃ h : Euclidean n → (↥S → ℝ), Piecewise (Delta n) h ∧
    ∀ x ∈ Delta n, pad S (h x) = (u (r • ray k x)).val

namespace Fan
variable {hv} (F : Fan hv k)
def tip (x : Euclidean n) := F.u (F.r • ray k x)
def w (x : Euclidean n) := 1 - (F.tip x).val v
def base (x : Euclidean n) (i : V) := if i = v then 0 else (F.tip x).val i / F.w x

def puncture (x : ↥(Delta n)) : Punct hv :=
  ⟨⟨F.tip x.val,not_le.mpr (F.star _ x.property)⟩,fun e => one_ne_zero
    (F.local_inj _ x.property 1 (right_mem_Icc.mpr zero_le_one) _ x.property 0
      (left_mem_Icc.mpr zero_le_one) (by rw [one_smul,zero_smul,F.center]; exact e)).1⟩

lemma weight {x} (hx : x ∈ Delta n) : F.w x ∈ Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr (height_lt hv (F.puncture ⟨x,hx⟩)),sub_le_self _ (F.star _ hx).le⟩

lemma scaled {x} (hx : x ∈ Delta n) :
    (F.tip x).val - (vertex K v hv).val = F.w x • (F.base x - (vertex K v hv).val) := by
  funext i
  by_cases hi : i = v
  · simp [base,hi,w]
  simp [base,hi,vertex,mul_div_cancel₀ _ (F.weight hx).1.ne']

lemma injective : InjOn F.base (Delta n) := by
  intro x hx y hy e
  have a := F.weight hx
  have b := F.weight hy
  apply (F.local_inj _ hx _ ⟨b.1.le,b.2⟩ _ hy _ ⟨a.1.le,a.2⟩ ?_).2 b.1
  apply Subtype.ext
  refine sub_left_inj.mp (show _ - (vertex K v hv).val = _ - (vertex K v hv).val from ?_)
  rw [F.linear _ hx _ ⟨b.1.le,b.2⟩,F.linear _ hy _ ⟨a.1.le,a.2⟩]
  change F.w y • ((F.tip x).val - _) = F.w x • ((F.tip y).val - _)
  rw [F.scaled hx,F.scaled hy,e,smul_comm]

lemma bijective : BijOn F.base (Delta n) (realization (link K v hv)) := by
  refine ⟨fun x hx => (project hv (F.puncture ⟨x,hx⟩)).property,F.injective,?_⟩
  intro y hy
  let a := vertex K v hv
  let z : Base hv := ⟨y,hy⟩
  let f := SectionData.approach z
  have cf : Continuous f := by
    unfold f SectionData.approach mix
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fun_prop
  have f0 : f 0 = a := by ext i; simp [f,SectionData.approach,mix,a]
  have nb : NeBot (𝓝[>] (0 : unitInterval)) := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  have ev := (cf.continuousAt.tendsto (x := 0)).eventually (f0.symm ▸ F.near :
    ∀ᶠ u in 𝓝 (f 0), u ≠ a → ∃ x ∈ Delta n, ∃ t ∈ Ioc (0:ℝ) 1, F.u (t • (F.r • ray k x)) = u)
  obtain ⟨t,ht,h⟩ := (eventually_mem_nhdsWithin.and (ev.filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : unitInterval))))).exists
  have pos : 0 < t.val := ht
  have zy : y v = 0 := base_zero hv z
  have diff : (f t).val - a.val = t.val • (y - a.val) := by
    ext i
    simp [f,SectionData.approach,mix,z,a]
    ring
  have ne : f t ≠ a := by
    intro e
    rw [e,sub_self] at diff
    have ey := (smul_eq_zero.mp diff.symm).resolve_left pos.ne'
    have cv := congrFun (sub_eq_zero.mp ey) v
    simp [a,zy] at cv
  obtain ⟨x,hx,s,hs,es⟩ := h ne
  have m := F.linear x hx s ⟨hs.1.le,hs.2⟩
  rw [es] at m
  change (f t).val - a.val = s • ((F.tip x).val - a.val) at m
  rw [diff,F.scaled hx,smul_smul] at m
  have et : s * F.w x = t.val := by
    have e := congrFun m v
    simpa [a,zy,base,eq_comm] using e
  rw [et] at m
  exact ⟨x,hx,(sub_left_inj.mp (smul_right_injective _ pos.ne' m)).symm⟩

lemma subdivision : ∃ L : Mesh (Euclidean n), space L = Delta n ∧ MatchesHulls L F.base ∧
    ContinuousOn F.base (Delta n) := by
  obtain ⟨S,h,hp,eh⟩ := F.pieces
  obtain ⟨J,e,_⟩ := common _ (Delta n) ∅ ⟨poly_simplex n,finite_empty,by simp⟩
  obtain ⟨L,sub,aff⟩ := on_subdivision J (j := h) (by rwa [e])
  have eq := sub.1.trans e
  have cont : ContinuousOn h (Delta n) := eq ▸ Interpolation.AffinePieces.continuous aff
  have cp : Continuous (pad S) := by
    apply continuous_pi
    intro i
    exact (((LinearMap.proj i : (V → ℝ) →ₗ[ℝ] ℝ).comp (pad S))).continuous_of_finiteDimensional
  have ct : ContinuousOn (fun x => (F.tip x).val) (Delta n) :=
    (cp.comp_continuousOn cont).congr fun x hx => (eh x hx).symm
  refine ⟨L,eq,?_,?_⟩
  · intro s hs
    obtain ⟨A,hA⟩ := aff s hs
    let P := (pad S).toAffineMap.comp A
    let l := AffineMap.const ℝ (Euclidean n) (1:ℝ) -
      (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp P
    let q := (vertex K v hv).val
    let B := P + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight q).toAffineMap.comp l -
      AffineMap.const ℝ _ q
    apply projectiveHull s F.base B l
    intro x hx
    have xd := eq.subset (in_space hs hx)
    have pe : P x = (F.tip x).val := (congrArg (pad S) (hA hx).symm).trans (eh x xd)
    have le : l x = F.w x := by change 1 - P x v = _; rw [pe]; rfl
    refine ⟨le.symm ▸ (F.weight xd).1,?_⟩
    change P x + l x • q - q = l x • F.base x
    rw [pe,le,add_sub_right_comm]
    unfold q
    rw [F.scaled xd,smul_sub,sub_add_cancel]
  · rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_pi
    intro i
    have c := continuousOn_iff_continuous_domRestrict.mp ct
    by_cases hi : i = v
    · simp only [domRestrict,base,hi,ite_true]; exact continuous_const
    simp only [domRestrict,base,ite_eq_right hi]
    exact ((continuous_apply i).comp c).div
      (continuous_const.sub ((continuous_apply v).comp c)) (fun x => (F.weight x.property).1.ne')

lemma on_seam {J : Structures.Complex V} (hj : {v} ∈ J.faces)
    {x} (hx : x ∈ Delta n) :
    F.base x ∈ realization (link J v hj) ↔ (F.tip x).val ∈ realization J := by
  constructor
  · intro m
    let y : Base hj := ⟨F.base x,m⟩
    let t : unitInterval := ⟨F.w x,(F.weight hx).1.le,(F.weight hx).2⟩
    have eq : (SectionData.approach y t).val = (F.tip x).val := by
      have h := F.scaled hx
      funext i
      have e := congrFun h i
      change (1 - F.w x) * (vertex K v hv).val i + F.w x * F.base x i = _
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e
      linarith
    exact eq ▸ (SectionData.approach y t).property
  intro m
  let z : ↥(realization J) := ⟨(F.tip x).val,m⟩
  have h : z ≠ vertex J v hj := fun e => (F.puncture ⟨x,hx⟩).property
    (Subtype.ext (congrArg (fun x : ↥(realization J) => x.val) e))
  exact (project hj ⟨⟨z,not_le.mpr (F.star x hx)⟩,h⟩).property

lemma ball {J : Structures.Complex V} (hj : {v} ∈ J.faces)
    (marked : ∀ x ∈ Delta n, (F.tip x).val ∈ realization J ↔ ∃ i, x i = 0) :
    ∃ e : PLHomeomorphism (link K v hv) (simplex n),
      ∀ x : Base hv, x.val ∈ realization (link J v hj) ↔ ∃ i, (e.val x).val i = 0 := by
  obtain ⟨L,eq,m,c⟩ := F.subdivision
  obtain ⟨e⟩ := plFromMatching (K := simplex n) (L := link K v hv) eq m
    (by rw [eq];exact F.bijective)
  have : CompactSpace ↥(Delta n) := isCompact_iff_compactSpace.mp (poly_simplex n).compact
  have ce : Continuous (F.bijective.equiv F.base) :=
    (continuousOn_iff_continuous_domRestrict.mp c).subtype_mk _
  let h : ↥(Delta n) ≃ₜ Base hv := ce.homeoOfEquivCompactToT2
  refine ⟨e,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := h.surjective x
  exact ((F.on_seam hj y.property).trans (marked y.val y.property)).trans
    (edge_map (h.trans e.val) y).symm

end Fan

variable {hv} (k : Fin n)

lemma fit (p : Euclidean n) (hp : p k = 0) {U : Set (Euclidean n)}
    (hu : U ∈ 𝓝[{z | 0 ≤ z k}] p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Delta n, p + r • ray k x ∈ U := by
  obtain ⟨ε,he,h⟩ := Metric.mem_nhdsWithin_iff.mp hu
  obtain ⟨C,hC⟩ := ((poly_simplex n).compact.image (ray_cont k)).isBounded.exists_norm_le
  let B := max C 1
  have b : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr := half_pos (div_pos he b)
  refine ⟨_,hr,fun x hx => h ⟨?_,?_⟩⟩
  · rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((hC _ (mem_image_of_mem _ hx)).trans (le_max_left _ 1)) hr.le)
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ b.ne']
    exact half_lt_self he
  · change 0 ≤ p k + ε / B / 2 * ray k x k
    rw [hp,zero_add]
    exact mul_nonneg hr.le (edge k hx).1

lemma linear_section {J : Structures.Complex V} (hj : {v} ∈ J.faces)
    (hv : {v} ∈ K.faces)
    (p : Euclidean n) (hp : p k = 0)
    (Q : Set (Euclidean n)) (near : Q ∈ 𝓝[{z | 0 ≤ z k}] p)
    (b : Euclidean n → ↥(realization K)) (bp : b p = vertex K v hv)
    (bi : InjOn b Q) (star : ∀ᶠ y in 𝓝[Q] p, 0 < (b y).val v)
    (small : ∀ U ∈ 𝓝 p, ∀ᶠ z in 𝓝 (vertex K v hv), ∃ y ∈ Q ∩ U, 0 ≤ y k ∧ b y = z)
    (edge' : ∀ y ∈ Q, (b y).val ∈ realization J ↔ y k = 0)
    {S : Finset V} {u : Euclidean n → (↥S → ℝ)} (pl : Piecewise Q u)
    (eq : ∀ y ∈ Q, pad S (u y) = (b y).val) :
    ∃ e : PLHomeomorphism (link K v hv) (simplex n),
      ∀ x : Base hv, x.val ∈ realization (link J v hj) ↔ ∃ i, (e.val x).val i = 0 := by
  have pm : p ∈ Q := mem_of_mem_nhdsWithin (show 0 ≤ p k from hp.ge) near
  have pu : PLOn Q id u :=
    Piecewise.plOn (a := id) (D := Q) (f := u) (by rw [image_id]; exact pl)
  obtain ⟨T,_,hf,hU⟩ := incidentPieces pu pm
  simp only [image_id] at hf hU
  simp only [id_eq] at hf hU
  have inc : 𝓝[{z | 0 ≤ z k}] p ≤ 𝓝[Q] p := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr near)
  obtain ⟨r,hr,h⟩ := fit k p hp (inc (inter_mem hU star))
  let a (x : Euclidean n) := p + r • ray k x
  have seg (x) (hx : x ∈ Delta n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      p + t • (r • ray k x) ∈ Q ∧
      (b (p + t • (r • ray k x))).val - (vertex K v hv).val =
      t • ((b (a x)).val - (vertex K v hv).val) := by
    obtain ⟨s,hs,ms⟩ := mem_iUnion₂.mp (h x hx).1
    obtain ⟨m,sub,A,ha⟩ := hf s hs
    have e : p + t • (r • ray k x) = (1-t) • p + t • a x := by unfold a; module
    have mt : p + t • (r • ray k x) ∈ hull s := by
      rw [e]; exact convex_convexHull ℝ _ m ms (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have he (y) (hy : y ∈ hull s) : ((pad S).toAffineMap.comp A) y = (b y).val :=
      (congrArg (pad S) (ha y (sub hy) hy)).trans (eq y (sub hy))
    refine ⟨sub mt,?_⟩
    rw [← he _ mt,e,affine_pair _ p (a x) (by ring),he _ m,he _ ms,bp]
    module
  have into : MapsTo a (Delta n) Q := by
    intro x hx
    simpa [a] using (seg x hx 1 (right_mem_Icc.mpr zero_le_one)).1
  have pa : Piecewise (Delta n) a := by
    obtain ⟨T,ft,et,at'⟩ := piecewise_ray k
    refine ⟨T,ft,et,fun s hs => ?_⟩
    obtain ⟨L,hl⟩ := at' s hs
    exact ⟨AffineMap.const ℝ _ p + r • L,fun x hx => by
      change p + r • ray k x = p + r • L x
      rw [hl hx]⟩
  have near' : ∀ᶠ z in 𝓝 (vertex K v hv), z ≠ vertex K v hv →
      ∃ x ∈ Delta n, ∃ t ∈ Ioc (0:ℝ) 1, b (p + t • (r • ray k x)) = z := by
    have t : Tendsto (fun y => y - p) (𝓝 p) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 p) (𝓝 p)).sub (tendsto_const_nhds (x := p))
    filter_upwards [small _ (t.eventually (small_rays k r hr))] with z hz hn
    obtain ⟨y,⟨_,hy⟩,yk,ey⟩ := hz
    have ne : y - p ≠ 0 := fun e => hn (ey.symm.trans ((congrArg b (sub_eq_zero.mp e)).trans bp))
    obtain ⟨x,hx,t,ht,ht',et⟩ := hy (by simp [hp,yk]) ne
    exact ⟨x,hx,t,⟨ht,ht'⟩,by rw [← et,add_sub_cancel,ey]⟩
  have inj : ∀ x ∈ Delta n, ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Delta n, ∀ s ∈ Icc (0:ℝ) 1,
      b (p + t • (r • ray k x)) = b (p + s • (r • ray k y)) → t = s ∧ (0 < t → x = y) := by
    intro x hx t ht y hy s hs e
    have m := add_left_cancel (bi (seg _ hx _ ht).1 (seg _ hy _ hs).1 e)
    rw [smul_smul,smul_smul] at m
    have j := unique k hx hy (mul_nonneg ht.1 hr.le) (mul_nonneg hs.1 hr.le) m
    exact ⟨mul_right_cancel₀ hr.ne' j.1,fun pos => j.2 (mul_pos pos hr)⟩
  let F : Fan hv k := ⟨r,hr,fun y => b (p+y),by simpa using bp,
    fun x hx => (h x hx).2,inj,fun x hx t ht => (seg x hx t ht).2,near',
    S,u ∘ a,compose_pl pa pl into,fun x hx => eq _ (into hx)⟩
  apply F.ball hj
  intro x hx
  change (b (a x)).val ∈ realization J ↔ _
  rw [edge' _ (into hx),← (edge k hx).2]
  simp [a,hp,hr.ne']

open SmoothManifolds.BoundaryData
lemma model_coord (n : ℕ) (d : SmoothManifolds.ModelKind) (p : Euclidean n)
    (m : p ∈ modelFace n d) : ∃ k : Fin n, modelSet n d = {y | 0 ≤ y k} ∧
      modelFace n d = {y | y k = 0} := by
  cases d with
  | euclidean => exact m.elim
  | halfSpace =>
    cases n with
    | zero => exact m.elim
    | succ n => exact ⟨Fin.last n,rfl,rfl⟩

lemma chart_ball {J : Structures.Complex V} (hj : {v} ∈ J.faces) (hv : {v} ∈ K.faces)
    (g : Triangulation K M)
    (bd : ∀ z : ↥(realization K), z.val ∈ realization J ↔ g z ∈ M.model.boundary M)
    {a : Patch M (Euclidean M.dim)} (ha : a ∈ charts M) {Q : Set (Euclidean M.dim)}
    (gx : g (vertex K v hv) ∈ interior (region a Q)) (sub : Q ⊆ a.coord '' a.dom)
    {S : Finset V} {u : Euclidean M.dim → (↥S → ℝ)} (pl : Piecewise Q u)
    (eq : ∀ z : ↥(realization K), g z ∈ region a Q → pad S (u (a.coord (g z))) = z.val) :
    0 < M.dim ∧ ∃ e : PLHomeomorphism (link K v hv) (simplex M.dim),
      ∀ x : Base hv, x.val ∈ realization (link J v hj) ↔ ∃ i, (e.val x).val i = 0 := by
  let x := vertex K v hv
  let p := a.coord (g x)
  have xd : g x ∈ a.dom := (interior_subset gx).1
  obtain ⟨op,d,hd,ds,ed⟩ := ha
  have edge (z : ↥(realization K)) (hz : g z ∈ a.dom) :
      z.val ∈ realization J ↔ a.coord (g z) ∈ modelFace M.dim M.kind := by
    rw [bd,Assembly.boundary_eq,ed]
    exact SmoothManifolds.intrinsicBoundary_iff_chart M.presentation d
      (M.compatible hd) _ (ds hz)
  have m := (edge x xd).mp ((vertex_in_subcomplex hv).mpr hj)
  obtain ⟨k,es,ef⟩ := model_coord M.dim M.kind p m
  rw [ef] at m
  have near : Q ∈ 𝓝[{y | 0 ≤ y k}] p := by
    rw [← es]
    have h := d.isOpen_image_of_subset_source (s := interior (region a Q))
      isOpen_interior (fun y hy => ds (interior_subset hy).1)
    have t := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin
      (h.mem_nhds (mem_image_of_mem d gx))
    rw [Subtype.range_val] at t
    unfold p x
    rw [ed]
    apply mem_of_superset t
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rw [← show a.coord y = (d y).val by rw [ed]]
    exact (interior_subset hy).2
  let b (y : Euclidean M.dim) := g.symm ((d.extend M.model).symm y)
  have left (z : ↥(realization K)) (hz : g z ∈ a.dom) : b (a.coord (g z)) = z := by
    have e : d.extend M.model (g z) = a.coord (g z) := by
      rw [OpenPartialHomeomorph.extend_coe,Function.comp_apply,M.inclusion,ed]
    unfold b
    rw [← e,d.extend_left_inv (ds hz),g.symm_apply_apply]
  have right (y) (hy : y ∈ Q) : g (b y) ∈ a.dom ∧ a.coord (g (b y)) = y := by
    obtain ⟨z,hz,rfl⟩ := sub hy
    have h : b (a.coord z) = g.symm z := by
      simpa using left (g.symm z) (by simpa using hz)
    rw [h,g.apply_symm_apply]
    exact ⟨hz,rfl⟩
  have cb : ContinuousOn b Q := by
    apply g.symm.continuous.comp_continuousOn
    apply (d.continuousOn_extend_symm («I» := M.model)).mono
    rw [d.extend_target_eq_image_source]
    intro y hy
    obtain ⟨z,hz,rfl⟩ := sub hy
    exact ⟨z,ds hz,by rw [OpenPartialHomeomorph.extend_coe,Function.comp_apply,M.inclusion,ed]⟩
  refine ⟨Nat.zero_lt_of_lt k.isLt,linear_section k hj hv p m Q near b (left x xd) ?_ ?_ ?_ ?_ pl ?_⟩
  · intro y hy z hz e
    rw [← (right y hy).2,e,(right z hz).2]
  · have h : 0 < (b p).val v := by unfold p; rw [left _ xd];simp [x]
    exact (((continuous_apply v).comp continuous_subtype_val).continuousAt.tendsto.comp
      (cb p (interior_subset gx).2)).eventually (lt_mem_nhds h)
  · intro U hu
    have ca := coord_cont (chart_family M) (a := a) ⟨op,d,hd,ds,ed⟩ xd
    filter_upwards [g.continuous.continuousAt.preimage_mem_nhds
      (inter_mem (isOpen_interior.mem_nhds gx) (ca.preimage_mem_nhds hu))] with z hz
    obtain ⟨h₁,h₂⟩ := interior_subset hz.1
    have h₃ : a.coord (g z) ∈ modelSet M.dim M.kind := by rw [ed]; exact (d _).property
    rw [es] at h₃
    exact ⟨_,⟨h₂,hz.2⟩,h₃,left z h₁⟩
  · intro y hy
    rw [edge _ (right y hy).1,(right y hy).2,ef]; rfl
  intro y hy
  have h := eq (b y) ⟨(right y hy).1,by change a.coord _ ∈ Q; rwa [(right y hy).2]⟩
  rwa [(right y hy).2] at h

end HalfSection

theorem regular_pair [CompactSpace M] (f : Triangulation K M)
    (hf : Assembly.RegularTri M K f) : CombinatorialPair f := by
  obtain ⟨J,sub,bd⟩ := boundary_complex f
  refine ⟨hf,J,sub,bd,fun v hv => ⟨fun hn => vertex_sphere f hf hv
    (fun h => hn ((vertex_in_subcomplex hv).mp ((bd _).mpr h))),?_⟩⟩
  intro hj
  let x := vertex K v hv
  have : Nonempty M := ⟨f x⟩
  obtain ⟨S,L,u,a⟩ := encode hf.1 hf.2
  have : TopologicalSpace.MetrizableSpace M := (a.emb.comp f.symm.isEmbedding).metrizableSpace
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨w,hw⟩ := work_at isClosed_empty (f x) (notMem_empty _)
  obtain ⟨ε,he,small⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hw)
  obtain ⟨δ,hd,ctrl⟩ := w.control ε he
  obtain ⟨P,D,j,p,d,old,_⟩ := initial a a (empty_agreement f f)
  obtain ⟨N,_,H,_,_,s,_⟩ := pairInterpolation _ _ _ M _ (chart_family M) w.chart w.mem _
    w.height w.V w.box w.win L L u u a.adm a.adm a.surj a.surj a.bd a.bd P D j p d old δ hd
  have close := (step_route s w.safe he ctrl).2 _ (a.mem x)
  rw [a.eq,dist_comm] at close
  obtain ⟨adm,sur,keep⟩ := s.slices 1 (right_mem_Icc.mpr zero_le_one)
  have emb : IsEmbedding ((space L).domRestrict (H 1)) := by rw [← s.sub.1]; exact adm.1
  have onto : Function.Surjective ((space L).domRestrict (H 1)) := by
    intro y
    obtain ⟨z,hz,e⟩ := sur (mem_univ y)
    exact ⟨⟨z,hz⟩,e⟩
  let g := a.homeo.trans (emb.toHomeomorphOfSurjective onto)
  have gx : g x ∈ interior (region w.chart w.box) := small close
  have bg (z : ↥(realization K)) : z.val ∈ realization J ↔ g z ∈ M.model.boundary M := by
    have e := keep _ (a.mem z)
    rw [a.eq] at e
    exact (bd z).trans e.symm
  refine HalfSection.chart_ball hj hv g bg w.mem gx w.win.inside (inverse_pl s.affine s.onto) ?_
  intro z hz
  have t : R S z ∈ tiles L (H 1) w.chart w.box := ⟨a.mem z,hz⟩
  exact (congrArg (pad S) (s.onto.injOn.leftInvOn_invFunOn t)).trans (a.pad_eq z)

namespace Restriction
open TOP05.Collars
open scoped Manifold

def LocalInverse (M D : Manifold) (j : M → D) :=
  ∀ x : M, ∃ e ∈ atlas (CSpace D) D.carrier, j x ∈ e.source ∧
    TOP05.Collars.Change (TOP05.Collars.coords e ∘ j) (extChartAt M.model x) x

lemma inverse_charts {j : M → D} (dim : D.dim = M.dim)
    (ej : Embedding M D j) (loc : LocalInverse M D j) : InverseCharts M D j := by
  rintro _ ⟨a,ha,rfl⟩ x hx
  change x ∈ a.source at hx
  obtain ⟨e,he,xe,h⟩ := loc x
  let d := chartAt (CSpace M) x
  have hd := M.compatible (chart_mem_atlas (CSpace M) x)
  have xd := mem_chart_source (CSpace M) x
  have t : TOP05.Collars.Change (extChartAt M.model x) (TOP05.Collars.coords a) x := by
    rw [show ⇑(extChartAt M.model x) = TOP05.Collars.coords d from funext (ext_value x)]
    exact SmoothManifolds.chartContDiffAt_of_compatible
      (M.presentation.smoothStructure.property.1.2 d hd a ha) xd hx
  have s : TOP05.Collars.Change (TOP05.Collars.coords a) (extChartAt M.model x) x := by
    rw [show ⇑(extChartAt M.model x) = TOP05.Collars.coords d from funext (ext_value x)]
    exact SmoothManifolds.chartContDiffAt_of_compatible
      (M.presentation.smoothStructure.property.1.2 a ha d hd) hx xd
  obtain ⟨U,ou,mu,p,cp,ep⟩ := TOP05.Collars.Change.trans h t
  obtain ⟨T,ot,mt,q,cq,eq⟩ := s
  refine ⟨_,⟨e,D.compatible he,rfl⟩,xe,p,U,ou,mu,cp,?_,?_⟩
  · let E := (e.extend D.model) ∘ j
    have eE : E = TOP05.Collars.coords e ∘ j := funext fun y => D.inclusion _
    have md : ContMDiffAt M.model 𝓘(ℝ,Euclidean D.dim) ∞ E x :=
      (e.contMDiffAt_extend (IsManifold.subset_maximalAtlas he) xe).comp x (ej.1.1 x)
    have dp : DifferentiableAt ℝ p (E x) := by
      rw [eE]
      exact (cp.contDiffAt (ou.mem_nhds mu)).differentiableAt (by simp)
    have dq : DifferentiableAt ℝ q (p (E x)) := by
      rw [eE,ep.eq_of_nhds]
      exact (cq.contDiffAt (ot.mem_nhds mt)).differentiableAt (by simp)
    have agree : q ∘ p ∘ E =ᶠ[𝓝 x] extChartAt M.model x := by
      rw [eE]
      filter_upwards [ep,eq] with y hy hz
      exact (congrArg q hy).trans hz
    have H := agree.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,Euclidean M.dim))
    have de := md.mdifferentiableAt (by simp)
    rw [mfderiv_comp x dq.mdifferentiableAt (dp.mdifferentiableAt.comp x de),
      mfderiv_comp x dp.mdifferentiableAt de,mfderiv_eq_fderiv,mfderiv_eq_fderiv,
      mfderiv_extChartAt_self] at H
    let L := (fderiv ℝ p (E x)).comp (mfderiv M.model 𝓘(ℝ,Euclidean D.dim) E x)
    have li : Function.Injective L := by
      intro u v e'
      have e'' := congrArg (fderiv ℝ q (p (E x))) e'
      change ((fderiv ℝ q (p (E x))).comp L) u = ((fderiv ℝ q (p (E x))).comp L) v at e''
      unfold L at e''
      have hi : Function.Injective ((fderiv ℝ q (p (E x))).comp L) := by
        have h0 : (fderiv ℝ q (p (E x))).comp L = ContinuousLinearMap.id ℝ (Euclidean M.dim) := H
        rw [h0];exact Function.injective_id
      exact hi e''
    have ls := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by change Module.finrank ℝ (Euclidean M.dim) = _;rfl)).mp li
    have su : Function.Surjective (fderiv ℝ p (E x)) := by
      intro z
      obtain ⟨w,ew⟩ := ls z
      exact ⟨_,show fderiv ℝ p (E x) (mfderiv M.model 𝓘(ℝ,Euclidean D.dim) E x w) = z from ew⟩
    rw [eE] at su
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ p ((e (j x)).val)).toLinearMap) (by simp [Euclidean,dim])).mpr su
  exact (a.open_source.eventually_mem hx).and ep

open SmoothManifolds.AtlasData
lemma local_of_gluing {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (a : Face B M) (c : Collar M) (hb : Closed B) (j : M → X)
    {S : Set (ModelChart (B.dim+1) .halfSpace X)} (hs : IsContDiffAtlas ⊤ S)
    (side : SideCovered a j S) {F : Strip B → X} (hf : IsOpenEmbedding F)
    (seam : ∀ z, F (posHalf z) = j (marked a c z))
    (mem : ∀ x : B, seamChart hf hb x ∈ S) :
    LocalInverse M (fromAtlas (lastModel B.dim) (lastModel_val _) S hs) j := by
  intro x
  by_cases hx : x ∈ range (faceMap a)
  · obtain ⟨z,rfl⟩ := hx
    let w : B × CollarTime := (z,timeZero)
    have e : marked a c w = faceMap a z := c.zero_section _
    rw [← e]
    refine ⟨seamChart hf hb z,mem z,?_,?_⟩
    · rw [← seam]
      exact (seamChart_source hf hb z (posHalf w)).mpr (mem_extChartAt_source z)
    apply TOP05.Collars.Change.descend (f := marked a c) (y := w) ((marked_open a c).map_nhds_eq _)
    have eq : (TOP05.Collars.coords (seamChart hf hb z) ∘ j) ∘ marked a c = signedCoord z id := by
      funext t
      change (seamChart hf hb z (j (marked a c t))).val = _
      rw [← seam]
      exact seamChart_apply hf hb z (posHalf t)
    erw [eq]
    exact signed_to_side a hb c z id contDiff_id (fun _ => rfl) w (mem_extChartAt_source _)
  obtain ⟨e,he,xe,_,g,h,_,dh,li,eq⟩ := side x hx
  refine ⟨e,he,xe,TOP05.Collars.Change.by_map dh ?_⟩
  filter_upwards [eq] with y hy
  exact (congrArg h hy).trans (li _)

lemma seam_rank (d : ℕ) (z : Euclidean d × ℝ) :
    Function.Injective (fderiv ℝ (@seamVector d) z) := by
  obtain ⟨l,hl,e⟩ := seamVector_recover d
  have H := ((hl.differentiable (by simp) (seamVector z)).hasFDerivAt.comp z
    ((seamVector_smooth d).differentiable (by simp) z).hasFDerivAt).fderiv
  rw [show l ∘ seamVector = id from funext e,fderiv_id] at H
  intro x y h
  have h' := congrArg (fderiv ℝ l (seamVector z)) h
  exact (show Function.Injective ((fderiv ℝ l (seamVector z)).comp
    (fderiv ℝ seamVector z)) by rw [← H]; exact Function.injective_id) h'

lemma triangulate_strip (hb : Closed B) (hd : Closed D)
    (b : Triangulation K B) (reg : Assembly.RegularTri B K b)
    (f : B × ℝ → D) (signed : Assembly.Signed B D f) :
    ∃ (W : Type) (L : Structures.Complex W) (h : Triangulation L D),
      Assembly.RegularTri D L h ∧ ∃ r ∈ Ioo (0:ℝ) 1, Assembly.ProductStrip b f h r := by
  cases isEmpty_or_nonempty B with
  | inl h =>
    obtain ⟨W,L,g,hg⟩ := Assembly.closed D hd
    exact ⟨W,L,g,hg,1/4,by norm_num,Assembly.empty_strip b f g⟩
  | inr h =>
    have : CompactSpace ↥(realization K) := compactRealization reg.1
    have : Nonempty ↥(realization K) := h.map b.symm
    obtain ⟨S,sub,emb⟩ := finite_coordinates reg.1
    have left := Function.leftInverse_invFun emb.injective
    exact Assembly.strip_of_stage hd reg sub left
      (Assembly.assemble_collar hd hb reg signed sub left emb)

theorem with_collar (M : Manifold) [CompactSpace M] (B : Manifold)
    (hb : Closed B) (a : Face B M) (sur : Function.Surjective a.incl)
    (b : Triangulation K B) (reg : Assembly.RegularTri B K b) (c : Collar M) :
    ∃ (W : Type) (N : Structures.Complex W) (g : Triangulation N M),
      CombinatorialPair g ∧ strip a b c g := by
  have : CompactSpace B := hb.1
  obtain ⟨J⟩ := joined_exists a a
  obtain ⟨f,neg,pos,hf,cf,_⟩ := J.signed c c
  have right (z) : (f ∘ stripIn) (posHalf z) = J.right (marked a c z) := pos _ _
  obtain ⟨S,hs,sl,sr,mem⟩ := construct_atlas hb J c c hf (fun z => neg z.1 z.2) right
  let D := fromAtlas (lastModel B.dim) (lastModel_val _) S hs
  have inv : LocalInverse M D J.right := local_of_gluing a c hb J.right hs sr hf right mem
  have er := assembly_side a c J.right J.right_closed hb hs sr f hf cf mem
    id contDiff_id (fun _ => rfl) rfl pos
  have el := assembly_side a c J.left J.left_closed hb hs sl f hf cf mem
    Neg.neg contDiff_id.neg neg_neg neg_zero neg
  have hd : Closed D := by
    refine ⟨J.compact,?_⟩
    rw [Assembly.boundary_eq]
    have no : (IndexGeometry.TOP05.CollarSpec.Boundary M \ range (faceMap a)) = ∅ := by
      ext y
      simp only [Set.mem_sdiff,notMem_empty,iff_false,not_and,not_not]
      intro hy
      obtain ⟨z,hz⟩ := sur ⟨y,hy⟩
      exact ⟨z,congrArg Subtype.val hz⟩
    refine eq_empty_of_forall_notMem fun y hy => ?_
    rcases J.cover.symm.subset (mem_univ y) with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact (el.2.trans no).subset (show x ∈ J.left ⁻¹' IndexGeometry.TOP05.CollarSpec.Boundary D from hy)
    exact (er.2.trans no).subset (show x ∈ J.right ⁻¹' IndexGeometry.TOP05.CollarSpec.Boundary D from hy)
  have sg : Assembly.Signed B D f := by
    refine ⟨hf,fun x => ?_⟩
    have ed : seamChart hf hb x ∈ D.presentation.smoothStructure.val := D.compatible (mem x)
    refine ⟨_,Assembly.base_chart ⟨_,ed,rfl⟩,_,⟨_,B.compatible (chart_mem_atlas _ x),rfl⟩,
      mem_chart_source _ x,seamVector,seamVector_smooth _,Assembly.seam_iso _,seam_rank _,?_⟩
    intro z hz
    let w : Strip B := (z.1,⟨z.2,hz⟩)
    constructor
    · intro h
      exact (seamChart_source hf hb x w).mpr (by rw [extChartAt_source];exact h)
    have eq := seamChart_apply hf hb x w
    rw [ext_value] at eq
    exact eq
  obtain ⟨W,L,h,rh,r,hr,prod⟩ := triangulate_strip hb hd b reg f sg
  obtain ⟨N,g,sub,eg,st⟩ := restrict_strip a b c J.left J.right J.left_closed.isEmbedding
    J.right_closed.isEmbedding J.cover J.seam f neg pos h rh.1 hr prod
  exact ⟨W,N,g,regular_pair g (regular_restriction g J.right h rh sub eg
    (inverse_charts a.dim.symm er.1 inv)),st⟩
end Restriction

theorem relative : Specs.IndexGeometry.TOP08.Triangulations.relative := by
  intro M _ B hb a sur V K b reg c
  exact Restriction.with_collar M B hb a sur b reg c

namespace BoundaryPresentation
open TOP05.Collars SmoothManifolds.AtlasData SmoothManifolds.BoundaryData
open scoped Manifold

def fullModel (n : ℕ) : ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean) :=
  let e := Homeomorph.Set.univ (Euclidean n)
  ModelWithCorners.ofConvexRange e.toPartialEquiv rfl (convex_univ)
    e.continuous e.symm.continuous (by change (interior (univ : Set (Euclidean n))).Nonempty; simp)

lemma data {m n : ℕ} {k : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    (A : SmoothManifolds.SmoothManifold m k X) (dim : m = n+1) :
    ∃ S : Set (ModelChart n .euclidean ↥(intrinsicBoundary A)), IsContDiffAtlas ⊤ S ∧
      ∀ d ∈ A.smoothStructure.val, ∀ x : ↥(intrinsicBoundary A), x.val ∈ d.source →
      ∃ e ∈ S, x ∈ e.source ∧
      ∃ (g : Euclidean n → Euclidean m) (h : Euclidean m → Euclidean n),
        ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ Function.LeftInverse h g ∧
        ∀ᶠ y in 𝓝 x, (d y.val).val = g (e y).val := by
  subst m
  obtain ⟨B,_,face⟩ := SmoothManifolds.exists_boundary_smoothManifold A
  refine ⟨B.smoothStructure.val,B.smoothStructure.property.1,?_⟩
  intro d hd x hx
  obtain ⟨e,he,es,_,coords⟩ := face d hd ⟨⟨x,hx⟩⟩
  have xe : x ∈ e.source := by rwa [es]
  let g := fun p : Euclidean n => joinTime (p,0)
  let h := fun q : Euclidean (n+1) => (Fin.init q : Euclidean n)
  refine ⟨e,he,xe,g,h,(joinTime_smooth n).comp (contDiff_id.prodMk contDiff_const),
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) i.castSucc),
    fun p => by simp [h,g,joinTime],?_⟩
  filter_upwards [e.open_source.mem_nhds xe] with y hy
  funext i
  cases i using Fin.lastCases with
  | cast i => simp only [g,joinTime,Fin.snoc_castSucc,coords y hy]
  | last =>
    have yd : y.val ∈ d.source := by rwa [es] at hy
    have m := (SmoothManifolds.intrinsicBoundary_iff_chart A d hd y.val yd).mp y.property
    simp only [g,joinTime,Fin.snoc_last]
    cases k with
    | euclidean => exact m.elim
    | halfSpace => exact m

lemma smooth_chart {B : Manifold} {e : TOP05.Collars.Chart B}
    (he : e ∈ atlas (CSpace B) B.carrier) {x : B} (hx : x ∈ e.source)
    {n : ℕ} {g : Euclidean B.dim → Euclidean n} {h : Euclidean n → Euclidean B.dim}
    (dg : ContDiff ℝ ∞ g) (dh : ContDiff ℝ ∞ h) (li : Function.LeftInverse h g) :
    ContMDiffAt B.model 𝓘(ℝ,Euclidean n) ∞ (g ∘ e.extend B.model) x ∧
    Function.Injective (mfderiv B.model 𝓘(ℝ,Euclidean n) (g ∘ e.extend B.model) x) := by
  have hs : ContMDiffAt B.model 𝓘(ℝ,Euclidean n) ∞ (g ∘ e.extend B.model) x :=
    (dg.contMDiff _).comp x (e.contMDiffAt_extend (IsManifold.subset_maximalAtlas he) hx)
  have hi : Function.Injective (mfderiv B.model 𝓘(ℝ,Euclidean B.dim) (e.extend B.model) x) :=
    (isInvertible_mfderiv_extend (I := B.model) (IsManifold.subset_maximalAtlas he) hx).bijective.1
  exact ⟨hs,recover_diff hs hi h dh.contDiffAt (Eventually.of_forall fun y => (li _).symm)⟩

lemma face_exists (M : Manifold) [CompactSpace M] {n : ℕ} (dim : M.dim = n+1) :
    ∃ B : Manifold, Closed B ∧ ∃ a : Face B M, Function.Surjective a.incl := by
  obtain ⟨S,hs,face⟩ := data M.presentation dim
  let B := fromAtlas (fullModel n) (fun _ => rfl) S hs
  let j : B → M := Subtype.val
  have emb : Embedding B M j := by
    have aux (x : B) : ContMDiffAt B.model M.model ∞ j x ∧
        Function.Injective (mfderiv B.model M.model j x) := by
      let d := chartAt (CSpace M) (j x)
      have hd := chart_mem_atlas (CSpace M) (j x)
      have hx := mem_chart_source (CSpace M) (j x)
      obtain ⟨e,he,xe,g,h,dg,dh,li,eq⟩ := face d (M.compatible hd) x hx
      have hg := smooth_chart (B := B) (e := e) he (x := x) xe dg dh li
      exact chart_criterion M (f := j) (x := x) continuous_subtype_val.continuousAt
        (e := d) hd hx hg.1 eq hg.2
    exact ⟨⟨fun x => (aux x).1,fun x => (aux x).2⟩,IsEmbedding.subtypeVal⟩
  have cb : IsClosed (intrinsicBoundary M.presentation) := by
    change IsClosed (IndexGeometry.TOP05.CollarSpec.Boundary M)
    rw [← Assembly.boundary_eq]
    exact M.model.isClosed_boundary (n := ∞) (by simp)
  have hb : Closed B := by
    refine ⟨isCompact_iff_compactSpace.mp cb.isCompact,?_⟩
    rw [Assembly.boundary_eq]
    exact SmoothManifolds.intrinsicBoundary_euclidean B.presentation
  refine ⟨B,hb,⟨id,emb,?_,dim⟩,Function.surjective_id⟩
  change IsClopen (range (id : ↥(intrinsicBoundary M.presentation) → ↥(intrinsicBoundary M.presentation)))
  rw [range_id]
  exact isClopen_univ

lemma positive {m : ℕ} {k : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    (A : SmoothManifolds.SmoothManifold m k X) (h : intrinsicBoundary A ≠ ∅) : 0 < m := by
  cases m with
  | zero => exact (h (SmoothManifolds.intrinsicBoundary_zero A)).elim
  | succ => exact Nat.succ_pos _

end BoundaryPresentation

theorem compact : Specs.IndexGeometry.TOP08.Triangulations.compact := by
  intro M cm
  by_cases e : M.model.boundary M = ∅
  · exact closed_pair M ⟨cm,e⟩
  rw [Assembly.boundary_eq] at e
  have pos := BoundaryPresentation.positive M.presentation e
  obtain ⟨B,hB,a,sur⟩ := BoundaryPresentation.face_exists M (n := M.dim - 1) (by omega)
  obtain ⟨V,K,b,reg⟩ := Assembly.closed B hB
  obtain ⟨c⟩ := TOP05.Collars.collars M
  obtain ⟨W,N,g,hg,_⟩ := relative M B hB a sur V K b reg c
  exact ⟨W,N,g,hg⟩

end IndexGeometry.TOP08.Triangulations

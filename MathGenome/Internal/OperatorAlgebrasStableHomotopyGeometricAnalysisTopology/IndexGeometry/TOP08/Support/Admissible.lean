import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Admissible
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PolyMetric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain

noncomputable section
open Classical Topology Filter Set SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.Admissibility
open Structures Geometry
variable {V : Type} {K : Structures.Complex V} {M : Space}

lemma open_range {n : ℕ} {U : Set (Euclidean n)} (ho : IsOpen U)
    (f : U → Euclidean n) (hc : Continuous f) (hi : Function.Injective f) :
    IsOpen (range f) := by
  cases n with
  | zero => exact isOpen_discrete _
  | succ n =>
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).toHomeomorph
    let d : ↥(e ⁻¹' U) → U := fun x => ⟨e x, x.property⟩
    have hd : Continuous d := (e.continuous.comp continuous_subtype_val).subtype_mk _
    have di : Function.Injective d := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
    have ds : Function.Surjective d := by
      intro y
      exact ⟨⟨e.symm y, by change e (e.symm _) ∈ U; simp⟩, Subtype.ext (e.apply_symm_apply _)⟩
    have h := (P202.InvarianceDomain.invarianceDomain _ (Nat.succ_pos n) _
      (ho.preimage e.continuous) (e.symm ∘ f ∘ d)
      (e.symm.continuous.comp (hc.comp hd)) (e.symm.injective.comp (hi.comp di))).2.1
    rw [range_comp, range_comp, ds.range_eq, image_univ] at h
    simpa using e.isOpenMap _ h

lemma interior_inj {U : Set (Euclidean M.dim)} (ho : IsOpen U)
    (f : U → M) (hc : Continuous f) (hi : Function.Injective f) (x : U) :
    M.model.IsInteriorPoint (f x) := by
  let c := extChartAt M.model (f x)
  let W := f ⁻¹' c.source
  have hw : IsOpen W := (isOpen_extChartAt_source _).preimage hc
  let D := Subtype.val '' W
  have hd : IsOpen D := ho.isOpenMap_subtype_val _ hw
  let d : D → U := fun y => ⟨y, by obtain ⟨z,_,hz⟩ := y.property; rw [← hz]; exact z.property⟩
  have dm (y : D) : d y ∈ W := by
    obtain ⟨z,hz,he⟩ := y.property
    rwa [show d y = z from Subtype.ext he.symm]
  have dc : Continuous d := continuous_subtype_val.subtype_mk _
  have di : Function.Injective d := fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h)
  have op := open_range hd (c ∘ f ∘ d)
    (continuousOn_extChartAt _ |>.comp_continuous (hc.comp dc) (fun y => dm y))
    (fun a b h => di (hi (c.injOn (dm a) (dm b) h)))
  rw [ModelWithCorners.isInteriorPoint_iff, mem_interior_iff_mem_nhds]
  apply mem_of_superset (op.mem_nhds ?_) (range_subset_iff.mpr (fun y => c.map_source (dm y)))
  exact ⟨⟨x, x, mem_extChartAt_source _, rfl⟩, rfl⟩

lemma move_interior (h : Triangulation K M) {x y : ↥(realization K)}
    (g : (V → ℝ) → V → ℝ) (gc : Continuous g) (gi : Function.Injective g)
    (ge : g y = x) (gm : ∀ᶠ z in 𝓝 y, g z.val ∈ realization K)
    (hy : M.model.IsInteriorPoint (h y)) : M.model.IsInteriorPoint (h x) := by
  let c := extChartAt M.model (h y)
  let b := h.symm ∘ c.symm
  have he : b (c (h y)) = y := by simp [b,c]
  have hb : ContinuousAt b (c (h y)) :=
    h.symm.continuous.continuousAt.comp (continuousAt_extChartAt_symm _)
  rw [ModelWithCorners.isInteriorPoint_iff, mem_interior_iff_mem_nhds] at hy
  rw [← he] at gm
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hy (hb.eventually gm))
  let d : U → ↥(realization K) := fun u => ⟨g (b u).val,(hu u.property).2⟩
  have bc : Continuous (fun u : U => b u) := h.symm.continuous.comp
    ((continuousOn_extChartAt_symm _).comp_continuous continuous_subtype_val
      (fun u => (hu u.property).1))
  have dc : Continuous d := (gc.comp (continuous_subtype_val.comp bc)).subtype_mk _
  have di : Function.Injective d := by
    intro u v huv
    have eq : g (b u).val = g (b v).val := congrArg Subtype.val huv
    exact Subtype.ext (c.symm.injOn (hu u.property).1 (hu v.property).1
      (h.symm.injective (Subtype.ext (gi eq))))
  let u : U := ⟨c (h y),hx⟩
  have e : d u = x := Subtype.ext (show g (b (c (h y))).val = x.val by rw [he,ge])
  simpa only [Function.comp_apply,e] using
    interior_inj (M := M) ho (h ∘ d) (h.continuous.comp dc) (h.injective.comp di) u

lemma face_mono {s t : Finset V} (hst : s ⊆ t) : faceSet s ⊆ faceSet t := by
  rintro x ⟨hp,hz,hs⟩
  exact ⟨hp,fun i hi => hz i (mt (@hst i) hi),
    (Finset.sum_subset hst (fun i _ hi => hz i hi)).symm.trans hs⟩

lemma positive_near {s : Finset V} {x : ↥(realization K)} (hp : ∀ i ∈ s, 0 < x.val i) :
    ∀ᶠ z in 𝓝 x, ∀ i ∈ s, 0 < z.val i := by
  apply s.finite_toSet.eventually_all.mpr
  intro i hi
  exact ((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually
    (lt_mem_nhds (hp i hi))

lemma translated (h : Triangulation K M) {s : Finset V} {x y : ↥(realization K)}
    (hx : x.val ∈ faceSet s) (hy : y.val ∈ faceSet s)
    (px : ∀ i ∈ s, 0 < x.val i) (py : ∀ i ∈ s, 0 < y.val i)
    (hi : M.model.IsInteriorPoint (h y)) : M.model.IsInteriorPoint (h x) := by
  let g := fun z : V → ℝ => z - y.val + x.val
  have gc : Continuous g := by unfold g; fun_prop
  have ge : g y.val = x.val := by simp [g]
  refine move_interior h g gc (fun _ _ e => sub_left_inj.mp (add_right_cancel e)) ge ?_ hi
  have pos : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, 0 < g z.val i := by
    apply s.finite_toSet.eventually_all.mpr
    intro i his
    exact ((continuous_apply i).comp (gc.comp continuous_subtype_val)).continuousAt.eventually
      (lt_mem_nhds (show 0 < g y.val i by rw [ge]; exact px i his))
  filter_upwards [pos,positive_near py] with z hz pz
  obtain ⟨t,ht,hzt⟩ := mem_iUnion₂.mp z.property
  have st : s ⊆ t := fun i iS => by
    by_contra hn
    exact (pz i iS).ne' (hzt.2.1 i hn)
  have xt := face_mono st hx
  have yt := face_mono st hy
  refine mem_iUnion₂.mpr ⟨t,ht,?_,?_,?_⟩
  · intro i
    by_cases iS : i ∈ s
    · exact (hz i iS).le
    simpa [g,hx.2.1 i iS,hy.2.1 i iS] using hzt.1 i
  · intro i it
    simp [g,hzt.2.1 i it,xt.2.1 i it,yt.2.1 i it]
  · simp only [g,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      xt.2.2,yt.2.2,hzt.2.2,sub_self,zero_add]

lemma convex_face (s : Finset V) : Convex ℝ (faceSet s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_,?_⟩
  · intro i hi
    simp [hx.2.1 i hi,hy.2.1 i hi]
  · simpa [Finset.sum_add_distrib,← Finset.mul_sum,hx.2.2,hy.2.2] using hab

lemma support_face (x : ↥(realization K)) :
    ∃ s ∈ K.faces, x.val ∈ faceSet s ∧ ∀ i ∈ s, 0 < x.val i := by
  obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp x.property
  refine ⟨t.filter (fun i => 0 < x.val i),K.down ht (Finset.filter_subset _ _),
    ⟨hx.1,?_,?_⟩,fun _ h => (Finset.mem_filter.mp h).2⟩
  · intro i hi
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨by_contra fun h => hn (hx.2.1 i h),
      (hx.1 i).lt_of_ne (Ne.symm hn)⟩)
  · exact (Finset.sum_filter_of_ne fun i _ hn => (hx.1 i).lt_of_ne hn.symm).trans hx.2.2

open scoped ContDiff in
theorem boundary_complex (h : Triangulation K M) :
    ∃ L : Structures.Complex V, L.faces ⊆ K.faces ∧
      ∀ x : ↥(realization K), x.val ∈ realization L ↔ h x ∈ M.model.boundary M := by
  let B := h ⁻¹' M.model.boundary M
  have closed : IsClosed B :=
    (M.model.isClosed_boundary (M := M) (n := ∞) (by simp)).preimage h.continuous
  let L : Structures.Complex V := {
    faces := {s ∈ K.faces | ∀ y : ↥(realization K), y.val ∈ faceSet s → y ∈ B}
    empty := ⟨K.empty,fun y hy => by simpa using hy.2.2⟩
    down := fun ht hst => ⟨K.down ht.1 hst,fun y hy => ht.2 y (face_mono hst hy)⟩
    finiteStar := fun v => (K.finiteStar v).subset fun _ h => ⟨h.1.1,h.2⟩ }
  refine ⟨L,fun _ h => h.1,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
    exact hs.2 x hx
  intro hb
  obtain ⟨s,hs,hx,px⟩ := support_face x
  refine mem_iUnion₂.mpr ⟨s,⟨hs,?_⟩,hx⟩
  intro y hy
  rw [← closed.closure_eq,Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono (s := openSegment ℝ x.val y.val) _
    (segment_subset_closure_openSegment (right_mem_segment ℝ x.val y.val))
  intro z hz
  have hz' := (convex_face s).segment_subset hx hy (openSegment_subset_segment _ _ _ hz)
  let w : ↥(realization K) := ⟨z,mem_iUnion₂.mpr ⟨s,hs,hz'⟩⟩
  refine ⟨w,?_,rfl⟩
  apply (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mpr
  intro hi
  apply (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).mp hb
  refine translated h hx hz' px ?_ hi
  intro i his
  change 0 < z i
  obtain ⟨a,b,ha,hb',_,rfl⟩ := hz
  exact add_pos_of_pos_of_nonneg (mul_pos ha (px i his)) (mul_nonneg hb'.le (hy.1 i))

lemma chart_piece (h : Triangulation K M) (x : ↥(realization K))
    {D : Set ↥(realization K)} (hd : D ∈ 𝓝 x) :
    ∃ U : Set (Euclidean M.dim), IsOpen U ∧ U.Nonempty ∧
      ∃ f : U → ↥(realization K), Continuous f ∧ Function.Injective f ∧ ∀ u, f u ∈ D := by
  let c := extChartAt M.model (h x)
  let b := h.symm ∘ c.symm
  have he : b (c (h x)) = x := by simp [b,c]
  have hb : ContinuousAt b (c (h x)) :=
    h.symm.continuous.continuousAt.comp (continuousAt_extChartAt_symm _)
  rw [← he] at hd
  obtain ⟨W,hw,hm⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (extChartAt_target_mem_nhdsWithin (I := M.model) (h x))
  let U := interior (W ∩ b ⁻¹' D) ∩ interior (range M.model)
  have um : U ⊆ c.target := fun _ hu => hm ⟨(interior_subset hu.1).1,interior_subset hu.2⟩
  refine ⟨U,isOpen_interior.inter isOpen_interior,?_,fun u => b u,?_,?_,
    fun u => (interior_subset u.property.1).2⟩
  · apply mem_closure_iff_nhds.mp (M.model.range_subset_closure_interior
      (show c (h x) ∈ range M.model from ⟨_,rfl⟩))
    exact interior_mem_nhds.mpr (inter_mem hw (hb.preimage_mem_nhds hd))
  · exact h.symm.continuous.comp ((continuousOn_extChartAt_symm _).comp_continuous
      continuous_subtype_val (fun u => um u.property))
  · exact fun u v huv => Subtype.ext (c.symm.injOn (um u.property) (um v.property)
      (h.symm.injective huv))

def coords (s : Finset V) (x : V → ℝ) := fun i : ↥s => x i.val

lemma sum_coords {s : Finset V} {x : V → ℝ} (hx : x ∈ faceSet s) :
    ∑ i, coords s x i = 1 :=
  (s.sum_attach x).trans hx.2.2

lemma coords_inj {s : Finset V} : InjOn (coords s) (faceSet s) := by
  intro x hx y hy he
  ext i
  by_cases hi : i ∈ s
  · exact congrFun he ⟨i,hi⟩
  rw [hx.2.1 i hi,hy.2.1 i hi]

lemma bary {s : Finset V} (hs : s.Nonempty) :
    ∃ x ∈ faceSet s, ∀ i ∈ s, 0 < x i := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  refine ⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0,⟨?_,?_,?_⟩,?_⟩
  · intro i; dsimp; split <;> positivity
  · intro i hi; simp [hi]
  · rw [Finset.sum_congr rfl (g := fun _ => (s.card : ℝ)⁻¹)
      (fun i hi => ite_eq_left hi)]
    simp [hp.ne']
  · intro i hi; simp [hi,hp]

lemma pure (h : Triangulation K M)
    (sm : SmoothTriangulation (patches M.presentation.smoothStructure.val) K h)
    (s : Finset V) (hs : s ∈ K.faces) (hn : s.Nonempty)
    (maximal : ∀ t ∈ K.faces, s ⊆ t → t = s) : s.card = M.dim + 1 := by
  obtain ⟨z,hz,pz⟩ := bary hn
  let x : ↥(realization K) := ⟨z,mem_iUnion₂.mpr ⟨s,hs,hz⟩⟩
  have near : ∀ᶠ y in 𝓝 x, y.val ∈ faceSet s := by
    filter_upwards [positive_near (x := x) pz] with y hy
    obtain ⟨t,ht,hyt⟩ := mem_iUnion₂.mp y.property
    have st : s ⊆ t := fun i hi => by
      by_contra hh
      exact (hy i hi).ne' (hyt.2.1 i hh)
    rwa [← maximal t ht st]
  obtain ⟨_,_,_,g,_,hi,_⟩ := sm s hs _
    ⟨_,M.compatible (chart_mem_atlas _ (h x)),rfl⟩ x hz (mem_chart_source _ _)
  let A : (↥s → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v i
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum] }
  have ar : LinearMap.range A = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨a • coords s z,by rw [map_smul,show A (coords s z) = 1 from sum_coords hz]; simp⟩
  let d := fderiv ℝ g (coords s z)
  let L := d.toLinearMap.domRestrict (LinearMap.ker A)
  have li : Function.Injective L := fun u v e => Subtype.ext (hi u.property v.property e)
  obtain ⟨U,ho,hu,f,hc,hf,hm⟩ := chart_piece h x near
  let r := fun u : U => coords s (f u).val - coords s z
  have hr (u : U) : r u ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker]
    unfold r
    rw [map_sub,show A (coords s (f u).val) = 1 from sum_coords (hm u),
      show A (coords s z) = 1 from sum_coords hz,sub_self]
  have rc : Continuous r := (continuous_pi fun i : ↥s => (continuous_apply i.val).comp (continuous_subtype_val.comp hc)).sub continuous_const
  have op := open_range ho (d ∘ r) (d.continuous.comp rc) (by
    intro u v e
    have eq : r u = r v := hi (hr u) (hr v) e
    exact hf (Subtype.ext (coords_inj (hm u) (hm v) (sub_left_inj.mp eq))))
  have lr : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    obtain ⟨u,hu⟩ := hu
    exact ⟨_,interior_maximal (show range (d ∘ r) ⊆ ↑(LinearMap.range L) from range_subset_iff.mpr fun v => ⟨⟨r v,hr v⟩,rfl⟩)
      op (mem_range_self (f := d ∘ r) ⟨u,hu⟩)⟩
  have e := LinearMap.finrank_range_of_inj li
  rw [lr] at e
  have a := A.finrank_range_add_finrank_ker
  rw [ar] at a
  simp [Euclidean] at e a
  omega

abbrev R (S : Finset V) (x : ↥(realization K)) := coords S x.val

lemma contR (S : Finset V) : Continuous (R (K := K) S) :=
  continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val

/-- Finite coordinates exist even when there are infinitely many unused labels.
On a compact realization they give the original topology. -/
lemma finite_coordinates (fin : K.faces.Finite) [CompactSpace ↥(realization K)] :
    ∃ S : Finset V, (∀ s ∈ K.faces, s ⊆ S) ∧ Topology.IsEmbedding (R (K := K) S) := by
  let S := fin.toFinset.biUnion id
  have hs : ∀ s ∈ K.faces, s ⊆ S := fun s h i hi =>
    Finset.mem_biUnion.mpr ⟨s,fin.mem_toFinset.mpr h,hi⟩
  refine ⟨S,hs,((contR (K := K) S).isClosedEmbedding ?_).isEmbedding⟩
  intro x y h
  obtain ⟨s,hx,hxs⟩ := mem_iUnion₂.mp x.property
  obtain ⟨t,hy,hyt⟩ := mem_iUnion₂.mp y.property
  exact Subtype.ext (coords_inj (face_mono (hs s hx) hxs) (face_mono (hs t hy) hyt) h)

lemma dist_face {S s : Finset V} (hs : s ⊆ S) {x y : V → ℝ}
    (hx : x ∈ faceSet s) (hy : y ∈ faceSet s) :
    dist (coords S x) (coords S y) = dist (coords s x) (coords s y) := by
  apply le_antisymm <;> apply (dist_pi_le_iff dist_nonneg).mpr
  · intro i
    by_cases hi : i.val ∈ s
    · exact dist_le_pi_dist (coords s x) (coords s y) ⟨_,hi⟩
    simp [coords,hx.2.1 _ hi,hy.2.1 _ hi,dist_nonneg]
  · exact fun i => dist_le_pi_dist (coords S x) (coords S y) ⟨_,hs i.property⟩

lemma closed_face (s : Finset V) : IsClosed (faceSet s) := by
  unfold faceSet
  simp only [ofPred_and,ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    ((isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))

def Bounds (S : Finset V) (w : ↥(realization K) → Euclidean M.dim) (C : ℝ)
    (y z : ↥(realization K)) : Prop :=
  dist (R S y) (R S z) ≤ C * dist (w y) (w z) ∧ dist (w y) (w z) ≤ C * dist (R S y) (R S z)

lemma per_face (h : Triangulation K M)
    (sm : SmoothTriangulation (patches M.presentation.smoothStructure.val) K h)
    {a : Patch M (Euclidean M.dim)} (ha : a ∈ patches M.presentation.smoothStructure.val)
    {x : ↥(realization K)} (hx : h x ∈ a.dom)
    {S s : Finset V} (hs : s ∈ K.faces) (hS : s ⊆ S) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ p in 𝓝 (x,x),
      p.1.val ∈ faceSet s → p.2.val ∈ faceSet s →
      Bounds (M := M) S (a.coord ∘ h) C p.1 p.2 := by
  by_cases hxs : x.val ∈ faceSet s
  · obtain ⟨U,ho,hu,g,hg,hi,he⟩ := sm s hs a ha x hxs hx
    let d := fderiv ℝ g (R s x)
    let A : (↥s → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ i, v i
        map_add' := by intros; simp [Finset.sum_add_distrib]
        map_smul' := by intros; simp [Finset.mul_sum] }
    obtain ⟨c,hc,low⟩ := PolyMetric.lower_linear (LinearMap.ker A) d hi
    obtain ⟨T,ht,app⟩ := ((hg.contDiffAt (ho.mem_nhds hu)).hasStrictFDerivAt (by simp)
      ).approximates_deriv_on_nhds (c := ⟨c/2,by positivity⟩) (Or.inr (by change 0 < c/2; positivity))
    have near : ∀ᶠ y in 𝓝 x, R s y ∈ U ∩ T :=
      (contR s).continuousAt.preimage_mem_nhds (inter_mem (ho.mem_nhds hu) ht)
    filter_upwards [eventually_ge_atTop ((c/2)⁻¹),eventually_ge_atTop (‖d‖ + c/2)] with C hC hD
    filter_upwards [continuousAt_fst.eventually near,continuousAt_snd.eventually near] with p py pz
    intro hy hz
    have e := app _ py.2 _ pz.2
    change ‖g (R s p.1) - g (R s p.2) - d (R s p.1 - R s p.2)‖ ≤ c/2 * ‖R s p.1 - R s p.2‖ at e
    have l := low (R s p.1 - R s p.2) (by
      rw [LinearMap.mem_ker,map_sub,show A (R s p.1) = 1 from sum_coords hy,
        show A (R s p.2) = 1 from sum_coords hz,sub_self])
    unfold Bounds R
    simp only [Function.comp_apply,dist_face hS hy hz,← (he _ hy py.1).2,← (he _ hz pz.1).2,dist_eq_norm]
    change ‖R s p.1 - R s p.2‖ ≤ C * ‖g (R s p.1) - g (R s p.2)‖ ∧
      ‖g (R s p.1) - g (R s p.2)‖ ≤ C * ‖R s p.1 - R s p.2‖
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
      rw [← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < c/2)]
      linarith [abs_le.mp ((abs_norm_sub_norm_le _ _).trans e)]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      rw [add_mul]
      linarith [d.le_opNorm (R s p.1 - R s p.2),norm_sub_norm_le _ _ |>.trans e]
  · refine Eventually.of_forall fun C => ?_
    filter_upwards [(continuous_subtype_val.comp continuous_fst).continuousAt.eventually
      ((closed_face s).isOpen_compl.mem_nhds hxs)] with p hp
    exact fun h => False.elim (hp h)

lemma line_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {x y : E} (g : ℝ → F) (hc : ContinuousOn g (Icc 0 1)) (C : ℝ)
    (step : ∀ a ∈ Ico (0:ℝ) 1, ∀ᶠ b in 𝓝[>] a, dist (g a) (g b) ≤
      C * dist (AffineMap.lineMap x y a) (AffineMap.lineMap x y b)) :
    dist (g 0) (g 1) ≤ C * dist x y := by
  let D := {t : ℝ | dist (g 0) (g t) ≤ C * (t * dist x y)}
  have cl : IsClosed (D ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le (continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc))
      (continuousOn_const.mul (continuousOn_id.mul continuousOn_const))
  have h : 1 ∈ D := by
    apply cl.mem_of_ge_of_forall_exists_gt (by simp [D]) zero_le_one
    rintro a ⟨ha,hat⟩
    obtain ⟨b,hb,hab,hb1⟩ := ((step a hat).and
      (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hat.2)) :
        ∀ᶠ b in 𝓝[>] a, b ∈ Ioi a ∧ b < 1)).exists
    refine ⟨b,?_,hab,hb1.le⟩
    rw [dist_lineMap_lineMap,Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr hab)] at hb
    change dist (g 0) (g a) ≤ _ at ha
    change dist (g 0) (g b) ≤ _
    linarith [dist_triangle (g 0) (g a) (g b)]
  simpa [D] using h

lemma incident (fin : K.faces.Finite) (x : ↥(realization K)) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ K.faces, y.val ∈ faceSet s → x.val ∈ faceSet s := by
  rw [fin.eventually_all]
  intro s _
  by_cases hs : x.val ∈ faceSet s
  · exact Eventually.of_forall fun _ _ => hs
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    ((closed_face s).isOpen_compl.mem_nhds hs)] with y hy
  exact fun h => False.elim (hy h)

lemma inverse_bound (fin : K.faces.Finite) (h : Triangulation K M)
    (c : ModelChart M.dim M.kind M) {x : ↥(realization K)} (hx : h x ∈ c.source)
    (S : Finset V) (C : ℝ) {D : Set ↥(realization K)} (hd : D ∈ 𝓝 x)
    (bound : ∀ y ∈ D, ∀ z ∈ D, ∀ s ∈ K.faces, y.val ∈ faceSet s → z.val ∈ faceSet s →
      dist (R S y) (R S z) ≤ C * dist (c (h y)).val (c (h z)).val) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (R S y) (R S z) ≤ C * dist (c (h y)).val (c (h z)).val := by
  let e := c.extend M.model
  let w := e ∘ h
  let b := h.symm ∘ e.symm
  have ex : h x ∈ e.source := by rwa [show e.source = c.source from c.extend_source]
  have bx : b (w x) = x := by simp only [b,w,Function.comp_apply,e.left_inv ex,h.symm_apply_apply]
  have bc : ContinuousAt b (w x) := h.symm.continuous.continuousAt.comp
    (c.continuousAt_extend_symm (I := M.model) hx)
  obtain ⟨W,hw,hm⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (c.extend_target_mem_nhdsWithin (I := M.model) hx)
  have bd : b ⁻¹' D ∈ 𝓝 (w x) := bc.preimage_mem_nhds (by rwa [bx])
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (show W ∈ 𝓝 (w x) from hw) bd)
  let T := Metric.ball (w x) r ∩ range M.model
  have cv : Convex ℝ T := (convex_ball _ _).inter M.model.convex_range
  have tm : T ⊆ e.target := fun _ ht => hm ⟨(sub ht.1).1,ht.2⟩
  have wc : ContinuousAt w x := (c.continuousAt_extend (I := M.model) hx).comp h.continuous.continuousAt
  refine ⟨_,inter_mem (h.continuous.continuousAt.preimage_mem_nhds
    (c.extend_source_mem_nhds (I := M.model) hx))
    (wc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  let l := (AffineMap.lineMap (w y) (w z) : ℝ → Euclidean M.dim)
  have lc : Continuous l := (AffineMap.lineMap (w y) (w z) : ℝ →ᵃ[ℝ] _).continuous_of_finiteDimensional
  have lm : MapsTo l (Icc 0 1) T := fun _ ht =>
    cv.segment_subset ⟨hy',⟨_,rfl⟩⟩ ⟨hz',⟨_,rfl⟩⟩ (lineMap_mem_segment ℝ _ _ ht)
  let u := b ∘ l
  have uc : ContinuousOn u (Icc 0 1) := h.symm.continuous.comp_continuousOn
    (c.continuousOn_extend_symm.comp lc.continuousOn (fun _ ht => tm (lm ht)))
  have ud (t) (ht : t ∈ Icc (0:ℝ) 1) : u t ∈ D := (sub (lm ht).1).2
  have eq (t) (ht : t ∈ Icc (0:ℝ) 1) : (c (h (u t))).val = l t := by
    rw [← M.inclusion]
    change e (h (h.symm (e.symm (l t)))) = _
    rw [h.apply_symm_apply,e.right_inv (tm (lm ht))]
  have step := line_bound (x := w y) (y := w z) (R S ∘ u)
    ((contR S).comp_continuousOn uc) C
  have aux : dist (R S (u 0)) (R S (u 1)) ≤ C * dist (w y) (w z) := by
    apply step
    intro a ha
    have hat := Ico_subset_Icc_self ha
    have na : Icc (0:ℝ) 1 ∈ 𝓝[>] a :=
      mem_of_superset (Icc_mem_nhdsGT ha.2) (Icc_subset_Icc_left ha.1)
    have ua : Tendsto u (𝓝[>] a) (𝓝 (u a)) :=
      (uc a hat).mono_left (nhdsWithin_le_of_mem na)
    filter_upwards [ua.eventually (incident fin _),na] with t ht ht'
    obtain ⟨s,hs,hst⟩ := mem_iUnion₂.mp (u t).property
    have H := bound _ (ud a hat) _ (ud t ht') s hs (ht s hs hst) hst
    rw [eq _ hat,eq _ ht'] at H
    exact H
  have ey : u 0 = y := by simp [u,l,b,w,e.left_inv (show h y ∈ e.source from hy)]
  have ez : u 1 = z := by simp [u,l,b,w,e.left_inv (show h z ∈ e.source from hz)]
  rw [ey,ez] at aux
  rw [← M.inclusion,← M.inclusion]
  exact aux

def dropTo (S t : Finset V) (j : V) (y : V → ℝ) (i : V) : ℝ :=
  (if i ∈ t then y i else 0) + if i = j then ∑ k ∈ S \ t, y k else 0

lemma drop_fixed (S t : Finset V) (j : V) {x : V → ℝ} (hx : x ∈ faceSet t) :
    dropTo S t j x = x := by
  have e : ∑ k ∈ S \ t, x k = 0 :=
    Finset.sum_eq_zero fun k hk => hx.2.1 k (Finset.mem_sdiff.mp hk).2
  ext i
  by_cases hi : i ∈ t
  · simp [dropTo,e,hi]
  simp [dropTo,e,hi,hx.2.1 i hi]

lemma drop_face {S s t : Finset V} {j : V} (hs : s ⊆ S) (ht : t ⊆ S)
    (js : j ∈ s) (jt : j ∈ t) {y : V → ℝ} (hy : y ∈ faceSet s) :
    dropTo S t j y ∈ faceSet s ∩ faceSet t := by
  let q := dropTo S t j y
  have hp (i : V) : 0 ≤ q i := by
    unfold q dropTo
    apply add_nonneg
    · split; exact hy.1 i; exact le_rfl
    · split; exact Finset.sum_nonneg fun k _ => hy.1 k; exact le_rfl
  have hz (i : V) (hi : i ∉ s) : q i = 0 := by
    simp [q,dropTo,hy.2.1 i hi,show i ≠ j from fun e => hi (e.symm ▸ js)]
  have hw (i : V) (hi : i ∉ t) : q i = 0 := by
    simp [q,dropTo,hi,show i ≠ j from fun e => hi (e.symm ▸ jt)]
  have sum : ∑ i ∈ S, q i = 1 := by
    unfold q dropTo
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_ite_eq' S j,
      ite_eq_left (ht jt),show S.filter (· ∈ t) = t by ext; simp; grind]
    rw [add_comm,Finset.sum_sdiff ht]
    exact (face_mono hs hy).2.2
  exact ⟨⟨hp,hz,(Finset.sum_subset hs fun i _ h => hz i h).trans sum⟩,
    ⟨hp,hw,(Finset.sum_subset ht fun i _ h => hw i h).trans sum⟩⟩

lemma drop_dist (S t : Finset V) {j : V} (jt : j ∈ t)
    {y z : V → ℝ} (hz : z ∈ faceSet t) :
    dist (coords S y) (coords S (dropTo S t j y)) ≤
      (S.card + 1 : ℝ) * dist (coords S y) (coords S z) := by
  let d := dist (coords S y) (coords S z)
  have hd : 0 ≤ d := dist_nonneg
  have h (i : V) (hi : i ∈ S) (ht : i ∉ t) : ‖y i‖ ≤ d := by
    have b := dist_le_pi_dist (coords S y) (coords S z) ⟨i,hi⟩
    simpa [coords,hz.2.1 i ht] using b
  refine (dist_pi_le_iff (by positivity)).mpr ?_
  rintro ⟨i,hi⟩
  change dist (y i) (dropTo S t j y i) ≤ _ * d
  by_cases ij : i = j
  · subst i
    simp only [dropTo,ite_eq_left jt,ite_true,dist_self_add_right]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => d) (fun k hk =>
      h k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hd
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
      (by linarith)
  by_cases it : i ∈ t
  · simp [dropTo,it,ij]; positivity
  simpa [dropTo,it,ij] using (h i hi it).trans
    (le_mul_of_one_le_left hd (show 1 ≤ (S.card : ℝ) + 1 by simp))

lemma drop_near (fin : K.faces.Finite) (S : Finset V) (j : V) {x : ↥(realization K)}
    {D : Set ↥(realization K)} (hd : D ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K.faces, x.val ∈ faceSet t →
      ∀ u : ↥(realization K), u.val = dropTo S t j y.val → u ∈ D := by
  rw [fin.eventually_all]
  intro t _
  by_cases ht : x.val ∈ faceSet t
  · rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,mem_comap] at hd
    obtain ⟨A,ha,hm⟩ := hd
    have hc : Continuous (dropTo S t j) := by
      apply continuous_pi
      intro i
      unfold dropTo
      split_ifs <;> fun_prop
    rw [← drop_fixed S t j ht] at ha
    filter_upwards [(hc.comp continuous_subtype_val).continuousAt.eventually ha] with y hy
    intro _ u hu
    apply hm
    exact show u.val ∈ A by rw [hu]; exact hy
  exact Eventually.of_forall fun _ h => False.elim (ht h)

lemma forward_bound {E : Type} [PseudoMetricSpace E] (fin : K.faces.Finite)
    (w : ↥(realization K) → E) (S : Finset V) (hS : ∀ s ∈ K.faces, s ⊆ S)
    {C : ℝ} (hc : 0 < C) {x : ↥(realization K)} {D : Set ↥(realization K)} (hd : D ∈ 𝓝 x)
    (bound : ∀ y ∈ D, ∀ z ∈ D, ∀ s ∈ K.faces, y.val ∈ faceSet s → z.val ∈ faceSet s →
      dist (w y) (w z) ≤ C * dist (R S y) (R S z)) :
    ∃ U ∈ 𝓝 x, ∃ B : ℝ, 0 < B ∧ ∀ y ∈ U, ∀ z ∈ U,
      dist (w y) (w z) ≤ B * dist (R S y) (R S z) := by
  obtain ⟨r,_,hr,pr⟩ := support_face x
  obtain ⟨j,hj⟩ : r.Nonempty := by
    by_contra! hh
    simpa [hh] using hr.2.2
  have mem (s : Finset V) (hs : x.val ∈ faceSet s) : j ∈ s := by
    by_contra hn
    exact (pr j hj).ne' (hs.2.1 j hn)
  refine ⟨_,inter_mem hd ((incident fin x).and (drop_near fin S j hd)),
    C * (2 * (S.card + 1 : ℝ) + 1),by positivity,?_⟩
  rintro y ⟨hy,iy,dy⟩ z ⟨hz,iz,_⟩
  obtain ⟨s,hs,hys⟩ := mem_iUnion₂.mp y.property
  obtain ⟨t,ht,hzt⟩ := mem_iUnion₂.mp z.property
  have jt := mem t (iz t ht hzt)
  have hu := drop_face (hS s hs) (hS t ht) (mem s (iy s hs hys)) jt hys
  let u : ↥(realization K) := ⟨dropTo S t j y.val,mem_iUnion₂.mpr ⟨s,hs,hu.1⟩⟩
  have ud : u ∈ D := dy t ht (iz t ht hzt) u rfl
  refine (dist_triangle _ (w u) _).trans ((add_le_add
    (bound y hy u ud s hs hys hu.1) (bound u ud z hz t ht hu.2 hzt)).trans ?_)
  rw [← mul_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have h := dist_triangle (R S u) (R S y) (R S z)
  rw [dist_comm (R S u) (R S y)] at h
  have e : dist (R S y) (R S u) ≤ (S.card + 1 : ℝ) * dist (R S y) (R S z) :=
    drop_dist S t jt hzt
  linarith

theorem smooth_admissible : Specs.IndexGeometry.TOP08.Admissibility.smooth_admissible := by
  intro V K fin M _ h sm
  refine ⟨pure h sm,?_,boundary_complex h⟩
  intro S hS r a ha x hx
  have pieces : ∀ᶠ C : ℝ in atTop, ∀ s ∈ K.faces, ∀ᶠ p in 𝓝 (x,x),
      p.1.val ∈ faceSet s → p.2.val ∈ faceSet s →
        Bounds (M := M) S (a.coord ∘ h) C p.1 p.2 :=
    fin.eventually_all.mpr fun s hs => per_face h sm ha hx hs (hS s hs)
  obtain ⟨C,hC,hp⟩ := ((eventually_gt_atTop 0).and pieces).exists
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp (fin.eventually_all.mpr hp)
  have bound : ∀ y ∈ A ∩ B, ∀ z ∈ A ∩ B, ∀ s ∈ K.faces,
      y.val ∈ faceSet s → z.val ∈ faceSet s → Bounds (M := M) S (a.coord ∘ h) C y z :=
    fun y hy z hz => hab (show (y,z) ∈ A ×ˢ B from ⟨hy.1,hz.2⟩)
  obtain ⟨U,hU,L,hL,up⟩ := forward_bound fin (a.coord ∘ h) S hS hC (inter_mem hA hB)
    (fun y hy z hz s hs ys zs => (bound y hy z hz s hs ys zs).2)
  obtain ⟨c,_,rfl⟩ := ha
  obtain ⟨W,hW,lo⟩ := inverse_bound fin h c hx S C (inter_mem hA hB)
    (fun y hy z hz s hs ys zs => (bound y hy z hz s hs ys zs).1)
  refine ⟨W ∩ U,inter_mem hW hU,C⁻¹,L,inv_pos.mpr hC,hL,?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  exact ⟨(inv_mul_le_iff₀ hC).mpr (lo y hy z hz),up y hy' z hz'⟩

end IndexGeometry.TOP08.Admissibility

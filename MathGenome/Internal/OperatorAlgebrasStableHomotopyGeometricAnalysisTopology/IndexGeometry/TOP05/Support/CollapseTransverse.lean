import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Tube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CollapseNormalModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CollapseTransverse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
open Set Filter Topology Bundle JointTopology
open scoped OnePoint Topology unitInterval
namespace IndexGeometry.TOP05.Transverse
open CollapseSpec Transport Thom
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {A : Normal L X} {D : Normal B Y}

theorem zero_iff (V : PlaneBundle ℝ L) (n : V.Metric) (x : L) (v : V.Fiber x) :
    V.point x v ∈ zeros V n ↔ v = 0 := by
  let m := n (V.rank x)
  let y : Level V.rank (V.rank x) := ⟨x,rfl⟩
  change Real.sqrt (m.inner y v v) = 0 ↔ v = 0
  constructor
  · intro h
    by_contra hv
    exact (Real.sqrt_pos.mpr (m.pos y v hv)).ne' h
  rintro rfl
  have e := m.smul y 0 0 0
  simp only [zero_smul,zero_mul] at e
  rw [e,Real.sqrt_zero]

theorem tube_zeros (a : Tube A) (n : A.P.Metric) :
    a.j '' zeros A.P n = range A.i := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [← point_vector A.P z] at hz ⊢
    rw [(zero_iff _ _ _ _).mp hz,a.zero]
    exact mem_range_self _
  rintro ⟨x,rfl⟩
  exact ⟨_,(zero_iff A.P n x _).mpr rfl,a.zero x⟩

lemma map_core_preimage {U V : Type} (f : U → V) (K : Set V) :
    OnePoint.map f ⁻¹' (OnePoint.some '' K) = OnePoint.some '' (f ⁻¹' K) := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp
  | coe x => simp

theorem square_zeros (s : Square A D) (a : Tube A) (d : Tube D)
    (n : A.P.Metric) (m : D.P.Metric) :
    OnePoint.map s.f ⁻¹' (OnePoint.some '' (d.j '' zeros D.P m)) =
      OnePoint.some '' (a.j '' zeros A.P n) := by
  rw [map_core_preimage,tube_zeros,tube_zeros,s.cart]

lemma linear_point (s : Square A D) (x : L) (v : A.P.Fiber x) :
    s.linear (A.P.point x v) = D.P.point (s.g x) (s.normal x v) := rfl

theorem linear_zeros (s : Square A D) (n : A.P.Metric) (m : D.P.Metric) :
    s.linear ⁻¹' zeros D.P m = zeros A.P n := by
  ext z
  rw [← point_vector A.P z,mem_preimage,linear_point,zero_iff,zero_iff]
  exact (s.normal _).map_eq_zero_iff

theorem square_core (s : Square A D) (n : A.P.Metric) (m : D.P.Metric) :
    OnePoint.map s.linear ⁻¹' coreImage D.P m = coreImage A.P n := by
  change OnePoint.map s.linear ⁻¹' (OnePoint.some '' zeros D.P m) = _
  rw [map_core_preimage,linear_zeros s n m]
  rfl

def identity (A : Normal L X) : Square A A where
  f := ContinuousMap.id _
  g := ContinuousMap.id _
  smooth := by
    intro x
    exact SmoothManifolds.manifoldContDiff_id _ _ A.T.smoothStructure.property.1 x
  smoothBase := by
    intro x
    exact SmoothManifolds.manifoldContDiff_id _ _ A.S.smoothStructure.property.1 x
  comm _ := rfl
  cart := rfl
  df _ := LinearMap.id
  diff := by
    intro x v h k r hr hk
    have he : h = k := Subtype.ext (hr.symm.trans hk)
    rw [he]; rfl
  normal _ := LinearEquiv.refl _ _
  induced _ _ := rfl

lemma identity_linear (A : Normal L X) : (identity A).linear = id :=
  funext (point_vector A.P)

theorem independence_of_comparison (h : Expected.comparison) : Expected.independence := by
  intro L X _ _ _ _ A a d n
  obtain ⟨u,l,hu,hl,_,_,_,_,hc⟩ := h (identity A) a d n n
  rw [hu,hl,identity_linear,OnePoint.map_id] at hc
  change InCharts A.P n A.P a.j d.j (OnePoint.map id) id at hc
  rwa [OnePoint.map_id] at hc

lemma scale_point (P : PlaneBundle ℝ L) (r : ℝ) (x : L) (v : P.Fiber x) :
    fiberScale P r (P.point x v) = P.point x (r • v) := rfl

lemma scale_cont (P : PlaneBundle ℝ L) :
    Continuous (fun z : ℝ × P.Total => fiberScale P z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨r,k,w⟩
  let V := P.part k
  have op := (IsOpenEmbedding.id (X := ℝ)).prodMap
    (IsOpenEmbedding.sigmaMk («σ» := fun i => (P.part i).Total) (i := k))
  apply (op.continuousAt_iff (g := fun z : ℝ × P.Total => fiberScale P z.1 z.2) (x := (r,w))).mp
  apply (continuous_sigmaMk (i := k) («σ» := fun i => (P.part i).Total)).continuousAt.comp (f := fun z : ℝ × V.Total =>
    (⟨z.2.proj,z.1 • z.2.snd⟩ : V.Total))
  rw [FiberBundle.continuousAt_totalSpace]
  let e := trivializationAt V.F V.E w.proj
  have hw : w ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  refine ⟨((FiberBundle.continuous_proj V.F V.E).comp continuous_snd).continuousAt,?_⟩
  have hc := e.continuousOn.continuousAt (e.open_source.mem_nhds hw)
  apply (continuousAt_fst.smul (hc.comp continuousAt_snd).snd).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.preimage_mem_nhds (e.open_source.mem_nhds hw)] with z hz
  exact map_smul (e.continuousLinearEquivAt ℝ z.2.proj (e.mem_source.mp hz)) z.1 z.2.snd

lemma zero_cont (a : Tube A) : Continuous (fun x => A.P.point x 0) := by
  apply a.op.isInducing.continuous_iff.mpr
  simpa only [Function.comp_def,a.zero] using A.i.continuous

lemma linear_scale (s : Square A D) (r : ℝ) (z : A.P.Total) :
    s.linear (fiberScale A.P r z) = fiberScale D.P r (s.linear z) := by
  rw [← point_vector A.P z,scale_point,linear_point,linear_point,scale_point,map_smul]

lemma scale_inverse (P : PlaneBundle ℝ L) {r : ℝ} (h : r ≠ 0) (z : P.Total) :
    fiberScale P r⁻¹ (fiberScale P r z) = z := by
  rw [← point_vector P z,scale_point,scale_point,inv_smul_smul₀ h]

lemma scale_zero (P : PlaneBundle ℝ L) (z : P.Total) :
    fiberScale P 0 z = P.point (P.proj z) 0 := by
  rw [← point_vector P z,scale_point,zero_smul]
  rfl

/-- Scale a target compactum away from the image of the frontier of a relatively
compact neighborhood of the source zero section. Connected rays then stay inside. -/
lemma homogeneous_proper [CompactSpace L] (P : PlaneBundle ℝ L) (Q : PlaneBundle ℝ B)
    [T2Space P.Total] [LocallyCompactSpace P.Total] [T2Space Q.Total]
    (n : P.Metric) (m : Q.Metric) (f : P.Total → Q.Total)
    (hc : Continuous f) (cz : Continuous (fun x => P.point x 0))
    (hzf : f ⁻¹' zeros Q m = zeros P n)
    (hsf : ∀ t z, f (fiberScale P t z) = fiberScale Q t (f z)) :
    Tendsto f (coclosedCompact P.Total) (coclosedCompact Q.Total) := by
  obtain ⟨U,ho,hz,hk⟩ := exists_isOpen_superset_and_isCompact_closure
    (isCompact_range cz)
  have hf : IsCompact (f '' frontier U) :=
    (hk.of_isClosed_subset isClosed_frontier frontier_subset_closure).image hc
  apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
  rintro K ⟨hcl,hK⟩
  obtain ⟨R,W,hR,_,h0,hW,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) hK
    (hf.isClosed.isOpen_compl.preimage (scale_cont Q)) (by
      rintro ⟨t,y⟩ ⟨ht,_⟩ ⟨z,hfront,he⟩
      change t = 0 at ht
      change f z = fiberScale Q t y at he
      rw [ht,scale_zero] at he
      have h : z ∈ zeros P n := by
        rw [← hzf,mem_preimage,he,zero_iff]
      rw [← point_vector P z] at h
      apply hfront.2
      rw [ho.interior_eq,← point_vector P z,(zero_iff _ _ _ _).mp h]
      exact hz (mem_range_self _))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hR.mem_nhds (h0 (mem_singleton 0)))
  let b := r/2
  have hb : 0 < b := half_pos hr
  have cp : Continuous (fiberScale P b⁻¹) :=
    (scale_cont P).comp (continuous_const.prodMk continuous_id)
  apply IsCompact.compl_mem_coclosedCompact_of_isClosed
    ((hk.image cp).of_isClosed_subset (hcl.preimage hc) ?_) (hcl.preimage hc)
  intro z hzK
  refine ⟨fiberScale P b z,subset_closure ?_,scale_inverse _ hb.ne' z⟩
  have c : Continuous (fun t => fiberScale P t z) :=
    (scale_cont P).comp (continuous_id.prodMk continuous_const)
  have path := isPreconnected_Icc.image _ (c.continuousOn (s := Icc 0 b))
  apply path.subset_of_closure_inter_subset ho _ _ (mem_image_of_mem _ (right_mem_Icc.mpr hb.le))
  · refine ⟨_,⟨0,left_mem_Icc.mpr hb.le,rfl⟩,?_⟩
    change fiberScale P 0 z ∈ U
    rw [scale_zero]
    exact hz (mem_range_self _)
  rintro _ ⟨hct,t,ht,rfl⟩
  by_contra h
  have htR : t ∈ R := hs (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hr))
  exact sub (show (t,f z) ∈ R ×ˢ W from ⟨htR,hW hzK⟩)
    ⟨_,⟨hct,by rwa [ho.interior_eq]⟩,hsf t z⟩

lemma linear_proper [CompactSpace L] [CompactSpace X]
    (s : Square A D) (a : Tube A) (d : Tube D)
    (n : A.P.Metric) (m : D.P.Metric) (hc : Continuous s.linear) :
    Tendsto s.linear (coclosedCompact A.P.Total) (coclosedCompact D.P.Total) := by
  let := A.T.topologicalManifold.hausdorff
  let := D.T.topologicalManifold.hausdorff
  let := d.op.isEmbedding.t2Space
  let := a.op.isEmbedding.t2Space
  let := a.op.locallyCompactSpace
  exact homogeneous_proper A.P D.P n m s.linear hc (zero_cont a)
    (linear_zeros s n m) (linear_scale s)

theorem ray_cont {Z : Type} [TopologicalSpace Z] {P : PlaneBundle ℝ B}
    {f : Z → OnePoint P.Total} {g : I × Z → OnePoint P.Total}
    (h : RayTerm P f g) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨W,ho,hz,k,b,e,F,J,ce,_,_,cj,h0,_⟩ := h z
  have c : Continuous (f ∘ (Subtype.val : W → Z)) := by
    have eq : f ∘ (Subtype.val : W → Z) =
        fun w => OnePoint.some (P.point (b (0,w)) (e (0,w) (J w 0))) := funext h0
    rw [eq]
    exact OnePoint.continuous_coe.comp (ce.comp
      (((continuous_const (y := (0:I))).prodMk continuous_id).prodMk
        (cj.comp (continuous_id.prodMk (continuous_const (y := (0:I)))))))
  exact (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩)).mp c.continuousAt

theorem linear_cont (s : Square A D) (a : Tube A) (d : Tube D) (n : A.P.Metric)
    (hc : InCharts A.P n D.P a.j d.j (OnePoint.map s.f) (OnePoint.map s.linear)) :
    Continuous s.linear := by
  obtain ⟨W,ho,hW,h⟩ := hc
  have c : Continuous (s.linear ∘ (Subtype.val : W → A.P.Total)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr (ray_cont h)
  apply continuous_iff_continuousAt.mpr
  intro z
  have cz : Continuous (fun t => fiberScale A.P t z) :=
    (scale_cont A.P).comp (continuous_id.prodMk continuous_const)
  have hz : fiberScale A.P 0 z ∈ W := by
    rw [scale_zero]
    exact hW ((zero_iff A.P n _ _).mpr rfl)
  obtain ⟨r,hr,hw⟩ := ((show ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 from self_mem_nhdsWithin).and
    ((cz.continuousAt.eventually (ho.eventually_mem hz)).filter_mono nhdsWithin_le_nhds)).exists
  have cw : ContinuousAt s.linear (fiberScale A.P r z) :=
    (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨_,hw⟩)).mp c.continuousAt
  have cs : Continuous (fiberScale A.P r) :=
    (scale_cont A.P).comp (continuous_const.prodMk continuous_id)
  have ct : Continuous (fiberScale D.P r⁻¹) :=
    (scale_cont D.P).comp (continuous_const.prodMk continuous_id)
  apply (ct.continuousAt.comp (cw.comp cs.continuousAt)).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => by
    simp only [Function.comp_apply,linear_scale,scale_inverse _ hr]

theorem data_of_charts [CompactSpace L] [CompactSpace X]
    (s : Square A D) (a : Tube A) (d : Tube D) (n : A.P.Metric) (m : D.P.Metric)
    (hc : InCharts A.P n D.P a.j d.j (OnePoint.map s.f) (OnePoint.map s.linear)) :
    Data s a d n m := by
  have cl := linear_cont s a d n hc
  have cu : Continuous (OnePoint.map s.f) := by
    apply OnePoint.continuous_map s.f.continuous
    apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
    rintro K ⟨hk,_⟩
    exact (hk.preimage s.f.continuous).isCompact.compl_mem_coclosedCompact_of_isClosed
      (hk.preimage s.f.continuous)
  exact ⟨⟨_,cu⟩,⟨_,OnePoint.continuous_map cl (linear_proper s a d n m cl)⟩,rfl,rfl,rfl,rfl,
    square_zeros s a d n m,square_core s n m,hc⟩

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.FrameData P202.CurveConnectionData P202.ConnectionData
open P202.Geometry.CurveCovariantDerivative (scalar_chain)

lemma scalar_along {m : ℕ} (T : SmoothManifold m .euclidean Y)
    {c : ℝ → Y} {w : TangentSpace T (c 0)} (hw : HasVelocityWithinAt T c univ 0 w)
    {y : Y} (e : c 0 = y) (R : Y → ℝ) (hR : VectorSmoothAt T.smoothStructure.val R y) :
    HasDerivAt (R ∘ c) (scalarDerivative T R y (shift T e w)) 0 := by
  subst y
  exact hasDerivWithinAt_univ.mp (scalar_chain hw R hR)

/-- A scalar coordinate vanishing on the base kills every tangent to the base.
Test it on a normalized ray representing the same normal class as w. -/
lemma normal_test (d : Tube D) (x : B) (R : Y → ℝ)
    (hR : VectorSmoothAt D.T.smoothStructure.val R (D.i x))
    (hz : ∀ᶠ y in 𝓝 x, R (D.i y) = 0)
    (k : D.P.Fiber x → ℝ)
    (hk : ∀ v, ∀ᶠ t : ℝ in 𝓝 0, R (d.j (D.P.point x (t • v))) = t * k v)
    (w : TangentSpace D.T (D.i x)) :
    scalarDerivative D.T R (D.i x) w = k (D.q x w) := by
  let v := D.q x w
  obtain ⟨e,u,hu,eq⟩ := d.normalized x v
  let z := shift D.T e u
  have hm : w - z ∈ LinearMap.range (D.di x) := by
    rw [← D.ker,LinearMap.mem_ker,map_sub (D.q x) w z,show D.q x z = v from eq,sub_self]
  obtain ⟨b,hb⟩ := hm
  have hzero : scalarDerivative D.T R (D.i x) (D.di x b) = 0 := by
    have hs := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hR
    have hg : Germ.ofFun R = (scalarGerm D.T R (D.i x)).val := by
      simp only [scalarGerm,dite_eq_left hs]
    have hg' : Germ.ofFun (R ∘ D.i) = (0 : SmoothGerm D.S x).val :=
      Germ.coe_eq.mpr hz
    exact (D.diff x b _ _ R hg hg').trans (map_zero b.val)
  rw [hb,map_sub (scalarDerivative D.T R (D.i x)) w z,sub_eq_zero] at hzero
  rw [hzero]
  have ht : HasDerivAt (fun t : ℝ => t * k v) (k v) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (k v)
  exact (scalar_along D.T hu e R hR).unique (ht.congr_of_eventuallyEq (hk v))

lemma shift_map (s : Square A D) {x y : X} {z : Y} (e : x = y) (h : s.f y = z)
    (v : TangentSpace A.T x) :
    shift D.T ((congrArg s.f e).trans h) (s.df x v) =
      shift D.T h (s.df y (shift A.T e v)) := by
  subst y
  rfl

theorem transverse_derivative (s : Square A D) (a : Tube A) (d : Tube D)
    (x : L) (v : A.P.Fiber x) (R : Y → ℝ)
    (hR : VectorSmoothAt D.T.smoothStructure.val R (D.i (s.g x)))
    (hz : ∀ᶠ y in 𝓝 (s.g x), R (D.i y) = 0)
    (k : D.P.Fiber (s.g x) → ℝ)
    (hk : ∀ w, ∀ᶠ t : ℝ in 𝓝 0, R (d.j (D.P.point (s.g x) (t • w))) = t * k w) :
    HasDerivAt (fun t : ℝ => R (s.f (a.j (A.P.point x (t • v))))) (k (s.normal x v)) 0 := by
  let c := fun t : ℝ => a.j (A.P.point x (t • v))
  obtain ⟨e,u,hu,eq⟩ := a.normalized x v
  have hc : HasVelocityWithinAt D.T (s.f ∘ c) univ 0 (s.df (c 0) u) := by
    have he := (SmoothManifolds.differential_exists A.T D.T s.f s.smooth (c 0)).unique
      (s.diff _) (SmoothManifolds.differential_spec A.T D.T s.f s.smooth _)
    rw [he]
    exact P202.Geometry.GaussLemma.velocity_smooth_postcomposition s.f s.smooth (mem_univ _) hu
  have hd := scalar_along (c := s.f ∘ c) D.T hc ((congrArg s.f e).trans (s.comm x)) R hR
  rw [shift_map s e (s.comm x) u,normal_test d _ R hR hz k hk,← s.induced,eq] at hd
  exact hd

open SmoothManifolds.BundleData SmoothManifolds.MapData

section Coordinates
variable (d : Tube D) [Nonempty D.P.Total]

def Tube.back (d : Tube D) (y : Y) : D.Z :=
  D.model.total.symm (Function.invFun d.j y)

lemma back_eq (z : D.P.Total) : d.back (d.j z) = D.model.total.symm z := by
  unfold Tube.back
  rw [Function.leftInverse_invFun d.op.injective z]

lemma back_point (x : B) (v : D.P.Fiber x) :
    d.back (d.j (D.P.point x v)) = ⟨x,(D.model.fiber x).symm v⟩ := by
  rw [back_eq,Homeomorph.symm_apply_eq,D.model.formula,LinearEquiv.apply_symm_apply]

lemma back_zero (x : B) : d.back (D.i x) = ⟨x,0⟩ := by
  rw [← d.zero,back_point,map_zero]

lemma back_smooth (x : B) : ManifoldSmoothAt D.T.smoothStructure.val
    D.bundle.totalManifold.smoothStructure.val d.back (D.i x) := by
  obtain ⟨r,hr,he⟩ := d.inverseSmooth x
  apply SmoothManifolds.manifoldContDiffAt_congr hr
  rw [← d.zero,← d.op.map_nhds_eq]
  exact eventually_map.mpr (he.mono fun z hz => hz.trans (back_eq d z).symm)

def coord (i : D.ι) (y : Y) := (D.bundle.trivialization i (d.back y)).2

def frameInv (D : Normal B Y) (i : D.ι) (x : B) (h : x ∈ D.bundle.baseSet i) :
    D.P.Fiber x ≃ₗ[ℝ] Euclidean (D.m-D.n) :=
  (D.model.fiber x).symm.trans (D.bundle.fiberCoordinates i x h)

lemma coord_point (i : D.ι) (x : B) (h : x ∈ D.bundle.baseSet i) (v : D.P.Fiber x) :
    coord d i (d.j (D.P.point x v)) = frameInv D i x h v := by
  unfold coord
  rw [back_point]
  rfl

lemma coord_zero (i : D.ι) (x : B) (h : x ∈ D.bundle.baseSet i) :
    coord d i (D.i x) = 0 := by
  rw [← d.zero,coord_point d i x h,map_zero]

lemma coord_smooth (i : D.ι) (x : B) (h : x ∈ D.bundle.baseSet i) :
    VectorSmoothAt D.T.smoothStructure.val (coord d i) (D.i x) := by
  refine VectorSmoothAt.comp (f := fun z : D.Z => (D.bundle.trivialization i z).2) (g := d.back) D.bundle.totalManifold.smoothStructure.property.1.1
    ?_ (back_smooth d x)
  exact SmoothManifolds.Frames.trivializationCoordinates_smoothAt D.bundle i _
    (by rw [back_zero]; exact h)

lemma base_open (D : Normal B Y) (i : D.ι) : IsOpen (D.bundle.baseSet i) :=
  D.bundle.trivialization_baseSet i ▸ (D.bundle.trivialization i).open_baseSet

lemma coord_derivative (s : Square A D) (a : Tube A) (i : D.ι) (x : L)
    (h : s.g x ∈ D.bundle.baseSet i) (v : A.P.Fiber x) :
    HasDerivAt (fun t : ℝ => coord d i (s.f (a.j (A.P.point x (t • v)))))
      (frameInv D i (s.g x) h (s.normal x v)) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  apply transverse_derivative s a d x v (fun y => coord d i y j) _ _
    (fun w => frameInv D i (s.g x) h w j)
  · intro w
    exact Eventually.of_forall fun t => by
      rw [coord_point d i _ h,map_smul]
      rfl
  · exact (coord_smooth d i _ h).postcomp (ContinuousLinearMap.proj j).contDiff
  · filter_upwards [(base_open D i).mem_nhds h] with y hy
    rw [coord_zero d i y hy]
    rfl

end Coordinates

lemma symm_point (A : Normal L X) (x : L) (v : A.P.Fiber x) :
    A.model.total.symm (A.P.point x v) = ⟨x,(A.model.fiber x).symm v⟩ := by
  rw [Homeomorph.symm_apply_eq,A.model.formula,LinearEquiv.apply_symm_apply]

lemma proj_scale (P : PlaneBundle ℝ L) (t : ℝ) (z : P.Total) :
    P.proj (fiberScale P t z) = P.proj z := rfl

lemma chart_deriv (A : Normal L X) (i : A.ι) (c : ModelChart A.n .euclidean L)
    (z : A.P.Total) (hz : A.P.proj z ∈ A.bundle.baseSet i) (t : ℝ) :
    let e := A.bundle.trivialization i
    let C := A.bundle.coordinates
    HasDerivAt (fun r : ℝ => (bundleChart C e c
      (A.model.total.symm (fiberScale A.P r z))).val)
      (C.linearEquiv (0,(e (A.model.total.symm z)).2)) t := by
  obtain ⟨x,v,rfl⟩ : ∃ x v, z = A.P.point x v := ⟨_,_,(point_vector A.P z).symm⟩
  change x ∈ A.bundle.baseSet i at hz
  let E := A.bundle.fiberCoordinates i x hz
  let w := E ((A.model.fiber x).symm v)
  let C := A.bundle.coordinates.linearEquiv
  have ha : HasDerivAt (fun r : ℝ => ((c x).val,r • w)) (0,w) t := by
    simpa using (hasDerivAt_const t (c x).val).prodMk ((hasDerivAt_id' t).smul_const w)
  dsimp only
  rw [symm_point]
  apply (C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha).congr_of_eventuallyEq
  refine Eventually.of_forall fun r => ?_
  dsimp only [Function.comp_apply]
  rw [scale_point,symm_point,map_smul,bundleChart_val _ _ _ _
    (by rw [A.bundle.trivialization_baseSet]; exact hz)]
  exact congrArg (fun u => C ((c x).val,u)) (map_smul E r _)

lemma smooth_rays (A : Normal L X) {k : ℕ} (F : A.P.Total → Euclidean k) (x : L)
    (h : VectorSmoothAt A.bundle.totalManifold.smoothStructure.val
      (F ∘ A.model.total) (⟨x,0⟩ : A.Z)) :
    ∃ U : Set A.P.Total, IsOpen U ∧ A.P.point x 0 ∈ U ∧
      ∃ J : A.P.Total × ℝ → Euclidean k, ∀ z t, fiberScale A.P t z ∈ U →
        HasDerivAt (fun r => F (fiberScale A.P r z)) (J (z,t)) t ∧ ContinuousAt J (z,t) := by
  let p : A.Z := ⟨x,0⟩
  obtain ⟨i,hi⟩ := A.bundle.covers x
  obtain ⟨c,hc,hx⟩ := A.S.smoothStructure.property.1.1 x
  let e := A.bundle.trivialization i
  let C := A.bundle.coordinates
  let b := bundleChart C e c
  have hp : p ∈ b.source := (mem_bundleChart_source _ _ _ _).mpr
    ⟨by rw [A.bundle.trivialization_baseSet]; exact hi,hx⟩
  obtain ⟨V,hV,hpV,H,hH,eq⟩ := h.2 b (A.bundle.chart_mem i c hc) hp
  have cb : ContinuousAt (fun w => (b w).val) p :=
    continuous_subtype_val.continuousAt.comp (b.continuousAt hp)
  obtain ⟨O,sub,ho,hpO⟩ := mem_nhds_iff.mp
    (inter_mem (b.open_source.mem_nhds hp) (inter_mem (cb.preimage_mem_nhds
      (hV.mem_nhds hpV)) (show {w | H (b w).val = F (A.model.total w)} ∈ 𝓝 p from eq)))
  let y := fun q : A.P.Total × ℝ => A.model.total.symm (fiberScale A.P q.2 q.1)
  have cy : Continuous y := A.model.total.symm.continuous.comp ((scale_cont A.P).comp continuous_swap)
  let J := fun q : A.P.Total × ℝ => fderiv ℝ H (b (y q)).val
    (C.linearEquiv (0,(e (A.model.total.symm q.1)).2))
  refine ⟨A.model.total.symm ⁻¹' O,ho.preimage A.model.total.symm.continuous,?_,J,?_⟩
  · rw [mem_preimage,symm_point,map_zero]; exact hpO
  intro z t ht
  change y (z,t) ∈ O at ht
  obtain ⟨hs,hm,_⟩ := sub ht
  have hz : A.P.proj z ∈ A.bundle.baseSet i := by
    have he := ((mem_bundleChart_source _ _ _ _).mp hs).1
    rw [A.bundle.trivialization_baseSet] at he
    change (A.model.total.symm (fiberScale A.P t z)).proj ∈ _ at he
    rw [← point_vector A.P z,scale_point,symm_point] at he
    exact he
  have hd := hH.contDiffAt (hV.mem_nhds hm)
  constructor
  · have hd' := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (chart_deriv A i c z hz t)
    apply hd'.congr_of_eventuallyEq
    have ct : Continuous (fun r => y (z,r)) := cy.comp (continuous_const.prodMk continuous_id)
    filter_upwards [ct.continuousAt.preimage_mem_nhds (ho.mem_nhds ht)] with r hr
    have hh : H (b (y (z,r))).val = F (A.model.total (y (z,r))) := (sub hr).2.2
    rw [show A.model.total (y (z,r)) = fiberScale A.P r z from
      A.model.total.apply_symm_apply _] at hh
    exact hh.symm
  have he : A.model.total.symm z ∈ e.source := by
    apply e.mem_source.mpr
    rw [A.bundle.trivialization_baseSet,← point_vector A.P z,symm_point]
    exact hz
  have cf : ContinuousAt (fun q => (b (y q)).val) (z,t) :=
    continuous_subtype_val.continuousAt.comp ((b.continuousAt hs).comp cy.continuousAt)
  exact ((hd.continuousAt_fderiv (by simp)).comp (f := fun q => (b (y q)).val) cf).clm_apply
    (C.linearEquiv.continuous.continuousAt.comp (continuousAt_const.prodMk
      (((e.continuousOn.continuousAt (e.open_source.mem_nhds he)).comp (f := fun q : A.P.Total × ℝ => A.model.total.symm q.1)
        (A.model.total.symm.continuous.continuousAt.comp (f := Prod.fst) (x := (z,t)) continuousAt_fst)).snd)))

lemma frame_cont {Z : Type} [TopologicalSpace Z] (D : Normal B Y) (i : D.ι)
    (b : Z → B) (cb : Continuous b) (h : ∀ z, b z ∈ D.bundle.baseSet i) :
    Continuous (fun p : Z × Euclidean (D.m-D.n) =>
      D.P.point (b p.1) ((frameInv D i _ (h p.1)).symm p.2)) := by
  let e := D.bundle.trivialization i
  have he (z : Z) : b z ∈ e.baseSet := by rw [D.bundle.trivialization_baseSet]; exact h z
  have hc : Continuous (fun p : Z × Euclidean (D.m-D.n) =>
      e.toOpenPartialHomeomorph.symm (b p.1,p.2)) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (cb.prodMap continuous_id)
      (fun p => e.mem_target.mpr (he p.1))
  apply (D.model.total.continuous.comp hc).congr
  intro p
  dsimp only [Function.comp_apply]
  rw [← e.mk_symm (he p.1),D.model.formula]
  rfl

lemma shrink_rays (P : PlaneBundle ℝ L) (x : L) (U : Set P.Total)
    (ho : IsOpen U) (hx : P.point x 0 ∈ U) :
    ∃ V : Set P.Total, IsOpen V ∧ P.point x 0 ∈ V ∧
      ∀ z ∈ V, ∀ t : I, fiberScale P t z ∈ U := by
  obtain ⟨R,V,_,hv,hr,h0,hs⟩ := generalized_tube_lemma (isCompact_univ (X := I))
    (isCompact_singleton (x := P.point x 0))
    (ho.preimage ((scale_cont P).comp (continuous_subtype_val.prodMap continuous_id))) (by
      rintro ⟨t,z⟩ ⟨_,hz⟩
      change z = P.point x 0 at hz
      change fiberScale P t z ∈ U
      rw [hz,scale_point,smul_zero]
      exact hx)
  exact ⟨V,hv,h0 rfl,fun z hz t => hs (show (t,z) ∈ R ×ˢ V from ⟨hr (mem_univ _),hz⟩)⟩

lemma collapse_inside {U V : Type} {e : U → V} (he : Function.Injective e) (x : U) :
    collapse e ↑(e x) = ↑x := by
  have h : ∃ z, e z = e x := ⟨x,rfl⟩
  change inverse e (e x) = _
  rw [inverse,dite_eq_left h,he h.choose_spec]

section Coordinates
variable (s : Square A D) (a : Tube A) (d : Tube D) [Nonempty D.P.Total]

lemma local_smooth (i : D.ι) (x : L) (h : s.g x ∈ D.bundle.baseSet i) :
    VectorSmoothAt A.bundle.totalManifold.smoothStructure.val
      ((coord d i ∘ s.f ∘ a.j) ∘ A.model.total) (⟨x,0⟩ : A.Z) := by
  have hc := SmoothManifolds.manifoldContDiffAt_comp A.T.smoothStructure.property.1.1
    (a.smooth (⟨x,0⟩ : A.Z)) (s.smooth _)
  refine VectorSmoothAt.comp (f := coord d i) (g := s.f ∘ a.j ∘ A.model.total)
    D.T.smoothStructure.property.1.1 ?_ hc
  rw [Function.comp_apply,Function.comp_apply,A.model.formula,map_zero,a.zero,s.comm]
  exact coord_smooth d i _ h
end Coordinates

section Local
variable (s : Square A D) (a : Tube A) (d : Tube D) [Nonempty D.P.Total]
def path (s : Square A D) (a : Tube A) (z : A.P.Total) (t : ℝ) :=
  s.f (a.j (fiberScale A.P t z))

omit [Nonempty D.P.Total] in
lemma path_zero (z : A.P.Total) : path s a z 0 = D.i (s.g (A.P.proj z)) := by
  rw [path,scale_zero,a.zero,s.comm]

def Good (V : Set A.P.Total) : Prop :=
  IsOpen V ∧ ∃ (i : D.ι) (J : A.P.Total × ℝ → Euclidean (D.m-D.n)),
    ∀ z ∈ V, ∀ t : I,
      path s a z t ∈ d.j '' (D.P.proj ⁻¹' D.bundle.baseSet i) ∧
      HasDerivAt (fun r => coord d i (path s a z r)) (J (z,t)) t ∧ ContinuousAt J (z,t.val)

lemma good_zero (x : L) : ∃ V, Good s a d V ∧ A.P.point x 0 ∈ V := by
  obtain ⟨i,hi⟩ := D.bundle.covers (s.g x)
  obtain ⟨U,ho,hx,J,hJ⟩ := smooth_rays A _ x (local_smooth s a d i x hi)
  let H := d.j '' (D.P.proj ⁻¹' D.bundle.baseSet i)
  have oh : IsOpen H := d.op.isOpenMap _ ((base_open D i).preimage (proj_cont D.P))
  have hh : s.f (a.j (A.P.point x 0)) ∈ H := by
    rw [a.zero,s.comm,← d.zero]
    exact mem_image_of_mem _ (show D.P.point (s.g x) 0 ∈ D.P.proj ⁻¹' D.bundle.baseSet i from hi)
  obtain ⟨V,hv,hz,hs⟩ := shrink_rays A.P x _
    (ho.inter (oh.preimage (s.f.continuous.comp a.j.continuous))) ⟨hx,hh⟩
  exact ⟨V,⟨hv,i,J,fun z h t => ⟨(hs z h t).2,hJ z t (hs z h t).1⟩⟩,hz⟩

def center (d : Tube D) (y : Y) := D.P.proj (Function.invFun d.j y)

lemma center_j (z : D.P.Total) : center d (d.j z) = D.P.proj z := by
  rw [center,Function.leftInverse_invFun d.op.injective z]

lemma center_mem {i : D.ι} {y : Y}
    (hy : y ∈ d.j '' (D.P.proj ⁻¹' D.bundle.baseSet i)) :
    center d y ∈ D.bundle.baseSet i := by
  obtain ⟨z,hz,rfl⟩ := hy
  rw [center_j]; exact hz

lemma center_cont {Z : Type} [TopologicalSpace Z] (p : Z → Y)
    (hc : Continuous p) (h : ∀ z, p z ∈ range d.j) : Continuous (center d ∘ p) := by
  apply (proj_cont D.P).comp (f := Function.invFun d.j ∘ p)
  apply d.op.isInducing.continuous_iff.mpr
  exact hc.congr (fun z => (Function.invFun_eq (h z)).symm)

omit [Nonempty D.P.Total] in
lemma recover (i : D.ι) (x y : B) (he : y = x) (h : y ∈ D.bundle.baseSet i)
    (v : Euclidean (D.m-D.n)) (w : D.P.Fiber x)
    (hv : ∀ hx : x ∈ D.bundle.baseSet i, v = frameInv D i x hx w) :
    D.P.point x w = D.P.point y ((frameInv D i y h).symm v) := by
  subst y
  rw [hv h,LinearEquiv.symm_apply_apply]

lemma coord_collapse {i : D.ι} {y : Y} (hy : y ∈ d.j '' (D.P.proj ⁻¹' D.bundle.baseSet i)) :
    collapse d.j ↑y = ↑(D.P.point (center d y)
      ((frameInv D i _ (center_mem d hy)).symm (coord d i y))) := by
  obtain ⟨z,hz,rfl⟩ := hy
  rw [collapse_inside d.op.injective]
  obtain ⟨x,v,rfl⟩ : ∃ x v, z = D.P.point x v := ⟨_,_,(point_vector D.P z).symm⟩
  apply congrArg OnePoint.some
  exact recover i x _ (center_j d _) _ _ v (fun hx => coord_point d i x hx v)

lemma coord_initial (i : D.ι) (z : A.P.Total)
    (h : center d (path s a z 0) ∈ D.bundle.baseSet i)
    (v : Euclidean (D.m-D.n))
    (hv : HasDerivAt (fun r => coord d i (path s a z r)) v 0) :
    coord d i (path s a z 0) = 0 ∧
    s.linear z = D.P.point (center d (path s a z 0)) ((frameInv D i _ h).symm v) := by
  have he : center d (path s a z 0) = s.g (A.P.proj z) := by
    rw [path_zero,← d.zero,center_j]; rfl
  have h' : s.g (A.P.proj z) ∈ D.bundle.baseSet i := he ▸ h
  constructor
  · rw [path_zero,coord_zero d i _ h']
  obtain ⟨x,u,rfl⟩ : ∃ x u, z = A.P.point x u := ⟨_,_,(point_vector A.P z).symm⟩
  exact recover i (s.g x) _ he h v (s.normal x u) (fun hx => hv.unique (coord_derivative d s a i x hx u))

lemma good_charts (n : A.P.Metric) :
    InCharts A.P n D.P a.j d.j (OnePoint.map s.f) (OnePoint.map s.linear) := by
  let W := ⋃₀ {V | Good s a d V}
  refine ⟨W,isOpen_sUnion (fun V h => h.1),?_,?_⟩
  · intro z hz
    rw [← point_vector A.P z] at hz ⊢
    rw [(zero_iff _ _ _ _).mp hz]
    exact good_zero s a d _
  intro z
  obtain ⟨V,⟨ho,i,J,hJ⟩,hz⟩ := z.property
  let U := (Subtype.val : W → A.P.Total) ⁻¹' V
  let q : U → A.P.Total := fun w => w.val.val
  have cq : Continuous q := continuous_subtype_val.comp continuous_subtype_val
  let p := fun w : I × U => path s a (q w.2) w.1
  have cp : Continuous p := s.f.continuous.comp (a.j.continuous.comp
    ((scale_cont A.P).comp (continuous_subtype_val.prodMap cq)))
  have hp (w : I × U) : p w ∈ d.j '' (D.P.proj ⁻¹' D.bundle.baseSet i) :=
    (hJ (q w.2) w.2.property w.1).1
  let b := center d ∘ p
  have cb : Continuous b := center_cont d p cp (fun w => image_subset_range _ _ (hp w))
  have hb (w : I × U) := center_mem d (hp w)
  let F := fun (w : U) t => coord d i (path s a (q w) t)
  let G := fun (w : U) t => J (q w,t)
  have h0 (w : U) := coord_initial s a d i (q w) (hb (0,w)) (G w 0)
    (hJ _ w.property 0).2.1
  refine ⟨U,ho.preimage continuous_subtype_val,hz,_,b,
    fun w => (frameInv D i _ (hb w)).symm,F,G,frame_cont D i b cb hb,
    fun w => (h0 w).1,fun w t ht => (hJ _ w.property ⟨t,ht⟩).2.1,?_,
    fun w => congrArg OnePoint.some (h0 w).2,fun t w => coord_collapse d (hp (t,w))⟩
  exact continuous_iff_continuousAt.mpr fun w =>
    (hJ _ w.1.property w.2).2.2.comp (f := Prod.map q (Subtype.val : I → ℝ))
      (cq.prodMap continuous_subtype_val).continuousAt
end Local

theorem charts (s : Square A D) (a : Tube A) (d : Tube D) (n : A.P.Metric) :
    InCharts A.P n D.P a.j d.j (OnePoint.map s.f) (OnePoint.map s.linear) := by
  cases isEmpty_or_nonempty D.P.Total with
  | inl h =>
    refine ⟨∅,isOpen_empty,fun z _ => isEmptyElim (s.linear z),?_⟩
    intro z; exact False.elim z.property
  | inr h => exact good_charts s a d n

theorem comparison : Expected.comparison := by
  intro L B X Y _ _ _ _ _ _ _ _ A D s a d n m
  exact data_of_charts s a d n m (charts s a d n)

theorem independence : Expected.independence := independence_of_comparison comparison

namespace Exponential
open P202.MetricData P202.GeodesicData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalDifferential
open Specs.Geo0702.Focal.NormalSplitting (squaredLength normalManifold)
open SmoothManifolds.MapClassData SmoothManifolds.PartitionData SmoothManifolds.MapData

lemma velocity_germ {m : ℕ} {T : SmoothManifold m .euclidean Y}
    {c d : ℝ → Y} (w : TangentSpace T (c 0)) (hw : HasVelocityWithinAt T c univ 0 w)
    (he : c =ᶠ[𝓝 0] d) :
    ∃ u : TangentSpace T (d 0), HasVelocityWithinAt T d univ 0 u ∧
      shift T he.eq_of_nhds.symm u = w := by
  have h := P202.Geometry.PiecewiseCurves.HasVelocityAt.congr
    (P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mp hw) he
  refine ⟨_,P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mpr h,?_⟩
  have aux : ∀ (y : Y) (e : c 0 = y),
    shift T e.symm (cast (congrArg (TangentSpace T) e) w) = w :=
      fun y e => by subst y; rfl
  exact aux _ he.eq_of_nhds

lemma phase_shift {m : ℕ} {T : SmoothManifold m .euclidean Y}
    (p q : Phase T) (e : p = q) :
    shift T (congrArg (fun z : Phase T => z.1) e) p.2 = q.2 := by
  subst q; rfl

lemma shift_chain {m : ℕ} (T : SmoothManifold m .euclidean Y) {x y z : Y}
    (h : x = y) (e : y = z) (w : TangentSpace T x) :
    shift T (h.trans e) w = shift T e (shift T h w) := by
  subst z; rfl

lemma time_deriv {r : ℝ} (hr : 0 < r) (a : ℝ) :
    HasDerivAt (fun t : ℝ => (r / Real.sqrt (r^2 + t * (t*a))) * t) 1 0 := by
  have h : DifferentiableAt ℝ (fun t : ℝ => r / Real.sqrt (r^2 + t * (t*a))) 0 := by
    have hn : r^2 + (0:ℝ) * (0*a) ≠ 0 := by simp [hr.ne']
    have hs : Real.sqrt (r^2 + (0:ℝ) * (0*a)) ≠ 0 := by simp [Real.sqrt_sq hr.le,hr.ne']
    fun_prop
  have hh := h.hasDerivAt.mul (hasDerivAt_id' (0:ℝ))
  simp [Real.sqrt_sq hr.le,hr.ne'] at hh
  exact hh

variable {n m : ℕ} {S : SmoothManifold n .euclidean L} {T : SmoothManifold m .euclidean X}
  {f : L → X} {g : RiemannianMetric S} {h : RiemannianMetric T}
  (D : EmbeddedSubmanifold S T f g h)
local instance : TopologicalSpace (NormalVector D) := (normalBundle D).topology
abbrev E (x : L) := Specs.Geo0702.Immersion.ImmersionData.NormalFiber
  D.immersion D.geometry.ambientMetric x

def compressed (r : L → ℝ) (z : NormalVector D) :=
  normalExp D ⟨z.proj,(r z.proj / Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩

lemma velocity (r : L → ℝ) (hr : ∀ x, 0 < r x) (x : L) (v : E D x) :
    let c := fun t : ℝ => compressed D r ⟨x,t • v⟩
    ∃ (e : c 0 = f x) (u : TangentSpace T (c 0)),
      HasVelocityWithinAt T c univ 0 u ∧ shift T e u = v.val := by
  let F := ambientFamily D
  let p : Phase T := ⟨f x,v.val⟩
  let q := F.curve p
  have hF := Geo0702.maximalGeodesicFamily_spec D.geometry.ambientLeviCivita
  have hp := hF p
  let a := pairing h (f x) v.val v.val
  let φ := fun t : ℝ => (r x / Real.sqrt (r x ^ 2 + t * (t*a))) * t
  have hz : φ 0 = 0 := by simp [φ]
  have hd : HasDerivAt φ 1 0 := time_deriv (hr x) a
  have ht : φ 0 ∈ (F.interval p).carrier := hz.symm ▸ hp.1
  have hv := P202.Geometry.CurveCovariantDerivative.velocity_reparam
    (hp.2.2.1 _ ht).1 (hd.hasDerivWithinAt (s := univ)) (mapsTo_univ _ _)
  rw [one_smul] at hv
  let c := fun t : ℝ => compressed D r ⟨x,t • v⟩
  have eq : (fun t : ℝ => (q (φ t)).1) =ᶠ[𝓝 0] c := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds ((F.interval p).isOpen.mem_nhds ht)] with t tt
    have he := (Geo0701.C0106.radial_identity T _ _ hF (f x) v.val (φ t)).2 tt
    have hs : squaredLength D ⟨x,t • v⟩ = t * (t*a) := by
      change pairing h (f x) (t • v.val) (t • v.val) = _
      rw [map_smul,map_smul (pairing h (f x))]; rfl
    change _ = normalExp D ⟨x,(r x / Real.sqrt (r x ^ 2 + squaredLength D ⟨x,t • v⟩)) • (t • v)⟩
    rw [hs,smul_smul]
    exact he.symm
  obtain ⟨u,hu,he⟩ := velocity_germ _ hv eq
  have e : q (φ 0) = p := (congrArg q hz).trans hp.2.1
  refine ⟨eq.eq_of_nhds.symm.trans (congrArg (fun z : Phase T => z.1) e),u,hu,?_⟩
  rw [shift_chain T eq.eq_of_nhds.symm (congrArg (fun z : Phase T => z.1) e),he]
  exact phase_shift _ _ e

lemma quotient_projection {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (K N : Submodule ℝ V) (h : IsCompl K N)
    (e : N ≃ₗ[ℝ] W) : ∃ q : V →ₗ[ℝ] W, Function.Surjective q ∧
      LinearMap.ker q = K ∧ ∀ v : N, q v.val = e v := by
  let l := (Submodule.quotientEquivOfIsCompl K N h).trans e
  refine ⟨l.toLinearMap.comp K.mkQ,l.surjective.comp K.mkQ_surjective,?_,?_⟩
  · ext v
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  · intro v
    exact congrArg e (Submodule.quotientEquivOfIsCompl_apply_mk_right h v)

lemma presentation (M : NormalModel (m-n) (fun x => ↥(E D x))) :
    ∃ q : ∀ x, TangentSpace T (f x) →ₗ[ℝ] M.plane.Fiber x,
      (∀ x, Function.Surjective (q x)) ∧
      (∀ x, LinearMap.ker (q x) = LinearMap.range (D.immersion.differential x)) ∧
      ∀ x (v : E D x), q x v.val = M.fiber x v := by
  let := (Specs.Geo0702.Immersion.ImmersionData.ambientBundle D.immersion).space.topology
  have aux (x : L) := quotient_projection (V := TangentSpace T (f x)) (W := M.plane.Fiber x) (P202.GaussWeingartenData.tangentImage D.immersion x)
    (E D x) (D.geometry.splitting.orthogonal.complementary x) (M.fiber x)
  choose q hq hk hv using aux
  exact ⟨q,hq,hk,hv⟩

lemma compose_disk {l k : ℕ} {a b : SmoothManifolds.ModelKind}
    {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    (R : SmoothManifold l a Z) (Q : SmoothManifold k b W)
    {U : Set Z} {V : Set W} (hu : IsOpen U) (hv : IsOpen V)
    (p : Z ≃ₜ U) (e : U ≃ₜ V)
    (hp : ManifoldSmooth R.smoothStructure.val (openSubsetAtlas R.smoothStructure.val U hu) p)
    (hp' : ManifoldSmooth (openSubsetAtlas R.smoothStructure.val U hu) R.smoothStructure.val p.symm)
    (he : ManifoldSmooth (openSubsetAtlas R.smoothStructure.val U hu)
      (openSubsetAtlas Q.smoothStructure.val V hv) e)
    (he' : ManifoldSmooth (openSubsetAtlas Q.smoothStructure.val V hv)
      (openSubsetAtlas R.smoothStructure.val U hu) e.symm) :
    let f := fun z => (e (p z)).val
    IsSmoothMap R Q f ∧ ∀ z, ∃ r : W → Z,
      ManifoldSmoothAt Q.smoothStructure.val R.smoothStructure.val r (f z) ∧
      ∀ w, r (f w) = w := by
  have hU := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _
    R.smoothStructure.property.1 U hu).1
  have hV := (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _
    Q.smoothStructure.property.1 V hv).1
  have incl : ManifoldSmooth (openSubsetAtlas Q.smoothStructure.val V hv)
      Q.smoothStructure.val Subtype.val :=
    (SmoothManifolds.manifoldContDiff_restrict_open _ _ _ id V hv).mp
      (fun x _ => SmoothManifolds.manifoldContDiff_id _ _ Q.smoothStructure.property.1 x)
  constructor
  · intro z
    exact SmoothManifolds.manifoldContDiffAt_comp hV
      (SmoothManifolds.manifoldContDiffAt_comp hU (hp z) (he _)) (incl _)
  intro z
  let : Nonempty Z := ⟨z⟩
  let f := fun w => (e (p w)).val
  have inj : Function.Injective f := Subtype.val_injective.comp (e.injective.comp p.injective)
  have inv := Function.leftInverse_invFun inj
  refine ⟨Function.invFun f,?_,inv⟩
  apply (SmoothManifolds.manifoldContDiff_restrict_open _ Q.smoothStructure.val
    R.smoothStructure.val (Function.invFun f) V hv).mpr _ _ (e (p z)).property
  have eq : (fun y : V => Function.invFun f y.val) = p.symm ∘ e.symm := by
    funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨w,rfl⟩ := p.surjective x
    rw [Function.comp_apply,e.symm_apply_apply,p.symm_apply_apply]
    exact inv w
  rw [eq]
  exact SmoothManifolds.manifoldContDiff_comp _ _ _ _ hU _ _ he' hp'

lemma disk {U : Set X} [CompactSpace L] (ht : Specs.IndexGeometry.GEO12.Tube.OnDisk D U) :
    ∃ (r : L → ℝ) (c : ℝ), ScalarSmooth S.smoothStructure.val r ∧
      0 < c ∧ (∀ x, c < r x) ∧ IsOpenEmbedding (compressed D r) ∧
      range (compressed D r) ⊆ U ∧ IsSmoothMap (normalManifold D) T (compressed D r) ∧
      ∀ z, ∃ b : X → NormalVector D,
        ManifoldSmoothAt T.smoothStructure.val (normalManifold D).smoothStructure.val b
          (compressed D r z) ∧ ∀ w, b (compressed D r w) = w := by
  obtain ⟨r,hr,hp,hc,W,hA,hW,e,_,_,hw,he,hf,hb⟩ := GEO12.Support.Tube.diskRestriction ht
  obtain ⟨c,hc,hcr⟩ := hc inferInstance
  have radial := GEO12.Support.Tube.rescale D.geometry.normalMetric r hr hp
  have eq (z : NormalVector D) : D.geometry.normalMetric.form z.proj z.snd z.snd =
      squaredLength D z := D.geometry.normalForm _ _ _
  let A := {z : NormalVector D | Real.sqrt (squaredLength D z) < r z.proj}
  have aux : ∃ p : NormalVector D ≃ₜ A,
      ManifoldSmooth (normalManifold D).smoothStructure.val
        (openSubsetAtlas (normalManifold D).smoothStructure.val A hA) p ∧
      ManifoldSmooth (openSubsetAtlas (normalManifold D).smoothStructure.val A hA)
        (normalManifold D).smoothStructure.val p.symm ∧
      ∀ z, (p z).val = ⟨z.proj,(r z.proj / Real.sqrt (r z.proj ^ 2 + squaredLength D z)) • z.snd⟩ := by
    have hset : {z : NormalVector D | Real.sqrt (D.geometry.normalMetric.form z.proj z.snd z.snd) < r z.proj} = A := by
      ext z; exact Iff.of_eq (congrArg (fun t => Real.sqrt t < r z.proj) (eq z))
    dsimp only at radial
    rw [hset] at radial
    obtain ⟨_,p,h1,h2,h3⟩ := radial
    exact ⟨p,h1,h2,fun z => by rw [← eq]; exact h3 z⟩
  obtain ⟨p,hp1,hp2,hp3⟩ := aux
  have hcomp := compose_disk (normalManifold D) T hA hW p e hp1 hp2 hf hb
  have be : compressed D r = fun z => (e (p z)).val :=
    funext fun z => ((he (p z)).trans (congrArg (normalExp D) (hp3 z))).symm
  refine ⟨r,c,hr,hc,hcr,?_⟩
  rw [be]
  exact ⟨hW.isOpenEmbedding_subtypeVal.comp (e.isOpenEmbedding.comp p.isOpenEmbedding),
    by rintro _ ⟨z,rfl⟩; exact hw (e (p z)).property,hcomp⟩

end Exponential

open Exponential Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalDifferential
theorem exponential : Expected.exponential := by
  intro n m L X _ _ _ _ S T f hf hnm h
  obtain ⟨g,D,_,hd,tubes⟩ := GEO12.Support.Tube.exponentialTube S T f h hf hnm
  let := (normalBundle D).topology
  obtain ⟨M⟩ := NormalModel.smooth (normalBundle D).bundle
  obtain ⟨q,onto,ker,qv⟩ := presentation D M
  let A : Normal L X := {
    n := n
    m := m
    S := S
    T := T
    i := ⟨f,D.embedding.continuous⟩
    emb := hf
    E := fun x => ↥(E D x)
    ι := _
    bundle := (normalBundle D).bundle
    model := M
    di := D.immersion.differential
    diff := D.immersion.isDifferential
    q := q
    onto := onto
    ker := ker }
  refine ⟨g,D,A,HEq.rfl,HEq.rfl,rfl,M,rfl,?_⟩
  intro U ho hs
  obtain ⟨r,c,hr,hc,hcr,op,sub,sm,inv⟩ := Exponential.disk D (tubes U ho hs)
  let j : C(M.plane.Total,X) :=
    ⟨compressed D r ∘ M.total.symm,op.continuous.comp M.total.symm.continuous⟩
  have je (z : NormalVector D) : j (M.total z) = compressed D r z := by
    change compressed D r (M.total.symm (M.total z)) = _
    rw [Homeomorph.symm_apply_apply]
  have j0 (x : L) : j (M.plane.point x 0) = f x := by
    rw [← (NormalModel.laws M x).1,je]
    simp only [compressed,smul_zero]
    exact (hd x).2.choose
  have ja : j ∘ M.total = compressed D r := funext je
  have hi (x : L) : ∃ b : X → NormalVector D,
      ManifoldSmoothAt T.smoothStructure.val
        (Specs.Geo0702.Focal.NormalSplitting.normalManifold D).smoothStructure.val b (f x) ∧
      ∀ᶠ z in 𝓝 (M.plane.point x 0), b (j z) = M.total.symm z := by
    obtain ⟨b,hb,hb'⟩ := inv (zeroNormal D x)
    rw [← je,zeroNormal,(NormalModel.laws M x).1,j0] at hb
    exact ⟨b,hb,Eventually.of_forall fun z => hb' (M.total.symm z)⟩
  refine ⟨⟨j,op.comp M.total.symm.isOpenEmbedding,j0,?_,hi,?_⟩,r,c,hr,hc,hcr,?_,?_⟩
  · change IsSmoothMap _ T (j ∘ M.total)
    rw [ja]
    exact sm
  · intro x v
    let w := (M.fiber x).symm v
    have eq : (fun t : ℝ => j (M.plane.point x (t • v))) =
        fun t => compressed D r ⟨x,t • w⟩ := by
      funext t
      rw [← je,(NormalModel.laws M x).2,LinearEquiv.apply_symm_apply]
    let test (c : ℝ → X) := ∃ (e : c 0 = f x) (u : TangentSpace T (c 0)),
      HasVelocityWithinAt T c univ 0 u ∧ q x (shift T e u) = v
    change test (fun t : ℝ => j (M.plane.point x (t • v)))
    rw [eq]
    unfold test
    obtain ⟨e,u,hu,eu⟩ := Exponential.velocity D r (fun y => hc.trans (hcr y)) x w
    exact ⟨e,u,hu,(congrArg (q x) eu).trans ((qv x w).trans ((M.fiber x).apply_symm_apply v))⟩
  · rintro _ ⟨z,rfl⟩
    exact sub ⟨M.total.symm z,rfl⟩
  · exact je

namespace Pull
open PlaneBundle
variable (V : PlaneBundle ℝ Y) (f : C(X,Y))

lemma lift_point (x : X) (v : V.Fiber (f x)) :
    pullbackTotal V f ((V.pullback f).point x v) = V.point (f x) v := rfl

lemma pull_proper [CompactSpace X] [T2Space Y] :
    Tendsto (pullbackTotal V f) (coclosedCompact (V.pullback f).Total)
      (coclosedCompact V.Total) := by
  apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
  rintro K ⟨hcl,hk⟩
  let F := {z : X × V.Total | f z.1 = V.proj z.2}
  have hf : IsClosed F := isClosed_eq (f.continuous.comp continuous_fst)
    ((proj_cont V).comp continuous_snd)
  let b : F → X := fun z => z.val.1
  have cb : Continuous b := continuous_subtype_val.fst
  have aux (z : F) : ∃ v : V.Fiber (f (b z)), V.point (f (b z)) v = z.val.2 := by
    rw [show f (b z) = V.proj z.val.2 from z.property]
    exact ⟨_,point_vector V _⟩
  choose v hv using aux
  let g := fun z : F => (V.pullback f).point (b z) (v z)
  have cg : Continuous g := (pull_cont V f b cb v).mpr
    (continuous_subtype_val.snd.congr (fun z => (hv z).symm))
  have hc := (hf.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    (isCompact_univ.prod hk)).image cg
  apply IsCompact.compl_mem_coclosedCompact_of_isClosed
    (hc.of_isClosed_subset (hcl.preimage (pullbackTotal V f).continuous) ?_)
    (hcl.preimage (pullbackTotal V f).continuous)
  intro z hz
  obtain ⟨x,w,rfl⟩ : ∃ x w, z = (V.pullback f).point x w :=
    ⟨_,_,(point_vector _ z).symm⟩
  let p : F := ⟨(x,V.point (f x) w),rfl⟩
  refine ⟨p,⟨mem_univ _,hz⟩,congrArg ((V.pullback f).point x) ?_⟩
  have h := (Topology.IsEmbedding.sigmaMk («σ» := fun i => (V.part i).Total)
    (i := V.rank (f x))).injective (hv p)
  exact Bundle.TotalSpace.mk_injective (F := (V.part (V.rank (f x))).F)
    (E := (V.part (V.rank (f x))).E) (⟨f x,rfl⟩ : Level V.rank (V.rank (f x))) h
end Pull
end IndexGeometry.TOP05.Transverse
namespace IndexGeometry.TOP05.Transverse
open CollapseSpec Transport Thom SmoothManifolds.ModelData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {L B X Y : Type} [TopologicalSpace L] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {A : Normal L X} {D : Normal B Y}

namespace Moving
open PlaneBundle

lemma local_coordinates (P : PlaneBundle ℝ L) (x : L) :
    ∃ (U : Set L) (_ : IsOpen U) (_ : x ∈ U) (k : ℕ)
      (l : ∀ y : U, P.Fiber y.val ≃ₗ[ℝ] Euclidean k),
      Continuous (fun z : U × Euclidean k => P.point z.1.val ((l z.1).symm z.2)) ∧
      Continuous (fun z : {z : P.Total // P.proj z ∈ U} =>
        l ⟨P.proj z.val,z.property⟩ (P.vector z.val)) := by
  let k := P.rank x
  let a : Level P.rank k := ⟨x,rfl⟩
  let D := P.part k
  let e := PlaneBundle.chart D a
  let U := Subtype.val '' e.baseSet
  have ho : IsOpen {z | P.rank z = k} := (isOpen_discrete {k}).preimage P.rank.continuous
  have hu : IsOpen U := ho.isOpenMap_subtype_val _ e.open_baseSet
  have mem (z : U) : P.rank z.val = k := by
    obtain ⟨y,h,hy⟩ := z.property
    exact hy ▸ y.property
  let b : U → Level P.rank k := fun z => ⟨z.val,mem z⟩
  have cb : Continuous b := continuous_subtype_val.subtype_mk _
  have hb (z : U) : b z ∈ e.baseSet := by
    obtain ⟨y,h,hy⟩ := z.property
    exact (show y = b z from Subtype.ext hy) ▸ h
  let q := coordinates D k (P.dimension k)
  let l := fun z : U => (atLevel P k (b z)).trans
    ((e.linearEquivAt ℝ (b z) (hb z)).trans q.toLinearEquiv)
  refine ⟨U,hu,⟨a,FiberBundle.mem_baseSet_trivializationAt _ _ _,rfl⟩,k,l,?_,?_⟩
  · apply (level_cont P k (b ∘ Prod.fst) (fun z => (l z.1).symm z.2)).mpr
    have hc := e.continuousOn_symm.comp_continuous (cb.prodMap q.symm.continuous)
      (fun z => ⟨hb z.1,mem_univ _⟩)
    apply hc.congr
    intro z
    dsimp only [l,Function.comp_apply,LinearEquiv.symm_trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let Z := {z : P.Total // P.proj z ∈ U}
  let y : Z → U := fun z => ⟨P.proj z.val,z.property⟩
  let w (z : Z) := P.vector z.val
  have hc := (level_cont P k (b ∘ y) w).mp ((taut P).comp continuous_subtype_val)
  exact q.continuous.comp (e.continuousOn.comp_continuous hc
    (fun z => e.mem_source.mpr (hb (y z)))).snd
end Moving

namespace Moving
open PlaneBundle PlaneBundle.Assembly
-- Adapt the split handoff's rankwise chart calculation to paired coordinates.
variable {Z : Type} [TopologicalSpace Z]
section
variable {J : Type} [TopologicalSpace J] [DiscreteTopology J]
  (f : C(X,J)) (D : ∀ j, VBundle ℝ (Level f j)) (i : J)

private def base (x : Level f i) : Base f D (D i).rank :=
  ⟨x.val,congrArg (fun j => (D j).rank) x.property⟩

private def pack (x : Level f i) (v : (D i).E x) : ((assemble f D).part (D i).rank).Total :=
  ⟨base f D i x,coordinates (D i) _ rfl (VectorBundle.continuousLinearEquivAt ℝ
    (D i).F (D i).E x v)⟩

private lemma idx (x : Level f i) :
    (core f D (D i).rank).indexAt (base f D i x) = ⟨i,⟨x,rfl⟩⟩ := by
  rcases x with ⟨x,h⟩
  subst i
  rfl

private lemma coord (a x : Level f i) (h : x ∈ (PlaneBundle.chart (D i) a).baseSet)
    (v : (D i).E x) :
    ((trivializationAt ((assemble f D).part (D i).rank).F ((assemble f D).part (D i).rank).E (base f D i a))
      (pack f D i x v)).2 =
    coordinates (D i) _ rfl ((PlaneBundle.chart (D i) a) ⟨x,v⟩).2 := by
  let C := core f D (D i).rank
  let q := coordinates (D i) _ rfl
  let e := VectorBundle.continuousLinearEquivAt ℝ (D i).F (D i).E x
  change (core f D (D i).rank).coordChange
    ((core f D (D i).rank).indexAt (base f D i x))
    ((core f D (D i).rank).indexAt (base f D i a)) (base f D i x) (q (e v)) = _
  rw [idx,idx,show C.coordChange ⟨i,⟨x,rfl⟩⟩ ⟨i,⟨a,rfl⟩⟩ (base f D i x) = _ from
    Assembly.same f D (D i).rank ⟨x,rfl⟩ ⟨a,rfl⟩ (base f D i x) x.property]
  change q (((PlaneBundle.chart (D i) x).coordChangeL ℝ (PlaneBundle.chart (D i) a) x)
    (q.symm (q (e v)))) = _
  rw [q.symm_apply_apply,← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
    ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,h⟩]
  change q (((PlaneBundle.chart (D i) a).continuousLinearEquivAt ℝ x h) (e.symm (e v))) = _
  rw [e.symm_apply_apply]
  rfl

private lemma pack_cont (x : Z → Level f i) (hx : Continuous x) (v : ∀ z, (D i).E (x z)) :
    Continuous (fun z => pack f D i (x z) (v z)) ↔
    Continuous (fun z => (⟨x z,v z⟩ : (D i).Total)) := by
  have hb : Continuous (fun z => base f D i (x z)) :=
    (continuous_subtype_val.comp hx).subtype_mk _
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro z
  rw [FiberBundle.continuousAt_totalSpace,FiberBundle.continuousAt_totalSpace]
  refine and_congr (iff_of_true hb.continuousAt hx.continuousAt) ?_
  let q := coordinates (D i) _ rfl
  let g := fun y => (PlaneBundle.chart (D i) (x z) ⟨x y,v y⟩).2
  have eq : (fun y => (PlaneBundle.chart ((assemble f D).part (D i).rank)
      (base f D i (x z)) (pack f D i (x y) (v y))).2) =ᶠ[𝓝 z] q ∘ g := by
    filter_upwards [hx.continuousAt (x := z) ((PlaneBundle.chart (D i) (x z)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _))] with y hy
    exact coord f D i _ _ hy _
  exact (continuousAt_congr eq).trans q.toHomeomorph.isInducing.continuousAt_iff.symm
end

variable (N W : PlaneBundle ℝ X)
private abbrev ranks := N.rank.prodMk W.rank
private abbrev pairBundle (i : ℕ × ℕ) := (N.jointLeft W i).sum (N.jointRight W i)
private def join (x : X) : (N.Fiber x × W.Fiber x) ≃ₗ[ℝ] (N.sum W).Fiber x :=
  (Assembly.fiberEquiv (ranks N W) (pairBundle N W) x).toLinearEquiv

private def left (i : ℕ × ℕ) (x : Level (ranks N W) i) : Level N.rank i.1 :=
  ⟨x.val,congrArg Prod.fst x.property⟩
private def right (i : ℕ × ℕ) (x : Level (ranks N W) i) : Level W.rank i.2 :=
  ⟨x.val,congrArg Prod.snd x.property⟩

private lemma pair_eq (i : ℕ × ℕ) (x : Level (ranks N W) i) (u : N.Fiber x.val) (v : W.Fiber x.val) :
    (N.sum W).point x.val (join N W x.val (u,v)) =
    ⟨(pairBundle N W i).rank,pack (ranks N W) (pairBundle N W) i x
      (atLevel N i.1 (left N W i x) u,atLevel W i.2 (right N W i x) v)⟩ := by
  rcases x with ⟨x,h⟩
  subst i
  rfl

private lemma pair_cont (i : ℕ × ℕ) (x : Z → Level (ranks N W) i) (hx : Continuous x)
    (u : ∀ z, N.Fiber (x z).val) (v : ∀ z, W.Fiber (x z).val) :
    Continuous (fun z => (N.sum W).point (x z).val (join N W (x z).val (u z,v z))) ↔
    Continuous (fun z => N.point (x z).val (u z)) ∧
    Continuous (fun z => W.point (x z).val (v z)) := by
  simp_rw [pair_eq N W i]
  let w := fun z => ((atLevel N i.1 (left N W i (x z)) (u z),
    atLevel W i.2 (right N W i (x z)) (v z)) : (pairBundle N W i).E (x z))
  refine (Topology.IsEmbedding.sigmaMk («σ» := fun m => ((N.sum W).part m).Total)
    (i := (pairBundle N W i).rank)).isInducing.continuous_iff.symm.trans
    ((pack_cont (ranks N W) (pairBundle N W) i x hx w).trans ?_)
  refine (FiberBundle.Prod.isInducing_diag (N.jointLeft W i).F (N.jointLeft W i).E
    (N.jointRight W i).F (N.jointRight W i).E).continuous_iff.trans ?_
  refine continuous_prodMk.trans ?_
  apply and_congr
  · refine (inducing_pullbackTotalSpaceEmbedding (N.part i.1).F (N.part i.1).E (left N W i)).continuous_iff.trans ?_
    exact continuous_prodMk.trans ((and_iff_right hx).trans (level_cont N i.1 (left N W i ∘ x) u).symm)
  · refine (inducing_pullbackTotalSpaceEmbedding (W.part i.2).F (W.part i.2).E (right N W i)).continuous_iff.trans ?_
    exact continuous_prodMk.trans ((and_iff_right hx).trans (level_cont W i.2 (right N W i ∘ x) v).symm)

private lemma join_cont (x : Z → X) (hx : Continuous x)
    (u : ∀ z, N.Fiber (x z)) (v : ∀ z, W.Fiber (x z)) :
    Continuous (fun z => (N.sum W).point (x z) (join N W (x z) (u z,v z))) ↔
    Continuous (fun z => N.point (x z) (u z)) ∧ Continuous (fun z => W.point (x z) (v z)) := by
  let r := (ranks N W).comp ⟨x,hx⟩
  have loc {A : Type} [TopologicalSpace A] (g : Z → A) :
      Continuous g ↔ ∀ i, Continuous (fun z : Level r i => g z.val) := by
    refine ⟨fun h _ => h.comp continuous_subtype_val, fun h => ?_⟩
    apply continuous_iff_continuousAt.mpr
    intro z
    have ho : IsOpen {y | r y = r z} :=
      (isOpen_discrete ({r z} : Set (ℕ × ℕ))).preimage r.continuous
    exact (continuousOn_iff_continuous_domRestrict.mpr (h (r z))).continuousAt
      (ho.mem_nhds (show r z = r z from rfl))
  rw [loc,loc (fun z => N.point (x z) (u z)),loc (fun z => W.point (x z) (v z)),← forall_and]
  apply forall_congr'
  intro i
  exact pair_cont N W i (fun z : Level r i => ⟨x z.val,z.property⟩)
    ((hx.comp continuous_subtype_val).subtype_mk _) (fun z => u z.val) (fun z => v z.val)


private def pair (x : X) (u : N.Fiber x) (v : W.Fiber x) :=
  (N.sum W).point x (join N W x (u,v))

private def first (z : (N.sum W).Total) :=
  N.point ((N.sum W).proj z) (((join N W _).symm ((N.sum W).vector z)).1)

private def second (z : (N.sum W).Total) :=
  W.point ((N.sum W).proj z) (((join N W _).symm ((N.sum W).vector z)).2)

private lemma first_pair (x : X) (u : N.Fiber x) (v : W.Fiber x) :
    first N W (pair N W x u v) = N.point x u :=
  congrArg (fun t : N.Fiber x × W.Fiber x => N.point x t.1) ((join N W x).symm_apply_apply (u,v))

private lemma second_pair (x : X) (u : N.Fiber x) (v : W.Fiber x) :
    second N W (pair N W x u v) = W.point x v :=
  congrArg (fun t : N.Fiber x × W.Fiber x => W.point x t.2) ((join N W x).symm_apply_apply (u,v))

private lemma decompose (z : (N.sum W).Total) : ∃ x u v, z = pair N W x u v := by
  rw [← point_vector (N.sum W) z]
  obtain ⟨⟨u,v⟩,h⟩ := (join N W _).surjective ((N.sum W).vector z)
  exact ⟨_,u,v,congrArg ((N.sum W).point _) h.symm⟩

private lemma both_cont : Continuous (first N W) ∧ Continuous (second N W) := by
  let R := N.sum W
  let w := fun p => (join N W (R.proj p)).symm (R.vector p)
  exact (join_cont N W R.proj (proj_cont R)
    (fun p => (w p).1) (fun p => (w p).2)).mp (by
      refine (taut R).congr fun p => congrArg (R.point (R.proj p)) ?_
      exact ((join N W _).apply_symm_apply (R.vector p)).symm)

private lemma pair_scale (x : X) (u : N.Fiber x) (v : W.Fiber x) (t : ℝ) :
    fiberScale (N.sum W) t (pair N W x u v) = pair N W x (t • u) (t • v) := by
  unfold pair
  rw [scale_point,← map_smul]
  rfl

private lemma pair_zero (x : X) : pair N W x 0 0 = (N.sum W).point x 0 :=
  congrArg ((N.sum W).point x) (map_zero (join N W x))

private def move (V : PlaneBundle ℝ X) {x y : X} (h : x = y) :
    V.Fiber x ≃ₗ[ℝ] V.Fiber y := by subst y; exact LinearEquiv.refl _ _

private lemma move_point (V : PlaneBundle ℝ X) {x y : X} (h : x = y) (v : V.Fiber x) :
    V.point y (move V h v) = V.point x v := by subst y; rfl

private lemma move_back (V : PlaneBundle ℝ X) {x y : X} (h : x = y) (v : V.Fiber y) :
    V.point x ((move V h).symm v) = V.point y v := by subst y; rfl

private abbrev SumP (A : Normal L X) (V : PlaneBundle ℝ X) := A.P.sum (V.pullback A.i)
private abbrev packV (A : Normal L X) (V : PlaneBundle ℝ X) := pair A.P (V.pullback A.i)
private abbrev fstV (A : Normal L X) (V : PlaneBundle ℝ X) := first A.P (V.pullback A.i)
private def rightV (A : Normal L X) (V : PlaneBundle ℝ X) (z : (SumP A V).Total) :=
  ((join A.P (V.pullback A.i) _).symm ((SumP A V).vector z)).2

section
variable {a : Tube A} {V : PlaneBundle ℝ X} (p : Lift a V)
private def insert (z : A.P.Total) (v : V.Fiber (A.i (A.P.proj z))) :=
  (V.pullback p.origin).point z (move V (p.base z).symm v)

private lemma insert_cont (z : Z → A.P.Total) (cz : Continuous z)
    (v : ∀ w, V.Fiber (A.i (A.P.proj (z w))))
    (cv : Continuous (fun w => V.point (A.i (A.P.proj (z w))) (v w))) :
    Continuous (fun w => insert p (z w) (v w)) := by
  apply (pull_cont V p.origin z cz (fun w => move V (p.base (z w)).symm (v w))).mpr
  exact cv.congr (fun w => (move_point V _ _).symm)

private def unpack (z : (SumP A V).Total) := insert p (fstV A V z) (rightV A V z)

private def repack (u : (V.pullback p.origin).Total) :=
  let R := V.pullback p.origin
  let z := R.proj u
  packV A V (A.P.proj z) (A.P.vector z) ((move V (p.base z).symm).symm (R.vector u))

private lemma unpack_pair (x : L) (u : A.P.Fiber x) (v : V.Fiber (A.i x)) :
    unpack p (packV A V x u v) = insert p (A.P.point x u) v :=
  congrArg (fun t : A.P.Fiber x × V.Fiber (A.i x) => insert p (A.P.point x t.1) t.2)
    ((join A.P (V.pullback A.i) x).symm_apply_apply (u,v))

private lemma repack_insert (x : L) (u : A.P.Fiber x) (v : V.Fiber (A.i x)) :
    repack p (insert p (A.P.point x u) v) = packV A V x u v :=
  congrArg (packV A V x u) ((move V (p.base (A.P.point x u)).symm).symm_apply_apply v)

private def splitHomeo : (SumP A V).Total ≃ₜ (V.pullback p.origin).Total where
  toFun := unpack p
  invFun := repack p
  left_inv z := by
    obtain ⟨x,u,v,rfl⟩ := decompose A.P (V.pullback A.i) z
    exact (congrArg (repack p) (unpack_pair p x u v)).trans (repack_insert p x u v)
  right_inv y := by
    let R := V.pullback p.origin
    obtain ⟨z,w,rfl⟩ : ∃ z w, y = R.point z w := ⟨_,_,(point_vector _ y).symm⟩
    obtain ⟨x,u,rfl⟩ : ∃ x u, z = A.P.point x u := ⟨_,_,(point_vector _ z).symm⟩
    let l := move V (p.base (A.P.point x u)).symm
    exact (unpack_pair p x u (l.symm w)).trans
      (congrArg (R.point (A.P.point x u)) (l.apply_symm_apply w))
  continuous_toFun := by
    have h := both_cont A.P (V.pullback A.i)
    exact insert_cont p _ h.1 (rightV A V)
      ((pull_cont V A.i _ (proj_cont (SumP A V)) (rightV A V)).mp h.2)
  continuous_invFun := by
    let R := V.pullback p.origin
    have c := (proj_cont A.P).comp (proj_cont R)
    let v := fun u => (move V (p.base (R.proj u)).symm).symm (R.vector u)
    apply (join_cont A.P (V.pullback A.i) _ c (fun u => A.P.vector (R.proj u)) v).mpr
    refine ⟨(taut A.P).comp (proj_cont R),(pull_cont V A.i _ c v).mpr ?_⟩
    exact ((pull_cont V p.origin _ (proj_cont R) R.vector).mp (taut R)).congr
      (fun u => (move_back V (p.base (R.proj u)).symm _).symm)

private def act (z : A.P.Total) :=
  (move V (p.base z).symm).trans (p.iso z)

private def tubeMap := p.e ∘ splitHomeo p
private lemma tube_open : IsOpenEmbedding (tubeMap p) := p.op.comp (splitHomeo p).isOpenEmbedding
private lemma tube_pair (x : L) (u : A.P.Fiber x) (v : V.Fiber (A.i x)) :
    tubeMap p (packV A V x u v) =
      V.point (a.j (A.P.point x u)) (act p (A.P.point x u) v) := by
  change p.e (unpack p _) = _
  rw [unpack_pair]
  exact p.formula _ _

private lemma tube_fixed (x : L) (v : V.Fiber (A.i x)) :
    tubeMap p (packV A V x 0 v) = V.point (A.i x) v := by
  change p.e (unpack p _) = _
  rw [unpack_pair]
  exact (p.fixed x _).trans (move_point V (p.base (A.P.point x 0)).symm v)
end

section LiftCalculation
variable {a : Tube A} {V : PlaneBundle ℝ X} (p : Lift a V)

private lemma act_cont (z : Z → A.P.Total) (cz : Continuous z)
    (v : ∀ w, V.Fiber (A.i (A.P.proj (z w))))
    (cv : Continuous (fun w => V.point (A.i (A.P.proj (z w))) (v w))) :
    Continuous (fun w => V.point (a.j (z w)) (act p (z w) (v w))) :=
  (p.op.continuous.comp (insert_cont p z cz v cv)).congr (fun _ => p.formula _ _)

private lemma unact_cont (z : Z → A.P.Total) (_cz : Continuous z)
    (v : ∀ w, V.Fiber (a.j (z w)))
    (cv : Continuous (fun w => V.point (a.j (z w)) (v w))) :
    Continuous (fun w => V.point (A.i (A.P.proj (z w))) ((act p (z w)).symm (v w))) := by
  let f := fun w => insert p (z w) ((act p (z w)).symm (v w))
  have cf : Continuous f := by
    apply p.op.isInducing.continuous_iff.mpr
    refine cv.congr fun w => ?_
    change _ = p.e ((V.pullback p.origin).point _ _)
    rw [p.formula]
    exact congrArg (V.point _) ((act p _).apply_symm_apply _).symm
  exact ((pullbackTotal V p.origin).continuous.comp cf).congr fun w =>
    move_point V (p.base (z w)).symm _

private lemma act_fixed (x : L) (v : V.Fiber (A.i x)) :
    V.point (a.j (A.P.point x 0)) (act p (A.P.point x 0) v) = V.point (A.i x) v :=
  (tube_pair p x 0 v).symm.trans (tube_fixed p x v)

private lemma tube_zero (x : L) :
    tubeMap p ((SumP A V).point x 0) = V.point (A.i x) 0 := by
  rw [← pair_zero]
  exact tube_fixed p x 0

private lemma tube_zeros_sum (n : (SumP A V).Metric) :
    tubeMap p '' zeros (SumP A V) n = (fun x => V.point (A.i x) 0) '' univ := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [← point_vector (SumP A V) z] at hz ⊢
    rw [(zero_iff _ _ _ _).mp hz,tube_zero]
    exact mem_image_of_mem _ (mem_univ _)
  rintro ⟨x,_,rfl⟩
  exact ⟨_,(zero_iff _ _ _ _).mpr rfl,tube_zero p x⟩

end LiftCalculation
private lemma point_inj (V : PlaneBundle ℝ X) (x : X) : Function.Injective (V.point x) := by
  intro v w h
  exact Bundle.TotalSpace.mk_injective (F := (V.part (V.rank x)).F)
    (E := (V.part (V.rank x)).E) (⟨x,rfl⟩ : Level V.rank (V.rank x))
    ((Topology.IsEmbedding.sigmaMk («σ» := fun i => (V.part i).Total) (i := V.rank x)).injective h)

section SquareCalculation
variable (s : Square A D) {a : Tube A} {d : Tube D} {V : PlaneBundle ℝ Y}
  (p : Lift a (V.pullback s.f)) (r : Lift d V)

private def transport (z : A.P.Total) (y : D.P.Total) (h : s.f (a.j z) = d.j y) :
    V.Fiber (s.f (A.i (A.P.proj z))) ≃ₗ[ℝ] V.Fiber (D.i (D.P.proj y)) :=
  ((act p z).trans (move V h)).trans (act r y).symm

private lemma transport_cont (z : Z → A.P.Total) (cz : Continuous z) (y : Z → D.P.Total)
    (cy : Continuous y) (h : ∀ w, s.f (a.j (z w)) = d.j (y w))
    (v : ∀ w, V.Fiber (s.f (A.i (A.P.proj (z w)))))
    (cv : Continuous (fun w => V.point (s.f (A.i (A.P.proj (z w)))) (v w))) :
    Continuous (fun w => V.point (D.i (D.P.proj (y w)))
      (transport s p r (z w) (y w) (h w) (v w))) := by
  have ca := act_cont p z cz v ((pull_cont V s.f _ (A.i.continuous.comp
    ((proj_cont A.P).comp cz)) v).mpr cv)
  have ct := (pull_cont V s.f _ (a.j.continuous.comp cz)
    (fun w => act p (z w) (v w))).mp ca
  exact unact_cont r y cy (fun w => move V (h w) (act p (z w) (v w)))
    (ct.congr fun w => (move_point V (h w) _).symm)

private lemma transport_zero (x : L) (h : s.f (a.j (A.P.point x 0)) =
    d.j (D.P.point (s.g x) 0)) (v : V.Fiber (s.f (A.i x))) :
    transport s p r _ _ h v = move V (s.comm x) v := by
  let z := A.P.point x 0
  let y := D.P.point (s.g x) 0
  apply point_inj V (D.i (s.g x))
  rw [move_point,← act_fixed r (s.g x)]
  change V.point _ (act r y ((act r y).symm (move V h (act p z v)))) = _
  rw [LinearEquiv.apply_symm_apply,move_point]
  exact congrArg (pullbackTotal V s.f) (act_fixed p x v)

private lemma square_u (n : (SumP A (V.pullback s.f)).Metric) (m : (SumP D V).Metric) :
    OnePoint.map (pullbackTotal V s.f) ⁻¹' (OnePoint.some '' (tubeMap r '' zeros _ m)) =
      OnePoint.some '' (tubeMap p '' zeros _ n) := by
  rw [map_core_preimage,tube_zeros_sum,tube_zeros_sum]
  apply congrArg (Set.image OnePoint.some)
  ext z
  obtain ⟨x,v,rfl⟩ : ∃ x v, z = (V.pullback s.f).point x v :=
    ⟨_,_,(point_vector _ z).symm⟩
  rw [mem_preimage,Pull.lift_point]
  constructor
  · rintro ⟨b,_,he⟩
    have hb : D.i b = s.f x := congrArg V.proj he
    have hv : v = 0 := point_inj V _ (he.symm.trans (congrArg (fun y => V.point y 0) hb))
    obtain ⟨l,hl⟩ := (show x ∈ range A.i by rw [← s.cart]; exact ⟨b,hb⟩)
    subst x
    exact ⟨l,mem_univ _,congrArg ((V.pullback s.f).point _) hv.symm⟩
  rintro ⟨l,_,he⟩
  exact ⟨s.g l,mem_univ _,(congrArg (fun y => V.point y 0) (s.comm l).symm).trans
    (congrArg (pullbackTotal V s.f) he)⟩
end SquareCalculation

private lemma collapse_eq {M N : Type} {e : M → N} {y : N} {z : M}
    (h : collapse e ↑y = ↑z) : e z = y := by
  change inverse e y = _ at h
  unfold inverse at h
  split at h
  · rename_i he
    have eq := OnePoint.coe_eq_coe.mp h
    exact eq ▸ he.choose_spec
  · exact (OnePoint.infty_ne_coe _ h).elim

section SquareCalculation
variable (s : Square A D) {a : Tube A} {d : Tube D} (V : PlaneBundle ℝ Y)
  (p : Lift a (V.pullback s.f)) (r : Lift d V)

private abbrev Src := SumP A (V.pullback s.f)
private abbrev Q := (V.pullback s.f).pullback A.i

private def block (x : L) : (Src s V).Fiber x ≃ₗ[ℝ] (SumP D V).Fiber (s.g x) :=
  ((join A.P (Q s V) x).symm.trans
    ((s.normal x).prodCongr (move V (s.comm x)))).trans (join D.P (V.pullback D.i) _)

private def lin (z : (Src s V).Total) := (SumP D V).point (s.g ((Src s V).proj z))
  (block s V _ ((Src s V).vector z))

private lemma lin_pair (x : L) (u : A.P.Fiber x) (v : V.Fiber (s.f (A.i x))) :
    lin s V (packV A (V.pullback s.f) x u v) =
      packV D V (s.g x) (s.normal x u) (move V (s.comm x) v) := by
  change (SumP D V).point (s.g x) (block s V x (join A.P (Q s V) x (u,v))) = _
  rw [block,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

private lemma lin_zero (n : (Src s V).Metric) (m : (SumP D V).Metric) :
    lin s V ⁻¹' zeros _ m = zeros _ n := by
  ext z
  obtain ⟨x,u,rfl⟩ : ∃ x u, z = (Src s V).point x u := ⟨_,_,(point_vector _ z).symm⟩
  change (SumP D V).point (s.g x) (block s V x u) ∈ zeros _ m ↔ _
  rw [zero_iff,zero_iff,LinearEquiv.map_eq_zero_iff]

private lemma lin_scale (t : ℝ) (z : (Src s V).Total) :
    lin s V (fiberScale _ t z) = fiberScale _ t (lin s V z) := by
  obtain ⟨x,u,rfl⟩ : ∃ x u, z = (Src s V).point x u := ⟨_,_,(point_vector _ z).symm⟩
  exact congrArg ((SumP D V).point (s.g x)) (map_smul (block s V x) t u)

private lemma lin_cont (cl : Continuous s.linear) : Continuous (lin s V) := by
  let R := Src s V
  let x := R.proj
  let w := fun z => (join A.P (Q s V) (x z)).symm (R.vector z)
  have h := both_cont A.P (Q s V)
  have cx := proj_cont R
  have cg := s.g.continuous.comp cx
  apply (join_cont D.P (V.pullback D.i) _ cg (fun z => s.normal _ (w z).1)
    (fun z => move V (s.comm (x z)) (w z).2)).mpr
  refine ⟨cl.comp h.1,(pull_cont V D.i _ cg _).mpr ?_⟩
  have cu := (pull_cont (V.pullback s.f) A.i _ cx (fun z => (w z).2)).mp h.2
  exact ((pull_cont V s.f _ (A.i.continuous.comp cx) (fun z => (w z).2)).mp cu).congr
    (fun z => (move_point V (s.comm (x z)) _).symm)

private lemma initial {k : ℕ} (z : (Src s V).Total) (y : B)
    (e : Euclidean k ≃ₗ[ℝ] D.P.Fiber y) (J : Euclidean k)
    (he : s.linear (fstV A (V.pullback s.f) z) = D.P.point y (e J))
    (h : s.f (a.j (fiberScale A.P 0 (fstV A (V.pullback s.f) z))) =
      d.j (D.P.point y 0)) :
    lin s V z = packV D V y (e J)
      (transport s p r _ _ h (rightV A (V.pullback s.f) z)) := by
  obtain ⟨x,u,v,rfl⟩ := decompose A.P (Q s V) z
  have hy : s.g x = y := congrArg D.P.proj he
  subst y
  rw [lin_pair]
  have hn : s.normal x u = e J := by
    unfold fstV Q at he
    rw [first_pair,linear_point] at he
    exact point_inj D.P _ he
  rw [hn]
  have hv : rightV A (V.pullback s.f) (pair A.P (Q s V) x u v) = v :=
    congrArg Prod.snd ((join A.P (Q s V) x).symm_apply_apply (u,v))
  rw [hv]
  have aux (b : A.P.Fiber x) (hb : b = 0)
      (hh : s.f (a.j (A.P.point x b)) = d.j (D.P.point (s.g x) 0)) :
      transport s p r _ _ hh v = move V (s.comm x) v := by
    subst b
    exact transport_zero s p r x hh v
  exact congrArg (packV D V (s.g x) (e J))
    (aux ((0:ℝ) • ((join A.P (Q s V) x).symm (join A.P (Q s V) x (u,v))).1) (zero_smul ℝ _) h).symm

private lemma terminal (z : (Src s V).Total) (t : ℝ) (y : B) (u : D.P.Fiber y)
    (h : s.f (a.j (fiberScale A.P t (fstV A (V.pullback s.f) z))) =
      d.j (D.P.point y u)) :
    collapse (tubeMap r) (OnePoint.map (pullbackTotal V s.f)
      ↑(tubeMap p (fiberScale (Src s V) t z))) =
      ↑(packV D V y u (transport s p r _ _ h (t • rightV A (V.pullback s.f) z))) := by
  let w := (join A.P (Q s V) _).symm ((Src s V).vector z)
  let x := (Src s V).proj z
  have he : z = packV A (V.pullback s.f) x w.1 w.2 :=
    (point_vector _ _).symm.trans (congrArg ((Src s V).point x)
      ((join A.P (Q s V) x).apply_symm_apply _).symm)
  let b := fiberScale A.P t (fstV A (V.pullback s.f) z)
  let c := D.P.point y u
  have eq : tubeMap p (fiberScale (Src s V) t z) =
      (V.pullback s.f).point (a.j b) (act p b (t • w.2)) := by
    conv_lhs => rw [he,pair_scale]
    exact tube_pair p x (t • w.1) (t • w.2)
  rw [eq,OnePoint.map_some,Pull.lift_point]
  have et : V.point (s.f (a.j b)) (act p b (t • w.2)) =
      tubeMap r (packV D V y u (transport s p r b c h (t • w.2))) := by
    rw [tube_pair]
    change _ = V.point (d.j c) (act r c ((act r c).symm (move V h (act p b (t • w.2)))))
    rw [LinearEquiv.apply_symm_apply,move_point]
  rw [et,collapse_inside (tube_open r).injective]
  rfl
end SquareCalculation

private def Patch (P : PlaneBundle ℝ B) (f : Z → OnePoint P.Total)
    (g : I × Z → OnePoint P.Total) : Prop :=
  ∃ (n : ℕ) (b : I × Z → B)
    (frame : ∀ y : I × Z, Euclidean n ≃ₗ[ℝ] P.Fiber (b y))
    (F J : Z → ℝ → Euclidean n),
    Continuous (fun z : (I × Z) × Euclidean n => P.point (b z.1) (frame z.1 z.2)) ∧
    (∀ w, F w 0 = 0) ∧ (∀ w t, t ∈ I → HasDerivAt (F w) (J w t) t) ∧
    Continuous (fun z : Z × I => J z.1 z.2) ∧
    (∀ w, f w = ↑(P.point (b (0,w)) (frame (0,w) (J w 0)))) ∧
    (∀ t w, g (t,w) = ↑(P.point (b (t,w)) (frame (t,w) (F w t))))

section
variable (s : Square A D) {a : Tube A} {d : Tube D} (V : PlaneBundle ℝ Y)
  (p : Lift a (V.pullback s.f)) (r : Lift d V)

private def output (z : (Src s V).Total) (t : I) :=
  collapse (tubeMap r) (OnePoint.map (pullbackTotal V s.f)
    ↑(tubeMap p (fiberScale (Src s V) t z)))

/-- Transport the twisting frame along both tubes. Its coordinates on a ray
are simply t • v, so differentiability of the transport is unnecessary. -/
private lemma combine (z : Z → (Src s V).Total) (cz : Continuous z)
    {k l : ℕ} (b : I × Z → B)
    (e : ∀ y : I × Z, Euclidean k ≃ₗ[ℝ] D.P.Fiber (b y))
    (F J : Z → ℝ → Euclidean k)
    (ce : Continuous (fun q : (I × Z) × Euclidean k => D.P.point (b q.1) (e q.1 q.2)))
    (hz : ∀ w, F w 0 = 0)
    (hd : ∀ w t, t ∈ I → HasDerivAt (F w) (J w t) t)
    (cj : Continuous (fun q : Z × I => J q.1 q.2))
    (h0 : ∀ w, s.linear (fstV A (V.pullback s.f) (z w)) = D.P.point (b (0,w)) (e (0,w) (J w 0)))
    (h1 : ∀ t w, s.f (a.j (fiberScale A.P (t : I) (fstV A (V.pullback s.f) (z w)))) =
      d.j (D.P.point (b (t,w)) (e (t,w) (F w t))))
    (L : ∀ w, (Q s V).Fiber ((Src s V).proj (z w)) ≃ₗ[ℝ] Euclidean l)
    (cL : Continuous (fun q : Z × Euclidean l =>
      (Q s V).point ((Src s V).proj (z q.1)) ((L q.1).symm q.2)))
    (cv : Continuous (fun w => L w (rightV A (V.pullback s.f) (z w)))) :
    Patch (SumP D V) (fun w => ↑(lin s V (z w))) (fun q => output s V p r (z q.2) q.1) := by
  let u := fun q : I × Z => fiberScale A.P q.1 (fstV A (V.pullback s.f) (z q.2))
  have cu : Continuous u := (scale_cont A.P).comp (continuous_subtype_val.prodMap
    ((both_cont A.P (Q s V)).1.comp cz))
  let y := fun q : I × Z => D.P.point (b q) (e q (F q.2 q.1))
  have comm (q : I × Z) : s.f (a.j (u q)) = d.j (y q) := h1 _ _
  have cy : Continuous y := d.op.isInducing.continuous_iff.mpr
    ((s.f.continuous.comp (a.j.continuous.comp cu)).congr comm)
  have cb : Continuous b := (proj_cont D.P).comp cy
  let α := fun q : I × Z => transport s p r (u q) (y q) (comm q)
  let β := fun q : I × Z => (L q.2).symm.trans (α q)
  let M := Euclidean k × Euclidean l
  let n := Module.finrank ℝ M
  let R : M ≃L[ℝ] Euclidean n := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_pi,Fintype.card_fin])
  let E := fun q => (R.symm.toLinearEquiv.trans ((e q).prodCongr (β q))).trans
    (join D.P (V.pullback D.i) (b q))
  let v := fun w => L w (rightV A (V.pullback s.f) (z w))
  have evalE (q : I × Z) (u : Euclidean k) (w : Euclidean l) :
      E q (R (u,w)) = join D.P (V.pullback D.i) (b q) (e q u, β q w) :=
    congrArg (fun a : M => join D.P (V.pullback D.i) (b q) (e q a.1, β q a.2))
      (R.symm_apply_apply (u,w))
  refine ⟨n,b,E,fun w t => R (F w t,t • v w),fun w t => R (J w t,v w),?_,?_,?_,?_,?_,?_⟩
  · let x := fun q : (I × Z) × Euclidean n => (R.symm q.2).1
    let w := fun q : (I × Z) × Euclidean n => (R.symm q.2).2
    have cx : Continuous x := (R.symm.continuous.comp continuous_snd).fst
    have cw : Continuous w := (R.symm.continuous.comp continuous_snd).snd
    have c := cb.comp (continuous_fst (Y := Euclidean n))
    apply (join_cont D.P (V.pullback D.i) _ c (fun q => e q.1 (x q)) (fun q => β q.1 (w q))).mpr
    refine ⟨ce.comp (continuous_fst.prodMk cx),(pull_cont V D.i _ c _).mpr ?_⟩
    have cc := (proj_cont (Src s V)).comp (cz.comp
      (continuous_snd.comp (continuous_fst (Y := Euclidean n) (X := I × Z))))
    let val := fun q : (I × Z) × Euclidean n => (L q.1.2).symm (w q)
    have c1 := (pull_cont (V.pullback s.f) A.i _ cc val).mp
      (cL.comp ((continuous_snd.comp continuous_fst).prodMk cw))
    have c2 := (pull_cont V s.f _ (A.i.continuous.comp cc) val).mp c1
    exact transport_cont s p r _ (cu.comp continuous_fst) _ (cy.comp continuous_fst)
      (fun q => comm q.1) val c2
  · intro w
    dsimp only
    rw [hz,zero_smul]; exact map_zero R
  · intro w t ht
    have hv : HasDerivAt (fun r : ℝ => r • v w) (v w) t := by
      simpa using (hasDerivAt_id' t).smul_const (v w)
    exact R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ((hd w t ht).prodMk hv)
  · exact R.continuous.comp (cj.prodMk (cv.comp continuous_fst))
  · intro w
    apply congrArg OnePoint.some
    dsimp only
    rw [evalE]
    have aux (c : D.P.Fiber (b (0,w))) (hc : c = 0)
        (h : s.f (a.j (u (0,w))) = d.j (D.P.point (b (0,w)) c)) :
        lin s V (z w) = packV D V (b (0,w)) (e (0,w) (J w 0))
          (transport s p r _ _ h ((L w).symm (v w))) := by
      subst c
      unfold v
      rw [LinearEquiv.symm_apply_apply]
      exact initial s V p r _ _ _ _ (h0 w) h
    exact aux (e (0,w) (F w 0)) (by rw [hz,map_zero]) (comm (0,w))
  · intro t w
    dsimp only
    rw [evalE]
    have hv : β (t,w) ((t:ℝ) • v w) =
        α (t,w) ((t:ℝ) • rightV A (V.pullback s.f) (z w)) := by
      unfold β v
      rw [LinearEquiv.trans_apply,map_smul,LinearEquiv.symm_apply_apply]
      rfl
    rw [hv]
    exact terminal s V p r _ _ _ _ (h1 t w)
end
section
variable (s : Square A D) {a : Tube A} {d : Tube D} (V : PlaneBundle ℝ Y)
  (p : Lift a (V.pullback s.f)) (r : Lift d V)

private lemma twisted_charts (n : (Src s V).Metric) (n₀ : A.P.Metric) :
    InCharts (Src s V) n (SumP D V) (tubeMap p) (tubeMap r)
      (OnePoint.map (pullbackTotal V s.f)) (OnePoint.map (lin s V)) := by
  obtain ⟨W,ho,hW,h⟩ := charts s a d n₀
  let f := fstV A (V.pullback s.f)
  have cf : Continuous f := (both_cont A.P (Q s V)).1
  let U := f ⁻¹' W
  refine ⟨U,ho.preimage cf,?_,?_⟩
  · intro z hz
    rw [← point_vector _ z] at hz ⊢
    rw [(zero_iff _ _ _ _).mp hz,← pair_zero]
    change first A.P (Q s V) (pair A.P (Q s V) _ _ _) ∈ W
    rw [first_pair]
    exact hW ((zero_iff _ _ _ _).mpr rfl)
  intro z
  let j : U → W := fun w => ⟨f w.val,w.property⟩
  have cj : Continuous j := (cf.comp continuous_subtype_val).subtype_mk _
  obtain ⟨O,hO,hm,k,b,e,F,J,ce,hz,hd,cJ,h0,h1⟩ := h (j z)
  let x := (Src s V).proj
  obtain ⟨T,hT,ht,l,L,cL,cv⟩ := local_coordinates (Q s V) (x z.val)
  let G := j ⁻¹' O ∩ (fun w : U => x w.val) ⁻¹' T
  have hx : Continuous x := proj_cont _
  refine ⟨G,(hO.preimage cj).inter (hT.preimage (hx.comp continuous_subtype_val)),⟨hm,ht⟩,?_⟩
  let q : G → (Src s V).Total := fun w => w.val.val
  have cq : Continuous q := continuous_subtype_val.comp continuous_subtype_val
  let i : G → O := fun w => ⟨j w.val,w.property.1⟩
  have ci : Continuous i := (cj.comp continuous_subtype_val).subtype_mk _
  let y : G → T := fun w => ⟨x (q w),w.property.2⟩
  have cy : Continuous y := (hx.comp cq).subtype_mk _
  let g := Prod.map (id : I → I) i
  have cg : Continuous g := continuous_id.prodMap ci
  have h' : Patch (SumP D V) (fun w => ↑(lin s V (q w)))
      (fun w => output s V p r (q w.2) w.1) := by
    refine combine s V p r q cq (b ∘ g) (fun w => e (g w)) (F ∘ i) (J ∘ i)
      (ce.comp (cg.prodMap continuous_id)) (fun w => hz (i w)) (fun w => hd (i w))
      (cJ.comp (ci.prodMap continuous_id)) (fun w => OnePoint.coe_eq_coe.mp (h0 (i w)))
      (fun t w => (collapse_eq (e := d.j) (h1 t (i w))).symm) (fun w => L (y w))
      (cL.comp (cy.prodMap continuous_id)) ?_
    have cs := (both_cont A.P (Q s V)).2.comp cq
    exact cv.comp (cs.subtype_mk (fun w => w.property.2))
  exact h'
end

section Topology
variable (P : PlaneBundle ℝ X) [T2Space X]

private lemma hausdorff : T2Space P.Total := by
  have parts (k : ℕ) : T2Space (P.part k).Total := by
    let D := P.part k
    apply t2_iff_nhds.mpr
    intro x y h
    have cp := FiberBundle.continuous_proj D.F D.E
    have eq : x.proj = y.proj := tendsto_nhds_unique
      ((cp.tendsto x).mono_left inf_le_left) ((cp.tendsto y).mono_left inf_le_right)
    let e := trivializationAt D.F D.E x.proj
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    have hy : y ∈ e.source := e.mem_source.mpr (eq ▸ (e.mem_source.mp hx))
    apply e.toOpenPartialHomeomorph.injOn hx hy
    exact tendsto_nhds_unique
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hx)).mono_left inf_le_left)
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hy)).mono_left inf_le_right)
  unfold PlaneBundle.Total
  infer_instance

private lemma localCompact [CompactSpace X] : LocallyCompactSpace P.Total := by
  let := hausdorff P
  have : WeaklyLocallyCompactSpace P.Total := by
    constructor
    rintro ⟨k,x⟩
    let D := P.part k
    let e := (trivializationAt D.F D.E x.proj).toOpenPartialHomeomorph
    have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    let := FiniteDimensional.proper ℝ D.F
    let : CompactSpace (Level P.rank k) :=
      isCompact_iff_compactSpace.mp (isClosed_eq P.rank.continuous continuous_const).isCompact
    obtain ⟨K,hk,hm,hs⟩ := exists_compact_subset e.open_target (e.map_source hx)
    have hc := hk.image_of_continuousOn (e.continuousOn_invFun.mono hs)
    refine ⟨Sigma.mk k '' (e.symm '' K),hc.image continuous_sigmaMk,
      isOpenMap_sigmaMk.image_mem_nhds ?_⟩
    filter_upwards [e.open_source.mem_nhds hx,
      (e.continuousAt hx).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hm)] with y hy h
    exact ⟨e y,h,e.left_inv hy⟩
  infer_instance

end Topology

private lemma conjugate {M N Z : Type} [TopologicalSpace M] [TopologicalSpace N]
    (j : N → Z) (inj : Function.Injective j) (e : M ≃ₜ N) (z : OnePoint Z) :
    OnePoint.map e (collapse (j ∘ e) z) = collapse j z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    by_cases h : z ∈ range j
    · obtain ⟨y,rfl⟩ := h
      obtain ⟨w,rfl⟩ := e.surjective y
      rw [collapse_inside inj]
      change OnePoint.map e (collapse (j ∘ e) ↑((j ∘ e) w)) = _
      rw [collapse_inside (inj.comp e.injective),OnePoint.map_some]
    · have h' : z ∉ range (j ∘ e) := fun ⟨w,hw⟩ => h ⟨e w,hw⟩
      change OnePoint.map e (inverse _ _) = inverse _ _
      rw [inverse,inverse,dite_eq_right (show ¬∃ w, (j ∘ e) w = z from h'),
        dite_eq_right (show ¬∃ w, j w = z from h)]
      rfl

section Result
variable (s : Square A D) {a : Tube A} {d : Tube D} (V : PlaneBundle ℝ Y)
  (p : Lift a (V.pullback s.f)) (r : Lift d V)

private def overMap := splitHomeo r ∘ lin s V ∘ (splitHomeo p).symm

private lemma over_formula (z : A.P.Total) (v : (V.pullback s.f).Fiber (p.origin z)) :
    ∃ w, overMap s V p r (((V.pullback s.f).pullback p.origin).point z v) =
      (V.pullback r.origin).point (s.linear z) w ∧
        V.point (r.origin (s.linear z)) w = V.point (s.f (p.origin z)) v := by
  obtain ⟨x,u,rfl⟩ : ∃ x u, z = A.P.point x u := ⟨_,_,(point_vector _ z).symm⟩
  let z := A.P.point x u
  let y := D.P.point (s.g x) (s.normal x u)
  let v₀ := (move (V.pullback s.f) (p.base z).symm).symm v
  let w := move V (s.comm x) v₀
  refine ⟨move V (r.base y).symm w,?_,?_⟩
  · change unpack r (lin s V (packV A (V.pullback s.f) x u v₀)) = _
    rw [lin_pair,unpack_pair]
    rfl
  · exact (move_point V (r.base y).symm w).trans ((move_point V (s.comm x) v₀).trans
      (congrArg (pullbackTotal V s.f) (move_back (V.pullback s.f) (p.base z).symm v)))

private lemma zero_all (P : PlaneBundle ℝ L) : Continuous (fun x => P.point x 0) := by
  apply local_rank P.rank
  intro k
  apply (level_cont P k id (fun _ => 0)).mpr
  simp only [map_zero]
  exact Bundle.Trivialization.continuous_zeroSection ℝ

private lemma compare_sum (cmp : transverseChartComparison)
    [CompactSpace L] [CompactSpace B] [CompactSpace X] [CompactSpace Y] :
      Continuous (OnePoint.map (lin s V)) ∧
    ∃ F G : C(OnePoint (V.pullback s.f).Total,OnePoint (SumP D V).Total),
      ⇑F = OnePoint.map (lin s V) ∘ collapse (tubeMap p) ∧
      ⇑G = collapse (tubeMap r) ∘ OnePoint.map (pullbackTotal V s.f) ∧
      F.HomotopicRel G {∞} := by
  let := A.T.topologicalManifold.hausdorff
  let := D.T.topologicalManifold.hausdorff
  let := A.S.topologicalManifold.hausdorff
  let := D.S.topologicalManifold.hausdorff
  let := hausdorff V
  let := hausdorff (V.pullback s.f)
  let := localCompact V
  let := localCompact (V.pullback s.f)
  let := hausdorff (Src s V)
  let := hausdorff (SumP D V)
  let := localCompact (Src s V)
  obtain ⟨n⟩ := NormalModel.metrics (Src s V)
  obtain ⟨m⟩ := NormalModel.metrics (SumP D V)
  obtain ⟨n₀⟩ := A.model.metric inferInstance
  have cl := lin_cont s V (linear_cont s a d n₀ (charts s a d n₀))
  have cp := homogeneous_proper _ _ n m _ cl (zero_all _) (lin_zero s V n m) (lin_scale s V)
  have cu := OnePoint.continuous_map (pullbackTotal V s.f).continuous (Pull.pull_proper V s.f)
  refine ⟨OnePoint.continuous_map cl cp,?_⟩
  refine cmp _ n _ m _ _ (tube_open p) (tube_open r) ⟨_,cu⟩
    ⟨_,OnePoint.continuous_map cl cp⟩ rfl rfl (square_u s p r n m) ?_
    (twisted_charts s V p r n n₀)
  change OnePoint.map (lin s V) ⁻¹' (OnePoint.some '' zeros _ m) = _
  rw [map_core_preimage,lin_zero s V n m]
  rfl
end Result

theorem lifted : Expected.twisted := by
  intro cmp L B X Y _ _ _ _ _ _ _ _ A D s a d V p r
  let := D.T.topologicalManifold.hausdorff
  obtain ⟨cl,F,G,hF,hG,H⟩ := compare_sum s V p r cmp
  let e := splitHomeo p
  let f := splitHomeo r
  let u : C(OnePoint (V.pullback s.f).Total,OnePoint V.Total) :=
    ⟨_,OnePoint.continuous_map (pullbackTotal V s.f).continuous (Pull.pull_proper V s.f)⟩
  let b : C(OnePoint (SumP D V).Total,OnePoint (V.pullback r.origin).Total) :=
    ⟨_,f.onePointCongr.continuous⟩
  let l : C(OnePoint ((V.pullback s.f).pullback p.origin).Total,
      OnePoint (V.pullback r.origin).Total) :=
    ⟨_,b.continuous.comp (cl.comp e.onePointCongr.symm.continuous)⟩
  refine ⟨u,l,rfl,rfl,rfl,?_,b.comp F,b.comp G,?_,?_,H.comp_continuousMap b⟩
  · intro z v
    obtain ⟨w,hw,eq⟩ := over_formula s V p r z v
    exact ⟨w,congrArg OnePoint.some hw,eq⟩
  · funext z
    rw [ContinuousMap.comp_apply,hF,Function.comp_apply]
    have he : e.onePointCongr.symm (collapse p.e z) = collapse (tubeMap p) z := by
      apply e.onePointCongr.injective
      rw [Homeomorph.apply_symm_apply]
      exact (conjugate p.e p.op.injective e z).symm
    change _ = b (OnePoint.map (lin s V) (e.onePointCongr.symm (collapse p.e z)))
    rw [he]
  · funext z
    rw [ContinuousMap.comp_apply,hG,Function.comp_apply]
    exact conjugate r.e r.op.injective f (u z)

end Moving

theorem twisted : Expected.twisted := Moving.lifted

end IndexGeometry.TOP05.Transverse

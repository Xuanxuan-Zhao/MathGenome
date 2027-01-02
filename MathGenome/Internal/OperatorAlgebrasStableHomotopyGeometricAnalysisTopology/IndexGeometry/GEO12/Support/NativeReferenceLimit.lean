import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ComparisonEmbeddings
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HopfRinow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NativeReferenceLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.FixedAtlas

noncomputable section
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.LeviCivitaData
open P202.CurvatureData (CurvatureTensor RepresentsCurvature)
open Filter Set
namespace IndexGeometry.GEO12.NativeReference
open _root_.IndexGeometry.GEO12.Geometry Atlas Transport ReferenceSlice FixedAtlas MetricLimit NormalBounds

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ}

/-- A boundaryless presentation with the original preferred charts. -/
structure Presented (n : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  S : SmoothManifold n .euclidean X
  I : ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean)
  inc : ∀ x, I x = x.val
  [charts : ChartedSpace (ModelSpace n .euclidean) X]
  compatible : atlas (ModelSpace n .euclidean) X ⊆ S.smoothStructure.val
  [regular : IsManifold I ∞ X]

attribute [instance] Presented.top Presented.charts Presented.regular

abbrev Presented.native (P : Presented n) : Manifold :=
  @Manifold.mk n .euclidean P.X P.top P.S P.I P.inc P.charts P.compatible P.regular

theorem present {M : Manifold} {b : RiemannianMetric M} (hd : M.dim = n)
    (h : Injectivity b ρ) : ∃ P : Presented n, P.native = M := by
  rcases M with @⟨m,k,X,t,S,I,inc,c,hc,reg⟩
  change m = n at hd
  subst m
  cases k with
  | halfSpace =>
    obtain ⟨_,_,_,_,hf⟩ := h
    exact False.elim hf
  | euclidean => exact ⟨@Presented.mk n X t S I inc c hc reg,rfl⟩

section
variable {M : Manifold} {b : RiemannianMetric M}
  {m : P202.MetricData.RiemannianMetric M.presentation}
  {C : Connection (tangentBundle M.presentation)}

theorem lift_val (A : Field M.presentation) (x : M) :
    A.val x = tangentEquiv M x (liftField A x) :=
  (congrFun (back_field A.val) x).symm

theorem lift_cov (hm : Matches b m) (hc : IsLeviCivita m C)
    (A B : Field M.presentation) (x : M) :
    liftField (C.cov A B) x = nabla b (liftField A) (liftField B) x := by
  apply (tangentEquiv M x).injective
  rw [← lift_val]
  exact germ_val (cov_germ hm hc
    (show Germ (liftField A) A x from Eventually.of_forall (lift_val A))
    (show Germ (liftField B) B x from Eventually.of_forall (lift_val B)))

theorem lift_update {r : ℕ} (W : Fin r → Field M.presentation) (i : Fin r)
    (B : Field M.presentation) (x : M) :
    (fun j => liftField (Function.update W i B j) x) =
      Function.update (fun j => liftField (W j) x) i (liftField B x) := by
  funext j
  by_cases e : j = i
  · subst j; simp
  · simp [e]
end

variable (P : Presented n) (b : RiemannianMetric P.native)
  (m : P202.MetricData.RiemannianMetric P.S) (C : Connection (tangentBundle P.S))
  (T : CurvatureTensor P.S)

theorem jet_eq (hm : Matches b m) (hc : IsLeviCivita m C) (ht : RepresentsCurvature C T)
    (k : ℕ) (V : Fin (4+k) → Field P.S) :
    curvatureJet m C T k V =
      fun x => jet b (curvatureForm b) k x (fun i => liftField (M := P.native) (V i) x) := by
  induction k with
  | zero =>
    funext x
    rw [curvatureJet]
    simp only [lift_val (M := P.native), rm_eq b m C hm hc T ht]
    rfl
  | succ k ih =>
    funext x
    let W : Fin (4+k) → Field P.S := fun i => V i.succ
    let L := fun i => liftField (M := P.native) (W i)
    let X := liftField (M := P.native) (V 0)
    have hs := smooth_jet b (curvature_linear b) (curvature_smooth_form b) k
    have hv : ∀ i, VectorFieldOn P.native univ (L i) := fun i => lift_smooth (M := P.native) (W i)
    have he : (fun i => liftField (M := P.native) (V i) x) =
        Fin.cons (X x) (fun i => L i x) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
      · rw [Fin.cons_succ]
    rw [he, jet, spatial_eval b x hs.1 hs.2 isOpen_univ (mem_univ x)
      (show VectorFieldOn P.native univ X from lift_smooth (M := P.native) (V 0)) hv, curvatureJet]
    dsimp only [fieldD]
    rw [ih W, lift_val (M := P.native) (V 0)]
    refine congrArg₂ (· - ·) (derivative_eq isOpen_univ
      (hs.2 univ isOpen_univ L hv) (mem_univ x) (X x)) ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
    refine congrArg (jet b (curvatureForm b) k x) ?_
    exact (lift_update (M := P.native) W i (C.cov (V 0) (W i)) x).trans
      (congrArg (Function.update (fun j => L j x) i) (lift_cov hm hc (V 0) (W i) x))

theorem jet_bound (hm : Matches b m) (hc : IsLeviCivita m C) (ht : RepresentsCurvature C T)
    (hb : ∀ k, Bound b (jet b (curvatureForm b) k) (K k)) :
    CurvatureBounds m C T (fun k => |K k|) := by
  intro k V x hV
  rw [jet_eq P b m C T hm hc ht]
  apply (hb k x _).trans
  have hv (i) : size b x (liftField (M := P.native) (V i) x) ≤ 1 := by
    unfold size
    rw [← hm, ← lift_val]
    exact hV i
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.prod_nonneg
    fun i _ => Real.sqrt_nonneg _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one₀
      (fun i _ => Real.sqrt_nonneg _) (fun i _ => hv i)))

structure Witness (ρ : ℝ) (K : ℕ → ℝ) where
  metric : P202.MetricData.RiemannianMetric P.S
  conn : Connection (tangentBundle P.S)
  tensor : CurvatureTensor P.S
  flow : CurveFamily (P202.GeodesicData.Phase P.S)
  matched : Matches b metric
  lc : IsLeviCivita metric conn
  rep : RepresentsCurvature conn tensor
  maximal : P202.GeodesicData.IsMaximalFamily P.S conn flow
  radius : NormalRadius metric flow ρ
  bound : CurvatureBounds metric conn tensor (fun k => |K k|)

theorem witness_exists (hr : Injectivity b ρ)
    (hb : ∀ k, Bound b (jet b (curvatureForm b) k) (K k)) :
    Nonempty (Witness P b ρ K) := by
  obtain ⟨m,C,hm,hc,hF⟩ := hr
  change ∃ F, P202.GeodesicData.IsMaximalFamily P.S C F ∧ NormalRadius m F ρ at hF
  obtain ⟨F,hf,hn⟩ := hF
  obtain ⟨T,ht,_⟩ := representative b m C hm hc
  exact ⟨⟨m,C,T,F,hm,hc,ht,hf,hn,jet_bound P b m C T hm hc ht hb⟩⟩

def toSlice (w : Witness P b ρ K) (q : P.native)
    (h : Closed P.native) (hc : ConnectedSpace P.native) : Slice n ρ (fun k => |K k|) where
  X := P.X
  top := P.top
  compact := h.1
  connected := hc
  S := P.S
  g := w.metric
  C := w.conn
  T := w.tensor
  F := w.flow
  lc := w.lc
  curv := w.rep
  flow := w.maximal
  normal := w.radius
  bound := w.bound
  o := q

/-- Transfer the limiting metric back through the tangent equivalence. -/
def nativeMetric {M : Manifold} (g : P202.MetricData.RiemannianMetric M.presentation) :
    RiemannianMetric M where
  g x := (g.form x).compl₁₂ (tangentEquiv M x).toLinearMap (tangentEquiv M x).toLinearMap
  symm x v w := g.symmetric x _ _
  positive x v hv := g.positive x _ ((map_ne_zero_iff _ (tangentEquiv M x).injective).mpr hv)
  smooth U ho X Y hx hy := by
    intro x hu
    obtain ⟨A,ha⟩ := (smooth_iff ho X).mp hx x hu
    obtain ⟨B,hb⟩ := (smooth_iff ho Y).mp hy x hu
    apply ContMDiffAt.contMDiffWithinAt
    refine ((global_smooth (M := M) (P202.Geometry.LeviCivita.fieldPairing g A B) x (mem_univ x)).contMDiffAt
      univ_mem).congr_of_eventuallyEq ?_
    filter_upwards [ha,hb] with y hA hB
    change g.form y (field X y) (field Y y) = g.form y (A.val y) (B.val y)
    rw [hA,hB]

theorem native_matches {M : Manifold} (g : P202.MetricData.RiemannianMetric M.presentation) :
    Matches (nativeMetric (M := M) g) g := fun _ _ _ => rfl

open P202.CompleteExponentialData P202.DistanceData

theorem connected_limit {Y : Type} [MetricSpace Y] (p : Y)
    {S : SmoothManifold n .euclidean Y} (g : P202.MetricData.RiemannianMetric S)
    (hd : ∀ x y, lengthDistance g x y = dist x y) : ConnectedSpace Y := by
  refine { toNonempty := ⟨p⟩, toPreconnectedSpace := ?_ }
  apply preconnectedSpace_iff_univ.mpr
  apply isPreconnected_of_forall_pair
  intro x _ y _
  by_cases he : x = y
  · subst y
    exact ⟨{x},subset_univ _,rfl,rfl,isPreconnected_singleton⟩
  have hn : (pathLengths g x y).Nonempty := by
    by_contra h
    have e := hd x y
    rw [lengthDistance, not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at e
    exact he (dist_eq_zero.mp e.symm)
  obtain ⟨_,a,b,c,ha,hb,_⟩ := hn
  exact ⟨c '' Icc a b, subset_univ _, ⟨a,left_mem_Icc.mpr c.ordered,ha⟩,
    ⟨b,right_mem_Icc.mpr c.ordered,hb⟩, isPreconnected_Icc.image c c.continuousOn⟩

/-- Pass from ambient derivative tests to the relative tests on an open chart.
Only germs on each compact set have to agree eventually. -/
theorem smooth_transfer {D : Set (Euclidean n)} (ho : IsOpen D)
    {f F : ℕ → Euclidean n → ℝ} {g G : Euclidean n → ℝ}
    (h : LimitAtlas.smoothOnCompacts D f g)
    (hg : EqOn G g D)
    (hf : ∀ A, IsCompact A → A ⊆ D → ∀ᶠ i in atTop, ∀ x ∈ A, F i =ᶠ[𝓝 x] f i) :
    Pointed.smoothLimitOn D F G := by
  refine ⟨h.1.congr hg, fun A ha hs => ?_⟩
  obtain ⟨h1,h2⟩ := h.2 A ha hs
  constructor
  · filter_upwards [hf A ha hs,h1] with i hi hd
    exact fun x hx => ((hd x hx).congr_of_eventuallyEq (hi x hx)).contDiffWithinAt
  intro k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [hf A ha hs, Metric.tendstoUniformlyOn_iff.mp (h2 k) ε he] with i hi hε
  intro x hx
  have eg : G =ᶠ[𝓝 x] g := Filter.mem_of_superset (ho.mem_nhds (hs hx)) fun _ hy => hg hy
  rw [iteratedFDerivWithin_of_isOpen k ho (hs hx),
    iteratedFDerivWithin_of_isOpen k ho (hs hx), (eg.iteratedFDeriv ℝ k).eq_of_nhds,
    ((hi x hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact hε x hx

def pt (z : Euclidean n) : ModelSpace n .euclidean := ⟨z, mem_univ _⟩

def fullModel (n : ℕ) : ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean) :=
  ModelWithCorners.ofTargetUniv ℝ
    (Equiv.toPartialEquiv ⟨Subtype.val, pt, fun _ => rfl, fun _ => rfl⟩)
    rfl rfl continuous_subtype_val (continuous_id.subtype_mk _)

section Limit
variable {Y : Type} [TopologicalSpace Y] (S : SmoothManifold n .euclidean Y)
  (c : ℕ → ModelChart n .euclidean Y) (hc : ∀ j, c j ∈ S.smoothStructure.val)
  (cover : ∀ y, ∃ j, y ∈ (c j).source)

/-- Use the charts in which convergence was proved as all preferred charts. -/
@[instance_reducible] def limitCharts (cover : ∀ y, ∃ j, y ∈ (c j).source) : ChartedSpace (ModelSpace n .euclidean) Y where
  atlas := range c
  chartAt y := c (cover y).choose
  mem_chart_source y := (cover y).choose_spec
  chart_mem_atlas _ := mem_range_self _

include hc in
theorem regularLimit (cover : ∀ y, ∃ j, y ∈ (c j).source) :
    letI := limitCharts c cover
    IsManifold (fullModel n) ∞ Y := by
  let := limitCharts c cover
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩ x hx
  let e := (c j).symm.trans (c k)
  have hxe : pt x ∈ e.source := hx.1
  obtain ⟨U,ho,hxU,g,hd,he⟩ :=
    (S.smoothStructure.property.1.2 _ (hc j) _ (hc k)).1 (pt x) hxe
  apply (hd.contDiffAt (ho.mem_nhds hxU)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ho.mem_nhds hxU)] with z hz hzU
    exact (he (pt z) hz.1 hzU).symm
  · exact hx

def limitPresentation (hc : ∀ j, c j ∈ S.smoothStructure.val) (cover : ∀ y, ∃ j, y ∈ (c j).source) : Presented n where
  X := Y
  S := S
  I := fullModel n
  inc _ := rfl
  charts := limitCharts c cover
  compatible := by rintro _ ⟨i,rfl⟩; exact hc i
  regular := regularLimit S c hc cover
end Limit

section Coordinates
open ComparisonEmbeddings
open Support.AtlasComparison (extValue scalars)
variable {P Q : Presented n} {a : ModelChart n .euclidean P.X}
  {d : ModelChart n .euclidean Q.X}

def readChart {Y : Type} [TopologicalSpace Y] (e : ModelChart n .euclidean Y)
    (x : Y) := (e x).val

def invChart {Y : Type} [TopologicalSpace Y] (e : ModelChart n .euclidean Y)
    (z : Euclidean n) := e.symm (pt z)

theorem transition {Y : Type} [TopologicalSpace Y] {S : SmoothManifold n .euclidean Y}
    {e f : ModelChart n .euclidean Y}
    (he : e ∈ S.smoothStructure.val) (hf : f ∈ S.smoothStructure.val)
    {z : Euclidean n} (hz : pt z ∈ e.target) (hy : invChart e z ∈ f.source) :
    ContDiffAt ℝ ∞ (readChart f ∘ invChart e) z := by
  let t := e.symm.trans f
  have h : pt z ∈ t.source := ⟨hz,hy⟩
  obtain ⟨U,ho,hu,g,hg,ha⟩ := (S.smoothStructure.property.1.2 _ he _ hf).1 (pt z) h
  have hp : Continuous (pt (n := n)) := continuous_id.subtype_mk _
  apply (hg.contDiffAt (ho.mem_nhds hu)).congr_of_eventuallyEq
  filter_upwards [(t.open_source.preimage hp).mem_nhds h, ho.mem_nhds hu] with w hw hw'
  exact (ha (pt w) hw hw').symm

theorem read_smooth (ha : a ∈ P.S.smoothStructure.val) {x : P.X} (hx : x ∈ a.source) :
    ContMDiffAt P.I 𝓘(ℝ, Euclidean n) ∞ (readChart a) x := by
  let e := chart P.native x
  have h : x ∈ e.source := mem_chart_source _ _
  have he : e ∈ P.S.smoothStructure.val := P.compatible (chart_mem_atlas _ _)
  have hs := transition (S := P.S) he ha (z := (e x).val) (e.map_source h)
    (by change e.symm (e x) ∈ a.source; rwa [e.left_inv h])
  have hc : ContMDiffAt P.I 𝓘(ℝ, Euclidean n) ∞ (extChartAt P.I x) x :=
    contMDiffAt_extChartAt' h
  rw [← show extChartAt P.I x x = (e x).val from P.inc _] at hs
  apply (hs.contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds h] with y hy
  change readChart a y = readChart a (e.symm (pt (extChartAt P.I x y)))
  rw [show extChartAt P.I x y = (e y).val from P.inc _]
  exact congrArg (readChart a) (e.left_inv hy).symm

theorem inv_smooth (ha : a ∈ P.S.smoothStructure.val) {z : Euclidean n} (hz : pt z ∈ a.target) :
    ContMDiffAt 𝓘(ℝ, Euclidean n) P.I ∞ (invChart a) z := by
  have hp : Continuous (pt (n := n)) := continuous_id.subtype_mk _
  refine contMDiffAt_iff_target.mpr ⟨(a.symm.continuousAt hz).comp hp.continuousAt, ?_⟩
  let e := chart P.native (invChart a z)
  have he : e ∈ P.S.smoothStructure.val := P.compatible (chart_mem_atlas _ _)
  have hs := transition (S := P.S) ha he hz (mem_chart_source _ _)
  apply hs.contMDiffAt.congr_of_eventuallyEq
  exact Eventually.of_forall fun _ => P.inc _

theorem read_injective (ha : a ∈ P.S.smoothStructure.val) {x : P.X} (hx : x ∈ a.source) :
    Function.Injective (mfderiv P.I 𝓘(ℝ, Euclidean n) (readChart a) x) := by
  have he : invChart a ∘ readChart a =ᶠ[𝓝 x] id := by
    filter_upwards [a.open_source.mem_nhds hx] with y hy using a.left_inv hy
  have h1 := (read_smooth (P := P) ha hx).mdifferentiableAt (by simp)
  have h2 := (inv_smooth (P := P) ha (z := readChart a x) (a.map_source hx)).mdifferentiableAt (by simp)
  have H := he.mfderiv_eq (I := P.I) (I' := P.I)
  rw [mfderiv_comp x h2 h1, mfderiv_id] at H
  intro v w heq
  have hh := congrArg (mfderiv 𝓘(ℝ, Euclidean n) P.I (invChart a) (readChart a x)) heq
  change (_ ∘L _) v = (_ ∘L _) w at hh
  rw [H] at hh
  exact hh

variable {e : P.X → Q.X} {x : P.X}

theorem coord_germ (a : ModelChart n .euclidean P.X) (d : ModelChart n .euclidean Q.X)
    (e : P.X → Q.X) (hx : x ∈ a.source) :
    readChart d ∘ e =ᶠ[𝓝 x] coordMap a d e ∘ readChart a := by
  filter_upwards [a.open_source.mem_nhds hx] with y hy
  exact congrArg (readChart d ∘ e) (a.left_inv hy).symm

theorem coord_deriv (ha : a ∈ P.S.smoothStructure.val) (hd : d ∈ Q.S.smoothStructure.val)
    (hx : x ∈ a.source) (hy : e x ∈ d.source)
    (hs : ContMDiffAt P.I Q.I ∞ e x)
    (hz : DifferentiableAt ℝ (coordMap a d e) (a x).val) (v : Tangent P.native x) :
    mfderiv Q.I 𝓘(ℝ, Euclidean n) (readChart d) (e x) (mfderiv P.I Q.I e x v) =
      fderiv ℝ (coordMap a d e) (a x).val
        (mfderiv P.I 𝓘(ℝ, Euclidean n) (readChart a) x v) := by
  have H := (coord_germ (P := P) (Q := Q) a d e hx).mfderiv_eq
    (I := P.I) (I' := 𝓘(ℝ, Euclidean n))
  rw [mfderiv_comp x ((read_smooth (P := Q) hd hy).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)),
    mfderiv_comp x hz.mdifferentiableAt
      ((read_smooth (P := P) ha hx).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at H
  exact DFunLike.congr_fun H v

theorem embedding_native {U : Set P.X} (hu : IsOpen U)
    (h : embedding P.S Q.S U e) (hx : x ∈ U) :
    ContMDiffAt P.I Q.I ∞ e x ∧ Function.Injective (mfderiv P.I Q.I e x) := by
  obtain ⟨a,ha,d,hd,hx',hy,hz,hj⟩ := h.2.2 x hx
  have hcont : ContinuousAt e x :=
    (continuousOn_iff_continuous_domRestrict.mpr h.2.1.continuous).continuousAt (hu.mem_nhds hx)
  have hread := (hz.contMDiffAt.comp x (read_smooth (P := P) ha hx')).congr_of_eventuallyEq
    (coord_germ (P := P) (Q := Q) a d e hx')
  have hs : ContMDiffAt P.I Q.I ∞ e x := by
    apply ((inv_smooth (P := Q) hd (z := (d (e x)).val)
      (d.map_source hy)).comp x hread).congr_of_eventuallyEq
    filter_upwards [hcont (d.open_source.mem_nhds hy)] with y hY using (d.left_inv hY).symm
  refine ⟨hs, fun v w he => read_injective (P := P) ha hx' (hj ?_)⟩
  rw [← coord_deriv ha hd hx' hy hs (hz.differentiableAt (by simp)),
    ← coord_deriv ha hd hx' hy hs (hz.differentiableAt (by simp)), he]

open SmoothManifolds.BundleOperationsData
open SmoothManifolds (scalarContDiffAt_iff)

theorem coord_tangent (ha : a ∈ P.S.smoothStructure.val) (hx : x ∈ a.source)
    (v : Tangent P.native x) :
    ((TB P.native).trivialization ⟨a,ha⟩ ⟨x,tangentEquiv P.native x v⟩).2 =
      mfderiv P.I 𝓘(ℝ, Euclidean n) (readChart a) x v := by
  rw [(P202.MetricData.tangentRealization P.S).coordinates ⟨a,ha⟩ x hx]
  obtain ⟨c,hc,hv⟩ := (P202.MetricData.tangentStructure P.S).fiberCoordinates.isCoordinates a ha x hx
  funext i
  let π : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f := π ∘ readChart a
  have hf : ScalarOn P.native a.source f := fun y hy =>
    (π.contMDiff.contMDiffAt.comp y (read_smooth (P := P) ha hy)).contMDiffWithinAt
  have hs := (scalars P.native _ a.open_source f).mp hf x hx
  have heq : c i = scalarGerm P.S f x := by
    apply Subtype.ext
    rw [hc]
    simp only [scalarGerm, dite_eq_left hs]
    exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl)
  refine (hv (tangentEquiv P.native x v) i).trans ?_
  rw [heq]
  change scalarDerivative P.native.presentation f x (tangentEquiv P.native x v) = _
  rw [derivative_eq a.open_source hf hx]
  have hp : MDifferentiableAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, ℝ) π (readChart a x) :=
    π.differentiable.differentiableAt.mdifferentiableAt
  unfold Geometry.d f
  rw [mfderiv_comp_apply x hp ((read_smooth (P := P) ha hx).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, π.fderiv]
  rfl

theorem metric_chart (ha : a ∈ P.S.smoothStructure.val) (hx : x ∈ a.source)
    {b : RiemannianMetric P.native} {m : P202.MetricData.RiemannianMetric P.S}
    (hm : Matches b m) (v w : Tangent P.native x) :
    b.g x v w = ∑ i, ∑ j, mfderiv P.I 𝓘(ℝ, Euclidean n) (readChart a) x v i *
      (mfderiv P.I 𝓘(ℝ, Euclidean n) (readChart a) x w j * coefficients m a ha (a x).val i j) := by
  let c : TangentIndex P.S := ⟨a,ha⟩
  have hb : x ∈ (TB P.native).baseSet c := by
    rw [(P202.MetricData.tangentRealization P.S).baseSet]
    exact hx
  let E := (TB P.native).fiberCoordinates c x hb
  have ec (i : Fin n) : E.symm (Pi.single i 1) = coordinateVector c i x :=
    (TB P.native).fiberCoordinates_symm_apply c x hb _
  have ev (u : Tangent P.native x) : E (tangentEquiv P.native x u) =
      mfderiv P.I 𝓘(ℝ, Euclidean n) (readChart a) x u := coord_tangent ha hx u
  have eq : coefficients m a ha (a x).val = metricMatrix m c x :=
    congrArg (metricMatrix m c) (a.left_inv hx)
  rw [← hm, P202.Geometry.SmoothMetrics.bilinear_coordinates E]
  simp only [ec,ev,eq,metricMatrix]

theorem chartFrame_read (p : P.native) (hx : x ∈ (chart P.native p).source) (i : Fin n) :
    mfderiv P.I 𝓘(ℝ, Euclidean n) (readChart (chart P.native p)) x
      (chartFrame p x i) = Pi.single i 1 := by
  have H : readChart (chart P.native p) = extChartAt P.I p :=
    funext fun y => (P.inc _).symm
  rw [H]
  have hi := isInvertible_mfderiv_extChartAt (I := P.I) (x := p)
    (show x ∈ (extChartAt P.I p).source by simpa using hx)
  unfold chartFrame extend components
  refine (hi.inverse_apply_eq.mp rfl).symm.trans ?_
  rw [mfderiv_extChartAt_self]
  simp [basis]
  rfl

theorem pulled_eq (p : P.native) (z : Euclidean n)
    (hz : pt z ∈ (chart P.native p).target)
    (hd : d ∈ Q.S.smoothStructure.val) (hy : e (invChart (chart P.native p) z) ∈ d.source)
    (hs : ContMDiffAt P.I Q.I ∞ e (invChart (chart P.native p) z))
    {b : RiemannianMetric Q.native} {m : P202.MetricData.RiemannianMetric Q.S}
    (hm : Matches b m) (r t : Fin n) :
    Pointed.pulledCoefficient (M := P.native) (N := Q.native) e b p r t z =
    pulled m d hd (coordMap (chart P.native p) d e) r t z := by
  let a := chart P.native p
  let x := invChart a z
  have ha : a ∈ P.S.smoothStructure.val := P.compatible (chart_mem_atlas _ _)
  have hx : x ∈ a.source := a.map_target hz
  have hex : (a x).val = z := congrArg Subtype.val (a.right_inv hz)
  have hz' : DifferentiableAt ℝ (coordMap a d e) (a x).val := by
    rw [hex]
    exact ((read_smooth (P := Q) hd hy).comp z
      (hs.comp z (inv_smooth (P := P) ha hz))).contDiffAt.differentiableAt (by simp)
  have hc (i : Fin n) := coord_deriv ha hd hx hy hs hz' (chartFrame p x i)
  have hc' (i : Fin n) := (hc i).trans (congrArg (fderiv ℝ (coordMap a d e) (a x).val) (chartFrame_read p hx i))
  simp only [hex] at hc'
  have hi : P.I.symm z = pt z := by
    rw [← show P.I (pt z) = z from P.inc _, P.I.left_inv]
    exact Subtype.ext (P.inc _).symm
  have hxi : (extChartAt P.I p).symm z = x := congrArg a.symm hi
  change b.g (e ((extChartAt P.I p).symm z))
    (mfderiv P.I Q.I e _ (chartFrame p _ r)) (mfderiv P.I Q.I e _ (chartFrame p _ t)) = _
  rw [hxi, metric_chart (x := e x) hd hy hm]
  simp only [hc']
  rfl

end Coordinates

section Distances
open P202.Geometry.PiecewiseCurves (velocity_eq speed_integrable)
open P202.CurveData MeasureTheory
open scoped ENNReal
variable {P : Presented n} {b : RiemannianMetric P.native}
    {g : P202.MetricData.RiemannianMetric P.S}

theorem speed_eq (hm : Matches b g) {u : ℝ → P.X} {t : ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ) P.I 1 u t) (ht : t ∈ Ioo (0 : ℝ) 1) :
    speed g u t = size b (u t) (Geometry.velocity (M := P.native) u Geometry.unitInterval t) := by
  let a := chart P.native (u t)
  have ha : a ∈ P.S.smoothStructure.val := P.compatible (chart_mem_atlas _ _)
  have hx : u t ∈ a.source := mem_chart_source _ _
  let v := Geometry.velocity (M := P.native) u Geometry.unitInterval t
  have hv : HasVelocityAt P.S u t (tangentEquiv P.native (u t) v) := by
    refine ⟨hu.continuousAt,a,ha,hx,?_⟩
    have he := coord_tangent (P := P) ha hx v
    rw [(P202.MetricData.tangentRealization P.S).coordinates ⟨a,ha⟩ (u t) hx] at he
    rw [he]
    have h1 := (read_smooth (P := P) ha hx).mdifferentiableAt (by simp)
    have h2 := hu.mdifferentiableAt (by simp)
    have h3 := (h1.comp t h2).differentiableAt
    unfold v Geometry.velocity Geometry.unitInterval
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
      ← mfderiv_comp_apply t h1 h2, mfderiv_eq_fderiv]
    exact h3.hasFDerivAt.hasDerivAt
  unfold speed P202.MetricData.tangentNorm
  rw [velocity_eq hv, hm]
  rfl

theorem length_eq (hm : Matches b g) {l r : ℝ} (γ : PiecewiseC1Curve P.S l r)
    (hsub : Ioo l r ⊆ Ioo (0 : ℝ) 1)
    (hu : ∀ t ∈ Ioo l r, ContMDiffAt 𝓘(ℝ, ℝ) P.I 1 γ.toFun t) :
    ENNReal.ofReal (P202.CurveData.length g γ) =
      ∫⁻ t in Ioo l r, ENNReal.ofReal (size b (γ t) (Geometry.velocity (M := P.native) γ.toFun Geometry.unitInterval t)) := by
  rw [P202.CurveData.length, intervalIntegral.integral_of_le γ.ordered,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ofReal_integral_eq_lintegral_ofReal]
  · apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact congrArg ENNReal.ofReal (speed_eq hm (hu t ht) (hsub ht))
  · exact (speed_integrable g γ).1.mono_set Ioo_subset_Ioc_self
  · exact Eventually.of_forall fun _ => Real.sqrt_nonneg _

theorem to_native_curve {u : ℝ → P.X} {J : Set ℝ} (h : ContinuousOn u J)
    (hc : CoordinateC1On P.S u J) : ContMDiffOn 𝓘(ℝ, ℝ) P.I 1 u J := by
  intro t ht
  obtain ⟨a,ha,hx,f,hf,he,heq⟩ := hc t ht
  have hm : pt (f t) ∈ a.target := by rw [he]; exact a.map_source hx
  have hi := (inv_smooth (P := P) ha hm).of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hcomp := (hi.comp t hf.contMDiffAt).contMDiffWithinAt (s := J)
  apply hcomp.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [heq, (h t ht) (a.open_source.mem_nhds hx)] with s hs hs'
  rw [Function.comp_apply, ← hs]
  exact (a.left_inv hs').symm

def onePiece {u : ℝ → P.X} {l r : ℝ} (hl : l ≤ r)
    (h : ContinuousOn u (Icc l r)) (hc : CoordinateC1On P.S u (Icc l r)) :
    PiecewiseC1Curve P.S l r where
  ordered := hl
  toFun := u
  continuousOn := h
  pieces := 1
  node i := if i = 0 then l else r
  monotone_node := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  first_node := rfl
  last_node := rfl
  regular := by
    intro i
    fin_cases i
    exact hc

theorem from_native_curve {u : ℝ → P.X} {J : Set ℝ}
    (hu : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) P.I 1 u t) :
    CoordinateC1On P.S u J := by
  intro t ht
  let a := chart P.native (u t)
  have ha : a ∈ P.S.smoothStructure.val := P.compatible (chart_mem_atlas _ _)
  have hx : u t ∈ a.source := mem_chart_source _ _
  refine ⟨a,ha,hx,readChart a ∘ u,?_,rfl,EventuallyEq.rfl⟩
  exact (((read_smooth (P := P) ha hx).of_le (by simp)).comp t (hu t ht)).contDiffAt

open P202.Geometry.CompleteExponentialMinimizers
theorem lower_distance [PreconnectedSpace P.X] (hm : Matches b g) (x y : P.X) :
    ENNReal.ofReal (lengthDistance g x y) ≤ Geometry.distance b x y := by
  refine le_iInf fun u => le_iInf fun hu => le_iInf fun hx => le_iInf fun hy => ?_
  subst x y
  have ht : Tendsto (fun t : ℝ => (u t, u (1-t))) (𝓝[>] 0) (𝓝 (u 0,u 1)) := by
    apply Tendsto.prodMk_nhds
    · apply (hu.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t h1 h2
      exact ⟨le_of_lt h1,le_of_lt h2⟩
    · apply (hu.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (f := fun t : ℝ => 1-t)
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := 𝓝[>] (0:ℝ))).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t h1 h2
      exact ⟨sub_nonneg.mpr (le_of_lt h2), sub_le_self _ (le_of_lt h1)⟩
  apply le_of_tendsto ((ENNReal.continuous_ofReal.comp (lengthDistance_continuous g)).continuousAt.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (show (0:ℝ) < 1/2 by norm_num))] with t ht hlt
  change 0 < t at ht
  change t < 1/2 at hlt
  have hi : Icc t (1-t) ⊆ Ioo (0:ℝ) 1 := fun s hs =>
    ⟨ht.trans_le hs.1, hs.2.trans_lt (sub_lt_self _ ht)⟩
  have hd : ∀ s ∈ Icc t (1-t), ContMDiffAt 𝓘(ℝ, ℝ) P.I 1 u s :=
    fun s hs => (hu s (Ioo_subset_Icc_self (hi hs))).contMDiffAt
      (Icc_mem_nhds (hi hs).1 (hi hs).2)
  let γ := onePiece (P := P) (show t ≤ 1-t by linarith)
    (hu.continuousOn.mono (hi.trans Ioo_subset_Icc_self)) (from_native_curve hd)
  refine (ENNReal.ofReal_le_ofReal (lengthDistance_le_length g γ)).trans ?_
  rw [length_eq hm γ (Ioo_subset_Icc_self.trans hi)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))]
  exact lintegral_mono_set (Ioo_subset_Icc_self.trans (hi.trans Ioo_subset_Icc_self))

theorem upper_distance [ConnectedSpace P.X] (hm : Matches b g)
    (hcomp : P202.CompletenessData.LengthMetricComplete g) (x y : P.X) :
    Geometry.distance b x y ≤ ENNReal.ofReal (lengthDistance g x y) := by
  obtain ⟨C,hc⟩ := (Geo0701.C0103.exists_unique g).exists
  choose I q hq using P202.Geometry.GeodesicIVP.maximal_exists P.S g C hc
  let F : CurveFamily (P202.GeodesicData.Phase P.S) := ⟨I,q⟩
  have hf : P202.GeodesicData.IsMaximalFamily P.S C F := hq
  obtain ⟨v,γ,hx,hy,_,he,_,_,_,hl,_⟩ :=
    (P202.Geometry.HopfRinow.complete_conclusions g C hc hcomp F hf x).1 y
  have hgeo := P202.Geometry.MetricGeodesicCompleteness.metric_complete_geodesically_complete
    P.S g C hc hcomp
  have hdom : Icc (0:ℝ) 1 ⊆ (I ⟨x,v⟩).carrier := by
    rw [hgeo _ _ _ (hq ⟨x,v⟩)]
    exact subset_univ _
  have hv := P202.Geometry.GeodesicCriticalityCorners.geodesic_velocity_smoothFieldAlongOn
    C (I ⟨x,v⟩) (q ⟨x,v⟩) (hq ⟨x,v⟩).2.2.1 hdom
  have h1 := P202.Geometry.GeodesicCriticalityCorners.smooth_field_base_c1 hv
  have hn := to_native_curve (P := P) γ.continuousOn
    (P202.Geometry.PiecewiseCurves.CoordinateC1On.congr h1 he)
  refine iInf_le_of_le γ.toFun (iInf_le_of_le hn (iInf_le_of_le hx (iInf_le_of_le hy ?_)))
  rw [← hl, length_eq hm γ (Subset.rfl)
    (fun t ht => (hn t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)),
    Geometry.length, Geometry.unitInterval, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact le_rfl

theorem complete_native [ConnectedSpace P.X] (hm : Matches b g)
    (hcomp : P202.CompletenessData.LengthMetricComplete g) : Pointed.completeMetric b := by
  obtain ⟨d,ht,hd,hs⟩ := hcomp
  let d' := d.replaceTopology ht.symm
  let : MetricSpace P.X := d'
  have he : d' = d := MetricSpace.replaceTopology_eq d ht.symm
  have : CompleteSpace P.X := by change @CompleteSpace P.X d'.toUniformSpace; rwa [he]
  have eq (x y : P.X) : Geometry.distance b x y = edist x y := by
    have h : lengthDistance g x y = dist x y := (hd x y).symm
    rw [edist_dist, ← h]
    exact le_antisymm (upper_distance hm ⟨d,ht,hd,hs⟩ x y) (lower_distance hm x y)
  intro u hu
  have H : CauchySeq (fun i => (u i : P.X)) := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hu ε hε
    exact ⟨N,fun i hi j hj => (eq (u i) (u j)) ▸ hN i hi j hj⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete H
  refine ⟨y,fun ε hε => ?_⟩
  filter_upwards [EMetric.tendsto_nhds.mp hy ε hε] with i hi
  rw [eq]
  exact hi

end Distances

section Convergence
open ComparisonEmbeddings _root_.IndexGeometry.GEO12.Pointed
variable {P : Presented n}

theorem inv_model (z : Euclidean n) : P.I.symm z = pt z := by
  rw [← show P.I (pt z) = z from P.inc _, P.I.left_inv]
  exact Subtype.ext (P.inc _).symm

theorem target_eq (p : P.native) :
    (extChartAt P.I p).target = {z | pt z ∈ (chart P.native p).target} := by
  rw [extChartAt_target]
  ext z
  change (P.I.symm z ∈ (chart P.native p).target ∧ z ∈ range P.I) ↔ _
  rw [inv_model]
  exact and_iff_left ⟨pt z,P.inc _⟩

theorem coefficient_eq (p : P.native) {z : Euclidean n} (hz : pt z ∈ (chart P.native p).target)
    {b : RiemannianMetric P.native} {m : P202.MetricData.RiemannianMetric P.S}
    (hm : Matches b m) (r t : Fin n) :
    coefficient b p r t z =
      coefficients m (chart P.native p) (P.compatible (chart_mem_atlas _ _)) z r t := by
  let a := chart P.native p
  let x := invChart a z
  have hx : x ∈ a.source := a.map_target hz
  have hxi : (extChartAt P.I p).symm z = x := congrArg a.symm (inv_model (P := P) z)
  change b.g ((extChartAt P.I p).symm z) (chartFrame p _ r) (chartFrame p _ t) = _
  rw [hxi, ← hm]
  change P202.MetricData.pairing m x (field (coordField p r) x) (field (coordField p t) x) = _
  rw [frame_eq p x hx,frame_eq p x hx]
  rfl

theorem convergence (p : P.native)
    (Q : ℕ → Presented n) (U : ℕ → Set P.X) (e : ∀ i, P.X → (Q i).X)
    (hu : ∀ i, IsOpen (U i))
    (hex : ∀ A, IsCompact A → ∀ᶠ i in atTop, A ⊆ U i)
    (hs : ∀ i, ∀ x ∈ U i, ContMDiffAt P.I (Q i).I ∞ (e i) x)
    (B : ∀ i, RiemannianMetric (Q i).native) (m : ∀ i, P202.MetricData.RiemannianMetric (Q i).S)
    (hm : ∀ i, Matches (B i) (m i))
    (g : P202.MetricData.RiemannianMetric P.S)
    (d : ∀ i, ModelChart n .euclidean (Q i).X) (hd : ∀ i, d i ∈ (Q i).S.smoothStructure.val)
    (h : let a := chart P.native p
         let D := {z | pt z ∈ a.target}
         (∀ A, IsCompact A → A ⊆ D → ∀ᶠ i in atTop, ∀ x ∈ A,
           e i (invChart a x) ∈ (d i).source) ∧
         ∀ r t, LimitAtlas.smoothOnCompacts D
           (fun i => pulled (m i) (d i) (hd i) (coordMap a (d i) (e i)) r t)
           (fun x => coefficients g a (P.compatible (chart_mem_atlas _ _)) x r t))
    (r t : Fin n) :
    smoothLimitOn (extChartAt P.I p).target
      (fun i => pulledCoefficient (M := P.native) (N := (Q i).native) (e i) (B i) p r t)
      (coefficient (nativeMetric (M := P.native) g) p r t) := by
  let a := chart P.native p
  let D := {z | pt z ∈ a.target}
  have hp : Continuous (pt (n := n)) := continuous_id.subtype_mk _
  have ho : IsOpen D := a.open_target.preimage hp
  have hc : ContinuousOn (invChart a) D :=
    a.symm.continuousOn.comp hp.continuousOn (fun _ hx => hx)
  rw [target_eq]
  refine smooth_transfer ho (h.2 r t) (fun z hz =>
    coefficient_eq p hz (native_matches (M := P.native) g) r t) ?_
  intro A hA ha
  filter_upwards [h.1 A hA ha,hex _ (hA.image_of_continuousOn (hc.mono ha))] with i hi hU
  intro x hx
  have hcx := hc.continuousAt (ho.mem_nhds (ha hx))
  have hxU := hU (mem_image_of_mem (invChart a) hx)
  have he := (hs i _ hxU).continuousAt.comp hcx
  filter_upwards [ho.mem_nhds (ha hx), hcx ((hu i).mem_nhds hxU),
    he ((d i).open_source.mem_nhds (hi x hx))] with z hz hzU hzd
  exact pulled_eq p z hz (hd i) hzd (hs i _ hzU) (hm i) r t

end Convergence

end IndexGeometry.GEO12.NativeReference

namespace IndexGeometry.GEO12.Support.NativeReferenceLimit
open NativeReference ReferenceSlice FixedAtlas

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem result : Specs.IndexGeometry.GEO12.nativeReferenceLimit := by
  intro n ρ hρ K A q B H
  choose P hP using fun i => present (H i).1 (H i).2.2.2.1
  have hA : (fun i => (P i).native) = A := funext hP
  clear hP
  subst A
  let w := fun i => (witness_exists (P i) (B i) (H i).2.2.2.1 (H i).2.2.2.2).some
  let s := fun i => toSlice (P i) (B i) (w i) (q i) (H i).2.1 (H i).2.2.1
  obtain ⟨φ,Y,dY,proper,p,S,g,U,e,c,hc,d,hd,hφ,hdist,hcomplete,hnest,hex,he,cover,hconv⟩ :=
    ComparisonEmbeddings.compactness n ρ hρ (fun k => |K k|) s
  let L := limitPresentation S c hc cover
  let Q := fun i => P (φ i)
  have hopen := fun i => (he i).1
  have hemb := fun i => (he i).2.2.2.2
  have hs := fun i x (hx : x ∈ U i) =>
    embedding_native (P := L) (Q := Q i) (e := e i) (hopen i) (hemb i) hx
  let E : Pointed.Comparison (A := fun i => (Q i).native) (M := L.native) p (fun i => q (φ i)) :=
    { domain := U
      map := e
      opened := hopen
      nested := hnest
      exhausts := hex
      openImage := Eventually.of_forall fun i => (hemb i).1
      pointedEmbedding := Eventually.of_forall fun i =>
        ⟨rfl,(he i).2.2.1,(he i).2.2.2.1,fun x hx => (hs i x hx).1.contMDiffWithinAt,
          fun x hx => (hs i x hx).2,(hemb i).2.1⟩ }
  have hconn : ConnectedSpace L.X := connected_limit (Y := Y) p g hdist
  have hlen : P202.CompletenessData.LengthMetricComplete g :=
    ⟨dY,rfl,fun x y => (hdist x y).symm,hcomplete⟩
  refine ⟨φ,L.native,p,nativeMetric (M := L.native) g,E,hφ,rfl,rfl,hconn,
    complete_native (P := L) (native_matches (M := L.native) g) hlen,?_⟩
  intro a r t
  let j := (cover a).choose
  exact convergence (P := L) a Q U e hopen hex (fun i x hx => (hs i x hx).1)
    (fun i => B (φ i)) (fun i => (w (φ i)).metric) (fun i => (w (φ i)).matched)
    g (fun i => d i j) (fun i => hd i j) (hconv j) r t

end IndexGeometry.GEO12.Support.NativeReferenceLimit

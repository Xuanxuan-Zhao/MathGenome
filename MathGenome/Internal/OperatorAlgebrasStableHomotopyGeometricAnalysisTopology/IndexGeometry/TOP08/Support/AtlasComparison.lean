import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Equivalences
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Smooth
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.GEO12 IndexGeometry.GEO12.Atlas SmoothManifolds Set Filter
open IndexGeometry.GEO12.Support.AtlasComparison
namespace IndexGeometry.TOP08.Atlas

theorem boundary : Specs.IndexGeometry.TOP08.Atlas.boundary := by
  intro M
  ext x
  change M.model.IsBoundaryPoint x ↔ x ∈ intrinsicBoundary M.presentation
  rw [intrinsicBoundary_iff_chart _ (chart M x) (M.compatible (chart_mem_atlas _ x))
    x (mem_chart_source _ _), mem_modelFace_iff_not_mem_interior, ← extValue]
  have h := (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).not.symm
  unfold ModelWithCorners.IsInteriorPoint at h
  simpa only [not_not, modelRange] using h

theorem invariants : Specs.IndexGeometry.TOP08.Atlas.invariants := by
  intro M N f h x
  have hf := (maps M N f).mp h
  let L := differential M.presentation N.presentation f hf x
  have a := MapClasses.smooth_tangent_invariants M.presentation N.presentation f hf x L
    (differential_spec _ _ _ hf x)
  have b := MapClasses.linear_invariants (V := Tangent M x) (W := Tangent N (f x))
    (V' := TangentData.TangentSpace M.presentation x)
    (W' := TangentData.TangentSpace N.presentation (f x)) (tangentEquiv M x) (tangentEquiv N (f x))
    (mfderiv M.model N.model f x).toLinearMap L (differentialComparison M N f hf x)
  exact ⟨a.1.trans b.1.symm, a.2.1.trans b.2.1.symm, a.2.2.trans b.2.2.symm⟩

theorem embeddings : Specs.IndexGeometry.TOP08.Atlas.embeddings := by
  intro M N f
  constructor
  · rintro ⟨⟨h, hi⟩, e⟩
    exact ⟨(maps M N f).mp h, e.injective, fun x =>
      (invariants M N f h x).2.1.mpr (hi x), e.toHomeomorph, fun _ => rfl⟩
  · rintro ⟨hf, _, hi, e, he⟩
    have h := (maps M N f).mpr hf
    refine ⟨⟨h, fun x => (invariants M N f h x).2.1.mp (hi x)⟩, ?_⟩
    exact (show Subtype.val ∘ e = f from funext he) ▸
      (Topology.IsEmbedding.subtypeVal.comp e.isEmbedding)

variable {B M : Space} {i : BoundaryMarking B M}

def stripEquiv (c : CollarChart i) : B × Set.Ico (0 : ℝ) c.width ≃ₜ c.patch where
  toFun p := ⟨c.enter (p.1, p.2.val), c.into _ p.2.property⟩
  invFun y := ((c.coord y).1, ⟨(c.coord y).2, c.bounds y⟩)
  left_inv p := by
    apply Prod.ext
    · exact congrArg (@Prod.fst B ℝ) (c.left (p.1,p.2.val) p.2.property)
    · exact Subtype.ext (congrArg Prod.snd (c.left (p.1,p.2.val) p.2.property))
  right_inv y := Subtype.ext (c.right y)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact c.smooth.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) (fun p => p.2.property)
  continuous_invFun := c.inverseSmooth.continuous.fst.prodMk
    (c.inverseSmooth.continuous.snd.subtype_mk _)

theorem stripBoundary (c : CollarChart i) (p : B × Set.Ico (0 : ℝ) c.width) :
    c.enter (p.1,p.2.val) ∈ JointTopology.boundary M.presentation ↔ p.2.val = 0 := by
  rw [← boundary M]
  constructor
  · intro h
    by_contra hn
    exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (c.inside _ ⟨lt_of_le_of_ne p.2.property.1 (Ne.symm hn), p.2.property.2⟩) h
  · intro h
    rw [h, c.zero]
    obtain ⟨U, _, hu⟩ := i.face
    exact (show i.incl p.1 ∈ U ∩ M.model.boundary M by rw [← hu]; exact mem_range_self _).2

theorem stripOpen (c : CollarChart i) :
    Topology.IsOpenEmbedding (fun p : B × Set.Ico (0 : ℝ) c.width =>
      c.enter (p.1, p.2.val)) :=
  c.patch.isOpen.isOpenEmbedding_subtypeVal.comp (stripEquiv c).isOpenEmbedding

open JointTopology.HandleData
open ModelData
variable {d : ℕ} {s : Set (ModelData.Euclidean d)} {x : s}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Plot (g : s → E) (x : s) := ambient id s g x

theorem Plot.cont {g : s → E} (h : Plot g x) : ContinuousAt g x := by
  obtain ⟨U, ho, hx, G, hd, he⟩ := h
  exact ((hd.continuousOn.continuousAt (ho.mem_nhds hx)).comp
    continuous_subtype_val.continuousAt).congr he

theorem Plot.pair {g : s → E} {f : s → F} (h : Plot g x) (k : Plot f x) :
    Plot (fun y => (g y,f y)) x := by
  obtain ⟨U, ho, hx, G, hd, he⟩ := h
  obtain ⟨V, vo, vx, H, vd, ve⟩ := k
  refine ⟨U ∩ V, ho.inter vo, ⟨hx,vx⟩, fun y => (G y,H y),
    (hd.mono inter_subset_left).prodMk (vd.mono inter_subset_right), ?_⟩
  filter_upwards [he, ve] with y hy hy' using Prod.ext hy hy'

theorem Plot.comp {g : s → E} {f : s → F} (h : Plot g x)
    {U : Set E} (ho : IsOpen U) (hx : g x ∈ U) {H : E → F}
    (hd : ContDiffOn ℝ ∞ H U) (he : H ∘ g =ᶠ[𝓝 x] f) : Plot f x := by
  obtain ⟨V, vo, vx, G, vd, ve⟩ := h
  have hn : V ∩ G ⁻¹' U ∈ 𝓝 x.val :=
    inter_mem (vo.mem_nhds vx) ((vd.continuousOn.continuousAt (vo.mem_nhds vx))
      (ho.mem_nhds (show G x.val ∈ U by rw [show G x.val = g x from ve.eq_of_nhds]; exact hx)))
  obtain ⟨W, hw, wo, wx⟩ := mem_nhds_iff.mp hn
  refine ⟨W, wo, wx, H ∘ G, hd.comp (vd.mono (hw.trans inter_subset_left))
    (fun y hy => (hw hy).2), ?_⟩
  filter_upwards [ve, he] with y hy hy' using (congrArg H hy).trans hy'

theorem chartPlot {g : s → M} (hc : ContinuousAt g x)
    (h : Plot (extChartAt M.model (g x) ∘ g) x) :
    charts M.presentation s g x := by
  refine ⟨hc, ?_⟩
  intro a ha hx
  have hi := (maps M M id).mp contMDiff_id
  obtain ⟨U, ho, hu, H, hd, he⟩ := (hi (g x)).2 (chart M (g x))
    (M.compatible (chart_mem_atlas _ _)) a ha (mem_chart_source _ _) hx
  change (chart M (g x) (g x)).val ∈ U at hu
  rw [← extValue] at hu
  apply h.comp ho hu hd
  filter_upwards [hc.eventually he] with y hy
  simpa only [Function.comp_apply, extValue, id_eq] using hy

theorem plotChart {g : s → M} (h : charts M.presentation s g x) :
    Plot (extChartAt M.model (g x) ∘ g) x := by
  unfold Plot
  simp only [Function.comp_def, extValue]
  exact h.2 (chart M (g x)) (M.compatible (chart_mem_atlas _ _)) (mem_chart_source _ _)

theorem Plot.extend [FiniteDimensional ℝ F] {n : ℕ} {g : s → ModelData.Euclidean n}
    {f : s → F} (h : Plot g x) (A : Set (ModelData.Euclidean n))
    (ha : ExtendsAt A (g x)) (hg : ∀ᶠ y in 𝓝 x, g y ∈ A)
    {U : Set (ModelData.Euclidean n)} (hu : U ∈ 𝓝[A] g x)
    {H : ModelData.Euclidean n → F} (hd : ContDiffOn ℝ ∞ H U)
    (he : H ∘ g =ᶠ[𝓝 x] f) : Plot f x := by
  obtain ⟨V, vo, vx, G, vd, ve⟩ := ha F H U hu hd
  apply h.comp vo vx vd
  filter_upwards [(tendsto_nhdsWithin_iff.mpr ⟨h.cont, hg⟩).eventually ve, he]
    with y hy hy' using hy.trans hy'

def splitLast (n : ℕ) : ModelData.Euclidean (n+1) ≃L[ℝ] ModelData.Euclidean n × ℝ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun v => (fun i : Fin n => v i.castSucc, v (Fin.last n))
    invFun := fun p => Fin.snoc p.1 p.2
    left_inv := by intro v; exact Fin.snoc_init_self v
    right_inv := by intro p; ext <;> simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem Plot.strip [FiniteDimensional ℝ F] {n : ℕ} {g : s → ModelData.Euclidean n × ℝ}
    {f : s → F} (h : Plot g x) (hg : ∀ᶠ y in 𝓝 x, 0 ≤ (g y).2)
    {U : Set (ModelData.Euclidean n × ℝ)} (hu : U ∈ 𝓝[{z | 0 ≤ z.2}] g x)
    {H : ModelData.Euclidean n × ℝ → F} (hd : ContDiffOn ℝ ∞ H U)
    (he : H ∘ g =ᶠ[𝓝 x] f) : Plot f x := by
  let L := splitLast n
  let k := L.symm ∘ g
  have hk : Plot k x := h.comp isOpen_univ (mem_univ _) L.symm.contDiff.contDiffOn
    EventuallyEq.rfl
  have heq (y) : L (k y) = g y := L.apply_symm_apply _
  have hm : ∀ᶠ y in 𝓝 x, k y ∈ ModelData.halfSpaceSet (n+1) := by
    filter_upwards [hg] with y hy
    change 0 ≤ (L (k y)).2
    rwa [heq]
  have ht : Tendsto L (𝓝[ModelData.halfSpaceSet (n+1)] k x)
      (𝓝[{z | 0 ≤ z.2}] g x) := by
    rw [← heq x]
    exact L.continuous.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hz => hz)
  apply hk.extend _ (localizeExtension (Seeley.halfSpaceExtension n) _) hm (ht hu)
    (hd.comp L.contDiff.contDiffOn (mapsTo_preimage _ _))
  filter_upwards [he] with y hy
  change H (L (k y)) = f y
  rw [heq]
  exact hy

theorem plotInverse (c : CollarChart i) (g : s → B × Set.Ico (0 : ℝ) c.width)
    (h : charts M.presentation s (fun y => ((stripEquiv c (g y)).val)) x) :
    pair (charts B.presentation) (ambient Subtype.val) s g x := by
  let k := stripEquiv c ∘ g
  have hc : ContinuousAt k x := Topology.IsEmbedding.subtypeVal.continuousAt_iff.mpr h.1
  have hk : ContinuousAt g x := by
    simpa only [k, Function.comp_def, Homeomorph.symm_apply_apply] using
      (stripEquiv c).symm.continuous.continuousAt.comp (f := k) hc
  have hp : Plot (extChartAt M.model (k x) ∘ k) x := plotChart (M := M)
    (g := fun y => (k y).val) h
  let I := B.model.prod 𝓘(ℝ, ℝ)
  have hn := c.inverseSmooth.continuous.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) (c.coord (k x)))
  rw [← map_extChartAt_symm_nhdsWithin_range (I := M.model) (k x)] at hn
  have hd := (contMDiff_iff.mp c.inverseSmooth).2 (k x) (c.coord (k x))
  have hh : Plot (fun y => (extChartAt B.model (g x).1 (g y).1, (g y).2.val)) x := by
    have ha : ExtendsAt (range M.model) (extChartAt M.model (k x) (k x)) := by
      simp only [modelRange]
      exact allModels Seeley.halfSpaceExtension _ _ _
    refine hp.extend _ ha ?_ (inter_mem (extChartAt_target_mem_nhdsWithin
      (I := M.model) (k x)) hn) hd ?_
    · filter_upwards with y
      exact ⟨_, rfl⟩
    · filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := M.model) (k x))]
        with y hy
      simp only [Function.comp_apply, (extChartAt M.model (k x)).left_inv hy, extChartAt_prod]
      have eq (z) : c.coord (k z) = ((g z).1, (g z).2.val) :=
        c.left _ (g z).2.property
      rw [eq, eq]
      rfl
  exact ⟨chartPlot hk.fst (hh.comp isOpen_univ (mem_univ _) contDiff_fst.contDiffOn
    EventuallyEq.rfl), hh.comp isOpen_univ (mem_univ _) contDiff_snd.contDiffOn EventuallyEq.rfl⟩

theorem plotForward (c : CollarChart i) (g : s → B × Set.Ico (0 : ℝ) c.width)
    (h : pair (charts B.presentation) (ambient Subtype.val) s g x) :
    charts M.presentation s (fun y => ((stripEquiv c (g y)).val)) x := by
  let k := fun y => ((g y).1, (g y).2.val)
  let I := B.model.prod 𝓘(ℝ, ℝ)
  let T : Set (B × ℝ) := {p | p.2 ∈ Ico 0 c.width}
  have ht : Plot (fun y => (g y).2.val) x := h.2
  have hc : ContinuousAt k x := h.1.1.prodMk_nhds ht.cont
  have hm : ∀ y, k y ∈ T := fun y => (g y).2.property
  have hp : Plot (extChartAt I (k x) ∘ k) x := by
    unfold I
    rw [extChartAt_prod]
    exact (plotChart (M := B) (g := Prod.fst ∘ g) h.1).pair ht
  have hf := c.smooth.continuousOn (k x) (hm x)
  refine chartPlot (g := c.enter ∘ k)
    (hf.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall hm⟩)) ?_
  have hd := (contMDiffOn_iff.mp c.smooth).2 (k x) (c.enter (k x))
  refine hp.strip (Eventually.of_forall fun y => ?_) ?_ hd ?_
  · unfold I
    rw [Function.comp_apply, extChartAt_prod]
    exact (g y).2.property.1
  · have hn : T ∩ c.enter ⁻¹' (extChartAt M.model (c.enter (k x))).source ∈ 𝓝[T] k x :=
      inter_mem self_mem_nhdsWithin (hf (extChartAt_source_mem_nhds _))
    rw [← map_extChartAt_symm_nhdsWithin (I := I) (k x)] at hn
    have hb : extChartAt B.model (k x).1 (k x).1 ∈ interior (range B.model) :=
      (B.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
        (show (k x).1 ∉ B.model.boundary B by rw [i.noBoundary]; simp)
    have hr : range I ∈ 𝓝 (extChartAt I (k x) (k x)) := by
      unfold I
      rw [extChartAt_prod]
      filter_upwards [continuous_fst.continuousAt (mem_interior_iff_mem_nhds.mp hb)]
        with z hz
      obtain ⟨v, hv⟩ := hz
      exact ⟨(v,z.2), Prod.ext hv rfl⟩
    have hu : (extChartAt I (k x)).symm ⁻¹' T ∩ range I ∈
        𝓝[{z | 0 ≤ z.2}] (extChartAt I (k x) (k x)) := by
      have hl : (extChartAt I (k x) (k x)).2 < c.width := by
        unfold I
        rw [extChartAt_prod]
        exact (g x).2.property.2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hr,
        mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt (gt_mem_nhds hl))]
        with z hz zr zl
      refine ⟨?_,zr⟩
      unfold I
      rw [extChartAt_prod]
      exact ⟨hz,zl⟩
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (nhdsWithin_eq_nhds.mpr hr ▸
      extChartAt_target_mem_nhdsWithin (I := I) (k x))) (nhdsWithin_le_of_mem hu hn)
  · filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := I) (k x))]
      with y hy
    exact congrArg (fun z => extChartAt M.model (c.enter (k x)) (c.enter z))
      ((extChartAt I (k x)).left_inv hy)

theorem collars : Specs.IndexGeometry.TOP08.Atlas.collars := by
  intro B M i c
  exact ⟨c.zero, stripBoundary c, stripOpen c, fun _ _ _ g _ _ =>
    ⟨plotForward c g, plotInverse c g⟩⟩

open OrientationData OrientationResults TangentBundleData

def wedge (p : M) (b : Frame M p) : DeterminantLine M.presentation p :=
  exteriorPower.ιMulti ℝ M.dim (b.map (tangentEquiv M p))

theorem wedge_coeff (p : M) (b a : Frame M p) :
    exteriorPower.alternatingMapLinearEquiv (@Module.Basis.det ℝ _ (TangentData.TangentSpace M.presentation p) inferInstance inferInstance (Fin M.dim) _ _ (b.map (tangentEquiv M p))) (wedge p a) =
      b.det a := by
  unfold wedge
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_apply,
    Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]

theorem wedge_ne (p : M) (b : Frame M p) : wedge p b ≠ 0 := by
  intro h
  have e := wedge_coeff p b b
  rw [h, map_zero, Module.Basis.det_self] at e
  exact zero_ne_one e

theorem wedge_change (p : M) (b a : Frame M p) :
    wedge p a = b.det a • wedge p b := by
  letI := (tangent_dimension M.presentation p).1
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ (wedge_ne p b)).mp
    (determinant_finrank M.presentation p) (wedge p a)
  have e := wedge_coeff p b a
  rw [← ht, map_smul, wedge_coeff, Module.Basis.det_self, smul_eq_mul, mul_one] at e
  rw [← e, ht]

theorem sign_ne (o : GEO12.Orientation M) (p : M) (b : Frame M p) : o.sign p b ≠ 0 :=
  abs_pos.mp (by rw [o.unit]; exact one_pos)

def signedRay (o : GEO12.Orientation M) (p : M) (b : Frame M p) : DeterminantRay M.presentation p :=
  rayOfNeZero ℝ (o.sign p b • wedge p b) (smul_ne_zero (sign_ne o p b) (wedge_ne p b))

theorem signedRay_eq (o : GEO12.Orientation M) (p : M) (b a : Frame M p) :
    signedRay o p b = signedRay o p a := by
  symm
  refine (positive_iff_pos_smul _ (smul_ne_zero (sign_ne o p b) (wedge_ne p b))
    (o.sign p a • wedge p a)).mpr ?_ |>.choose_spec
  refine ⟨|b.det a|, abs_pos.mpr (b.isUnit_det a).ne_zero, ?_⟩
  rw [wedge_change p b a, o.change p b a, smul_smul, smul_smul, ← Module.Basis.det_apply]
  split_ifs with h
  · rw [abs_of_pos h, one_mul, mul_comm]
  · rw [abs_of_nonpos (le_of_not_gt h), neg_mul, one_mul, neg_mul, mul_comm, neg_mul]

theorem ray_test (o : GEO12.Orientation M) (p : M) (b : Frame M p) :
    o.sign p b = 1 ↔ IsPositive (signedRay o p b) (wedge p b) := by
  unfold signedRay
  rw [positive_iff_pos_smul]
  constructor
  · intro h
    exact ⟨1, one_pos, by rw [h, one_smul, one_smul]⟩
  · rintro ⟨t, ht, he⟩
    rw [smul_smul] at he
    have eq : t * o.sign p b = 1 :=
      smul_left_injective ℝ (wedge_ne p b) (he.symm.trans (one_smul ℝ _).symm)
    have hp : 0 < o.sign p b := pos_of_mul_pos_right (eq.symm ▸ one_pos) ht.le
    exact (abs_of_pos hp).symm.trans (o.unit p b)

abbrev triv (M : Space) (z : M) :=
  trivializationAt (ModelData.Euclidean M.dim) (TangentSpace M.model) z

def chartFrame (M : Space) (z p : M) : Frame M p := by
  classical
  exact if h : p ∈ (triv M z).baseSet then
    (triv M z).basisAt (Pi.basisFun ℝ (Fin M.dim)) h
  else (Pi.basisFun ℝ (Fin M.dim)).map (tangentSpaceCastModel M.model p).symm.toLinearEquiv

theorem chartFrame_smooth (M : Space) (z : M) :
    FrameOn M (chart M z).source (chartFrame M z) := by
  intro j
  apply ((triv M z).contMDiffOn_localFrame_baseSet (I := M.model)
    (Pi.basisFun ℝ (Fin M.dim)) j (n := ∞)).congr
  intro p hp
  have h : p ∈ (triv M z).baseSet := hp
  simp only [chartFrame, dif_pos h, Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ h]

set_option maxHeartbeats 800000 in
theorem frameCoordinates (K : FiberCoordinates M.presentation) (z p : M)
    (hz : p ∈ (chart M z).source) (v : Tangent M p) :
    K.equiv (chart M z) (M.compatible (chart_mem_atlas _ z)) p hz (tangentEquiv M p v) =
      (triv M z).linearEquivAt (R := ℝ) p hz v := by
  have hm := M.compatible (chart_mem_atlas _ p)
  have hn := M.compatible (chart_mem_atlas _ z)
  have hi := (maps M M id).mp contMDiff_id
  obtain ⟨U, ho, hx, H, hd, he⟩ := (hi p).2 (chart M p) hm (chart M z) hn
    (mem_chart_source _ _) hz
  have jac := SmoothManifolds.TangentBundle.transition_jacobian M.presentation K
    (chart M p) (chart M z) hm hn p (mem_chart_source _ _) hz U H ho hx hd he
    (tangentEquiv M p v)
  have ke : K.equiv (chart M p) hm p (mem_chart_source _ _) = coords M p :=
    SmoothManifolds.TangentBundle.chartCoordinates_unique (K.isCoordinates _ _ _ _)
      ⟨coordinateGerm _ _ _ hm (mem_chart_source _ _), fun _ => rfl, fun _ _ => rfl⟩
  rw [ke] at jac
  change (chart M p p).val ∈ U at hx
  have ge : extChartAt M.model z ∘ (extChartAt M.model p).symm =ᶠ[𝓝[range M.model]
      extChartAt M.model p p] H := by
    rw [← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [he, extChartAt_source_mem_nhds (I := M.model) p] with y hy hs
    change extChartAt M.model z ((extChartAt M.model p).symm (extChartAt M.model p y)) =
      H (extChartAt M.model p y)
    rw [(extChartAt M.model p).left_inv hs, extValue, extValue]
    exact hy.symm
  rw [← extValue] at hx jac
  have der := ((hd.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have eq := (der.hasFDerivWithinAt.congr_of_eventuallyEq ge
    (ge.self_of_nhdsWithin (mem_range_self _))).fderivWithin M.model.uniqueDiffWithinAt_image
  rw [jac]
  have hz' : p ∈ (triv M z).baseSet := hz
  change _ = ((triv M z) ⟨p, v⟩).2
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ (triv M z) hz']
  have core := _root_.TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := M.model) (b₀ := z) (b := p) hz
  rw [tangentBundleCore_coordChange_achart, eq] at core
  rw [core]
  simp only [tangentEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem chartWedge (K : FiberCoordinates M.presentation) (z : M)
    (p : (chart M z).source) :
    wedge p.val (chartFrame M z p.val) =
      coordinateVector K (chart M z) (M.compatible (chart_mem_atlas _ z)) p := by
  unfold wedge coordinateVector
  congr 1
  funext j
  apply (K.equiv (chart M z) (M.compatible (chart_mem_atlas _ z)) p.val p.property).injective
  rw [Module.Basis.map_apply, frameCoordinates K z p.val p.property, LinearEquiv.apply_symm_apply]
  have h : p.val ∈ (triv M z).baseSet := p.property
  simp only [chartFrame, dif_pos h, Bundle.Trivialization.basisAt, Module.Basis.map_apply]
  exact LinearEquiv.apply_symm_apply _ _

def rays (o : GEO12.Orientation M) : RayField M.presentation :=
  fun p => signedRay o p (chartFrame M p p)

set_option maxHeartbeats 800000 in
theorem raysOnOverlap (o : GEO12.Orientation M) (K : FiberCoordinates M.presentation)
    (c : ModelData.ModelChart M.dim M.kind M) (hc : c ∈ M.presentation.smoothStructure.val)
    (z : M) :
    IsLocallyConstant (fun p : ↥((chart M z).source ∩ c.source) =>
      Module.Ray.map (determinantCoordinates K c hc ⟨p.val,p.property.2⟩) (rays o p.val)) := by
  let U := (chart M z).source ∩ c.source
  let b := chartFrame M z
  let f : U → ℝ := fun p => o.sign p.val (b p.val) *
    determinantCoefficient K c hc ⟨p.val,p.property.2⟩ (wedge p.val (b p.val))
  have hn (p : U) : f p ≠ 0 := mul_ne_zero (sign_ne o _ _)
    (determinantCoefficient_ne_zero K c hc _ _ (wedge_ne _ _))
  have hf : Continuous f := by
    have hs := o.continuous _ (chart M z).open_source b (chartFrame_smooth M z)
    have ht := transitionDeterminant_smooth M.presentation K (chart M z) c
      (M.compatible (chart_mem_atlas _ z)) hc
    have he : f = fun p : U => o.sign p.val (b p.val) *
        transitionDeterminant K (chart M z) c (M.compatible (chart_mem_atlas _ z)) hc p := by
      funext p
      unfold f
      rw [show wedge p.val (b p.val) = _ from chartWedge K z ⟨p.val,p.property.1⟩]
      exact congrArg (o.sign p.val (b p.val) * ·) (coefficient_coordinateVector_transition
        K (chart M z) c (M.compatible (chart_mem_atlas _ z)) hc p)
    rw [he]
    exact (hs.comp_continuous continuous_subtype_val (fun p => p.property.1)).mul
      (continuous_iff_continuousAt.mpr fun p => (ht p).1)
  have h := locallyConstant_ray_smul _ (standardDeterminantVector_ne_zero M.dim) f hf hn
  convert h using 1
  funext p
  unfold rays
  rw [signedRay_eq o p.val _ (b p.val)]
  unfold signedRay
  rw [Module.Ray.map_apply]
  have eq := congrArg (determinantCoordinates K c hc ⟨p.val,p.property.2⟩)
    (determinant_eq_coefficient_smul K c hc ⟨p.val,p.property.2⟩ (wedge p.val (b p.val)))
  simp only [map_smul, determinantCoordinates_coordinateVector] at eq
  congr 1
  rw [map_smul, eq, smul_smul]

set_option maxHeartbeats 800000 in
theorem orientations : Specs.IndexGeometry.TOP08.Atlas.orientations := by
  intro M o
  have hr : IsContinuousRayField (rays o) := by
    intro K c hc
    refine locallyConstant_of_open_cover _
      (fun z : M => (Subtype.val : c.source → M) ⁻¹' (chart M z).source)
      (fun z => (chart M z).open_source.preimage continuous_subtype_val)
      (fun p => ⟨p.val, mem_chart_source _ _⟩) ?_
    intro z
    let j : ↥((Subtype.val : c.source → M) ⁻¹' (chart M z).source) →
        ↥((chart M z).source ∩ c.source) :=
      fun p => ⟨p.val.val, p.property, p.val.property⟩
    have hj : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (raysOnOverlap o K c hc z).comp_continuous (f := j) hj
  refine ⟨⟨rays o, hr⟩, ?_⟩
  intro p b
  change o.sign p b = 1 ↔ IsPositive (signedRay o p (chartFrame M p p)) (wedge p b)
  rw [signedRay_eq o p _ b]
  exact ray_test o p b

end IndexGeometry.TOP08.Atlas

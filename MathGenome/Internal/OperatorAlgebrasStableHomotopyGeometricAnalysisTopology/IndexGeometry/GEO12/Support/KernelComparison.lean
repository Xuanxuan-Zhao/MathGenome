import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Maximum

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.KernelComparison
open RicciFlow Geometry Sobolev KernelInterior Parabolic
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ} {o : M}

def mat (g : ℝ → RiemannianMetric M) (o : M) (z : X M × ℝ) : Sq M :=
  Matrix.of fun i j => Pointed.coefficient (g z.2) o i j z.1

lemma entries (hg : IsFlow g (Icc a b)) (o : M) (i j : Fin M.dim) :
    ContDiffOn ℝ ∞ (fun z => mat g o z i j) ((chart o).target ×ˢ Icc a b) := by
  have h := hg.1 _ (isOpen_extChartAt_source o) _ _
    (Transport.Native.extend_smooth o (basis o i)) (Transport.Native.extend_smooth o (basis o j))
  apply contMDiffOn_iff_contDiffOn.mp
  have hf : ContMDiffOn 𝓘(ℝ, X M × ℝ) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun z => (z.2,(chart o).symm z.1)) ((chart o).target ×ˢ Icc a b) :=
    contDiffOn_snd.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm (I := M.model) o).comp
      contDiffOn_fst.contMDiffOn (show MapsTo Prod.fst ((chart o).target ×ˢ Icc a b) (chart o).target from fun _ hz => hz.1))
  exact h.comp hf (fun _ hz => ⟨hz.2,(chart o).map_target hz.1⟩)

lemma bounds (hg : IsFlow g (Icc a b)) (hab : a < b) {r : ℝ} (hr : 0 < r)
    (hs : Metric.closedBall (chart o o) r ⊆ (chart o).target) :
    MetricBounds M (Metric.ball (chart o o) r ×ˢ Icc a b) (fun _ => mat g o) := by
  let K := Metric.closedBall (chart o o) r ×ˢ Icc a b
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have ht := uniqueDiffOn_Icc hab
  have hu : UniqueDiffOn ℝ K := (uniqueDiffOn_convex (convex_closedBall _ _) ⟨_,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)⟩).prod ht
  have hm := Set.prod_mono (Metric.ball_subset_closedBall (x := chart o o) (ε := r))
    (Subset.refl (Icc a b))
  have hd i j : ContDiffOn ℝ ∞ (fun z => mat g o z i j) K :=
    (entries hg o i j).mono (Set.prod_mono hs (Subset.refl _))
  refine ⟨Metric.isOpen_ball.uniqueDiffOn.prod ht, ?_, ?_⟩
  · intro i j
    apply JetBounds.mono _ (Metric.isOpen_ball.uniqueDiffOn.prod ht) hm
    refine ⟨hu,Eventually.of_forall fun _ => hd i j,fun k => ?_⟩
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
      ((hd i j).continuousOn_iteratedFDerivWithin (m := k) (by simp) hu)
    exact ⟨|C|,abs_nonneg _,Eventually.of_forall fun _ x hx => (hC x hx).trans (le_abs_self _)⟩
  · have hc : ContinuousOn (fun z => mat g o z) K :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => (hd i j).continuousOn
    obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn
      ⟨(chart o o,a),Metric.mem_closedBall_self hr.le,left_mem_Icc.mpr hab.le⟩ (continuous_id.matrix_det.comp_continuousOn hc)
    exact ⟨_,(chartPositive (g z.2) (hs hz.1)).det_pos,
      Eventually.of_forall fun _ _ hx => hmin (hm hx)⟩

abbrev forget (M : Manifold) : Coord M.dim ≃L[ℝ] X M :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def localChart (o : M) (D : Set (X M)) (hd : IsOpen D) (hs : D ⊆ (chart o).target) :
    OpenPartialHomeomorph M (Coord M.dim) :=
  let e : OpenPartialHomeomorph M (X M) := {
    toFun := chart o
    invFun := (chart o).symm
    source := (chart o).source ∩ chart o ⁻¹' D
    target := D
    map_source' := fun _ hx => hx.2
    map_target' := fun _ hx => ⟨(chart o).map_target (hs hx),by
      change chart o ((chart o).symm _) ∈ D
      rwa [(chart o).right_inv (hs hx)]⟩
    left_inv' := fun _ hx => (chart o).left_inv hx.1
    right_inv' := fun _ hx => (chart o).right_inv (hs hx)
    open_source := (continuousOn_extChartAt o).isOpen_inter_preimage
      (isOpen_extChartAt_source o) hd
    open_target := hd
    continuousOn_toFun := (continuousOn_extChartAt o).mono inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm o).mono hs }
  e.transHomeomorph (forget M).symm.toHomeomorph

lemma second (f : X M → ℝ) (x : X M) (hf : ContDiffAt ℝ ∞ f x) (i j : Fin M.dim) :
    fderiv ℝ (fderiv ℝ (f ∘ forget M)) ((forget M).symm x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = Flat.d2 (M := M) f x i j := by
  let L := forget M
  have he (k : Fin M.dim) : L (EuclideanSpace.single k 1) = Pi.single k 1 := rfl
  have hy : L (L.symm x) = x := L.apply_symm_apply _
  have h : ContDiffAt ℝ ∞ (f ∘ L) (L.symm x) :=
    (hy.symm ▸ hf : ContDiffAt ℝ ∞ f (L (L.symm x))).comp _ L.contDiff.contDiffAt
  have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {z : E}
      (hu : ContDiffAt ℝ ∞ u z) (v w : E) :
      fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fun y => fderiv ℝ u y w) z v := by
    have ha := ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    exact (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z ha).fderiv v).symm
  rw [aux h]
  let F := fun y => fderiv ℝ f y (Pi.single j 1)
  have eq : (fun y => fderiv ℝ (f ∘ L) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 (L.symm x)] F ∘ L := by
    exact Eventually.of_forall fun y => by dsimp only; rw [L.comp_right_fderiv]; rfl
  rw [eq.fderiv_eq,L.comp_right_fderiv,hy]
  rfl

def driftVec (g : ℝ → RiemannianMetric M) (o : M) (z : X M × ℝ) : X M :=
  fun j => (heatOperator M univ (mat g o)).B z j 0 0

lemma linear_part (f : X M → ℝ) (x v : X M) :
    fderiv ℝ (f ∘ forget M) ((forget M).symm x) ((forget M).symm v) =
    ∑ j, v j * fderiv ℝ f x (Pi.single j 1) := by
  rw [(forget M).comp_right_fderiv,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  have h := congrArg (fderiv ℝ f x) ((Pi.basisFun ℝ (Fin M.dim)).sum_repr v)
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,map_sum,map_smul,smul_eq_mul] using h.symm

variable {D : Set (X M)} {I : Set ℝ} {x : X M} {t : ℝ}
lemma space_smooth (hd : IsOpen D) (hs : D ⊆ (chart o).target) (hx : x ∈ D)
    {f : M → ℝ} (hf : ScalarOn M univ f) :
    ContDiffAt ℝ ∞ (f ∘ (chart o).symm) x :=
  (hf.comp (contMDiffOn_extChartAt_symm (I := M.model) o)
    (mapsTo_univ _ _)).contDiffOn.contDiffAt (mem_of_superset (hd.mem_nhds hx) hs)

set_option maxHeartbeats 600000 in
lemma lap (hd : IsOpen D) (hs : D ⊆ (chart o).target) (hx : x ∈ D)
    (hb : MetricBounds M (D ×ˢ I) (fun _ => mat g o)) (ht : t ∈ I)
    {f : M → ℝ} (hf : ScalarOn M univ f) :
    operator (mat g o (x,t))⁻¹ ((forget M).symm (driftVec g o (x,t)))
      ((f ∘ (chart o).symm) ∘ forget M) ((forget M).symm x) =
      laplacian (g t) f ((chart o).symm x) := by
  let P := mat g o
  let v := fun z : X M × ℝ => f ((chart o).symm z.1)
  have hv : ContDiffAt ℝ ∞ (fun y => v (y,t)) x := space_smooth hd hs hx hf
  have ha (i j) : DifferentiableAt ℝ (fun y => (P (y,t))⁻¹ i j) x := by
    obtain ⟨_,hh⟩ := (hb.inv i j).smooth.exists
    exact ((hh.comp (contDiffOn_id.prodMk contDiffOn_const)
      (show MapsTo (fun y => (y,t)) D (D ×ˢ I) from fun _ hy => ⟨hy,ht⟩)).contDiffAt
        (hd.mem_nhds hx)).differentiableAt (by simp)
  have he := scaled_lap (F := (chart o).symm) rfl (g t) hf 1 one_pos
    (fun y => P (y,t)) (flux M P v t) (x := x)
    (flux_diff (z := (x,t)) (v := v) (P := P) hv ha) (by
      filter_upwards [hd.mem_nhds hx] with y hy
      have hm := mem_of_superset (hd.mem_nhds hy) hs
      refine ⟨(contMDiffOn_extChartAt_symm o).contMDiffAt hm,
        (chartPositive (g t) (hs hy)).det_pos,?_,fun _ => rfl⟩
      rw [one_smul]
      ext i j
      simp only [Matrix.of_apply,inverse_frame (mem_interior_iff_mem_nhds.mpr hm)]
      rfl)
  rw [one_mul] at he
  change _ = traceFlux M P v (x,t) + fderiv ℝ (fun y => logDensity M P (y,t)) x
    (flux M P v t x) at he
  rw [he,logFlux P v (x,t),trace_expand (P := P) (v := v) (z := (x,t)) hv ha]
  unfold operator contract
  rw [linear_part]
  simp only [second _ _ (space_smooth hd hs hx hf), driftVec,heatOperator,add_mul,
    Finset.sum_add_distrib,spatialRate,P,v]
  rw [add_comm,← add_assoc]
  <;> rfl

set_option maxHeartbeats 350000 in
lemma local_bounds (hg : IsFlow g (Icc a b)) (hab : a < b)
    (hd : IsOpen D) (hs : D ⊆ (chart o).target)
    (hb : MetricBounds M (D ×ˢ Icc a b) (fun _ => mat g o)) :
    ∃ B : ℝ, ∀ y ∈ D, ∀ s ∈ Icc a b,
      |scalar (g s) ((chart o).symm y)| ≤ B ∧
      (∑ i, (mat g o (y,s))⁻¹ i i) ≤ B ∧
      ‖(forget M).symm (driftVec g o (y,s))‖ ≤ B := by
  have ht := uniqueDiffOn_Icc hab
  obtain ⟨C,_,hc⟩ := (hb.potential ht).values
  obtain ⟨A,_,ha⟩ := (JetBounds.sum hb.unique Finset.univ
    (fun j => hb.inv j j)).values
  obtain ⟨L,hL,hl⟩ := JetBounds.finite_bounds
    (P := fun j B _ => ∀ z ∈ D ×ˢ Icc a b, ‖driftVec g o z j‖ ≤ B)
    (fun j => (hb.first hd j).values) (fun _ _ _ _ h h' z hz => (h' z hz).trans h)
  refine ⟨max C (max A (‖(forget M).symm.toContinuousLinearMap‖ * L)),fun y hy s hst => ?_⟩
  have hz : (y,s) ∈ D ×ˢ Icc a b := ⟨hy,hst⟩
  obtain ⟨_,hc'⟩ := hc.exists
  obtain ⟨_,ha'⟩ := ha.exists
  obtain ⟨_,hl'⟩ := hl.exists
  refine ⟨le_max_of_le_left ?_,le_max_of_le_right (le_max_of_le_left
    ((le_abs_self _).trans (ha' _ hz))),le_max_of_le_right (le_max_of_le_right ?_)⟩
  · let x := (chart o).symm y
    let d := fun t => Real.sqrt (mat g o (y,t)).det
    have hn : d s ≠ 0 := (Real.sqrt_pos.mpr (chartPositive (g s) (hs hy)).det_pos).ne'
    have he : HasDerivWithinAt d (-scalar (g s) x * d s) (Icc a b) s :=
      density_rate x rfl (chartFrame o x) hg hst
    have hlog := ((he.log hn).congr_deriv
      (mul_div_cancel_right₀ (-scalar (g s) x) hn)).derivWithin (ht s hst)
    have H := hc' (y,s) hz
    simp only [heatOperator,timeRate,logDensity] at H
    change ‖-(derivWithin (fun t => Real.log (d t)) (Icc a b) s)‖ ≤ C at H
    rw [hlog,neg_neg,Real.norm_eq_abs] at H
    exact H
  · exact (ContinuousLinearMap.le_opNorm (forget M).symm.toContinuousLinearMap _).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hL).mpr fun j => hl' j _ hz)
        (norm_nonneg _))

lemma local_elliptic (hg : IsFlow g (Icc a b)) {r : ℝ}
    (hs : Metric.closedBall (chart o o) r ⊆ (chart o).target) :
    ∃ l : ℝ, 0 < l ∧ ∀ y ∈ Metric.ball (chart o o) r, ∀ s ∈ Icc a b,
      ∀ w : Coord M.dim, l * ‖w‖^2 ≤ ∑ i, ∑ j, (mat g o (y,s))⁻¹ i j * (w i * w j) := by
  obtain ⟨l,hl,_,he⟩ := uniform_inverse_elliptic (M := M)
    ((isCompact_closedBall (chart o o) r).prod (isCompact_Icc (a := a) (b := b)))
    (fun _ => mat g o) (mat g o)
    (fun z hz => chartPositive (g z.2) (hs hz.1))
    (fun _ z hz => (chartPositive (g z.2) (hs hz.1)).isHermitian)
    (fun j k => (entries hg o j k).continuousOn.mono (Set.prod_mono hs (Subset.refl _)))
    (fun _ _ => Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε)
  obtain ⟨_,he'⟩ := he.exists
  refine ⟨l,hl,fun y hy s h w => ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [Parabolic.Systems.quad,mul_assoc] using
    ((he' (y,s) ⟨Metric.ball_subset_closedBall hy,h⟩).2 w.ofLp).1

variable {u : ℝ → M → ℝ} {d : ℝ}
lemma rev_mem (h : Icc a d ⊆ I) {s : ℝ} (hs : s ∈ Icc (-d) (-a)) : -s ∈ I :=
  h ⟨by simpa using neg_le_neg hs.2,by simpa using neg_le_neg hs.1⟩

lemma slice (hu : ConjugateHeat g I u) (ht : t ∈ I) : ScalarOn M univ (u t) :=
  hu.1.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht,mem_univ _⟩)

lemma reversed_cont (hu : ConjugateHeat g I u) (h : Icc a d ⊆ I) :
    ContinuousOn (Function.uncurry fun s => u (-s)) (Icc (-d) (-a) ×ˢ univ) :=
  hu.1.continuousOn.comp (f := fun z : ℝ × M => (-z.1,z.2))
    (continuous_fst.neg.prodMk continuous_snd).continuousOn
    (fun _ hz => ⟨rev_mem h hz.1,hz.2⟩)

lemma reversed_rate (hu : ConjugateHeat g I u) (h : Icc a d ⊆ I)
    {s : ℝ} (hs : s ∈ Ioc (-d) (-a)) (z : M) :
    HasDerivWithinAt (fun r => u (-r) z)
      (laplacian (g (-s)) (u (-s)) z + -scalar (g (-s)) z * u (-s) z) (Iio s) s := by
  have hm : MapsTo (fun r => -r) (Icc (-d) (-a)) I := fun _ hr => rev_mem h hr
  have hr := (hu.2 _ (hm (Ioc_subset_Icc_self hs)) z).comp s
    (hasDerivAt_id' s).neg.hasDerivWithinAt hm
  exact (hr.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem hs)).congr_deriv (by ring)

lemma chart_radius (hc : Closed M) (o : M) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (chart o o) r ⊆ (chart o).target := by
  have hi : M.model.IsInteriorPoint o :=
    (M.model.isInteriorPoint_iff_not_isBoundaryPoint o).mpr (by
      change o ∉ M.model.boundary M
      simp [hc.2])
  exact Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp
    ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ o) (mem_chart_source _ o)).mp hi))

set_option maxHeartbeats 650000 in
lemma uniform (hc : Closed M) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (hu : ConjugateHeat g I u) (h : Icc a d ⊆ I) (hd : d ≤ b) :
    UniformSuper univ (-d) (-a) (fun s z => -scalar (g (-s)) z) (fun s => u (-s)) := by
  intro o _
  obtain ⟨r,hr,hs⟩ := chart_radius hc o
  let D := Metric.ball (chart o o) r
  have ho : IsOpen D := Metric.isOpen_ball
  have H : D ⊆ (chart o).target := Metric.ball_subset_closedBall.trans hs
  have hb := bounds hg hab hr hs
  obtain ⟨B,hB⟩ := local_bounds hg hab ho H hb
  obtain ⟨l,hl,he⟩ := local_elliptic hg hs
  refine ⟨M.dim,localChart o D ho H,l,B,
    ⟨mem_extChartAt_source o,Metric.mem_ball_self hr⟩,subset_univ _,hl,?_⟩
  intro z hz s hst
  have ht := rev_mem (Icc_subset_Icc le_rfl hd) (Ioc_subset_Icc_self hst)
  have hx : chart o z ∈ D := hz.2
  have hi := (chart o).left_inv hz.1
  obtain ⟨h₁,h₂,h₃⟩ := hB _ hx _ ht
  rw [hi] at h₁
  refine ⟨by rwa [abs_neg],(mat g o (chart o z,-s))⁻¹,
    (forget M).symm (driftVec g o (chart o z,-s)),
    (chartPositive (g (-s)) (H hx)).inv.posSemidef,he _ hx _ ht,h₂,h₃,?_⟩
  have hf := slice hu (rev_mem h (Ioc_subset_Icc_self hst))
  have hy := space_smooth ho H hx hf
  constructor
  · have hy' := hy
    rw [← (forget M).apply_symm_apply (chart o z)] at hy'
    exact (hy'.comp _ (forget M).contDiff.contDiffAt).of_le (by simp)
  · refine ⟨_,reversed_rate hu h hst z,le_of_eq ?_⟩
    have e := lap ho H hx hb ht hf
    rw [hi] at e
    exact congrArg (· + -scalar (g (-s)) z * u (-s) z) e

lemma global_bound [CompactSpace M] {c : ℝ → M → ℝ}
    (h : UniformSuper univ a b c u) :
    ∃ C : ℝ, ∀ t ∈ Ioc a b, ∀ x, c t x ≤ C := by
  have aux (x : M) : ∃ U ∈ 𝓝 x, ∃ B : ℝ, ∀ y ∈ U, ∀ t ∈ Ioc a b, c t y ≤ B := by
    obtain ⟨_,e,_,B,hx,_,_,he⟩ := h x trivial
    exact ⟨e.source,e.open_source.mem_nhds hx,B,fun y hy t ht =>
      (le_abs_self _).trans (he y hy t ht).1⟩
  choose U hU B hB using aux
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover U hU
  obtain ⟨C,hC⟩ := (s.finite_toSet.image B).bddAbove
  refine ⟨C,fun t ht x => ?_⟩
  have hx : x ∈ ⋃ y ∈ s, U y := by rw [hs]; trivial
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  exact (hB y x hxy _ ht).trans (hC ⟨y,hy,rfl⟩)

theorem nonnegative : nonnegativeSpec := by
  intro M hc _ g a b hab hg u hu h0 t ht x
  letI : CompactSpace M := hc.1
  have h := uniform hc hg hab hu (Subset.refl _) le_rfl
  obtain ⟨C,hC⟩ := global_bound h
  have hh := matrixComparison univ (-b) (-a) C (fun s z => -scalar (g (-s)) z)
    (fun s => u (-s)) isCompact_univ (reversed_cont hu (Subset.refl _))
    (fun z _ => by simpa using h0 z) (by
      intro s hs z _ _
      obtain ⟨n,e,_,_,hz,_,_,he⟩ := h z trivial
      obtain ⟨A,v,hA,_,_,_,hv⟩ := (he z hz _ hs).2
      exact ⟨univ_mem,hC s hs z,n,e,A,v,hz,hA,hv⟩)
  simpa using hh (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ x trivial

theorem normalized : normalizedSpec := by
  intro M hc hconn g a b hab hg V u hu hm t ht
  letI : ConnectedSpace M := hconn
  refine ⟨slice hu ht,fun x => ?_,(hm t ht).2⟩
  obtain ⟨d,htd,hdb⟩ := exists_between ht.2
  have h : Icc a d ⊆ Ico a b := fun _ hs => ⟨hs.1,hs.2.trans_lt hdb⟩
  have hs : -t ∈ Ioc (-d) (-a) := ⟨neg_lt_neg htd,neg_le_neg ht.1⟩
  refine lt_of_le_of_ne ((hm t ht).1 x) fun he => ?_
  have hz := matrixStrong univ (-d) (-a) _ _ isPreconnected_univ
    (uniform hc hg hab hu h hdb.le) (reversed_cont hu h)
    (fun s hst y _ => (hm _ (rev_mem h hst)).1 y)
    (-t) hs x trivial (by simpa using he.symm) (-t) (right_mem_Icc.mpr hs.1.le)
  have heq : u t = fun _ => 0 := funext fun y => by simpa using hz y trivial
  have hmass := (hm t ht).2
  rw [heq,integral_zero] at hmass
  exact zero_ne_one hmass

end IndexGeometry.GEO12.KernelComparison

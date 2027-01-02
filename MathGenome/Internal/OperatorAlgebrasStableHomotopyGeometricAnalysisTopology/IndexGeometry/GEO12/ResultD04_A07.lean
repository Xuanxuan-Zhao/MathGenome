import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A07
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DefectLower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CutoffEntropy

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace
namespace IndexGeometry.GEO12.D04A07
open _root_.IndexGeometry.GEO12.Geometry RicciFlow _root_.IndexGeometry.GEO12.Pointed SingularChoice DefectTransport CutoffEntropy ChartEntropy Gaussian
local instance (M : Manifold) : MeasurableSpace M := borel M
set_option maxHeartbeats 1200000
variable {M N : Manifold}

/-- A linear time penalty puts the minimum of scalar curvature plus time at time zero. -/
lemma scalar_floor [ConnectedSpace M] (hm : Closed M) {T : ℝ} (ht : 0 < T)
    {g : ℝ → RiemannianMetric M} (hf : IsFlow g (Ico 0 T)) :
    ∃ D : ℝ, ∀ b ∈ Ico 0 T, ∀ x, -D ≤ scalar (g b) x := by
  let := hm.1
  obtain ⟨V⟩ := KernelCompact.volumes hm g
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (VolumeLower.scalar_smooth (g 0)).continuousOn
  refine ⟨T - scalar (g 0) p, fun b hb y => ?_⟩
  rcases hb.1.eq_or_lt with e|h
  · subst b
    linarith [show scalar (g 0) p ≤ scalar (g 0) y from hp (mem_univ y)]
  have flow : IsFlow g (Icc 0 b) :=
    DefectSign.restrictFlow hf (fun _ hz => ⟨hz.1,hz.2.trans_lt hb.2⟩)
  have co := DirichletKernels.SmoothData.Boundary.scalar_continuous V h flow
  obtain ⟨⟨t,x⟩,⟨hs,_⟩,H⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(b,y),right_mem_Icc.mpr h.le,mem_univ _⟩ (co.add continuous_fst.continuousOn)
  have low (r : ℝ) (hr : r ∈ Icc 0 b) (z : M) :
      scalar (g t) x + t ≤ scalar (g r) z + r := H (a := (r,z)) ⟨hr,trivial⟩
  change t ∈ Icc 0 b at hs
  rcases hs.1.eq_or_lt with e|ht'
  · subst t
    linarith [low b (right_mem_Icc.mpr h.le) y,hb.2,
      show scalar (g 0) p ≤ scalar (g 0) x from hp (mem_univ x)]
  have hi : M.model.IsInteriorPoint x := (M.model.isInteriorPoint_or_isBoundaryPoint x).resolve_right
    (by change x ∉ M.model.boundary M; simp [hm.2])
  have hl := DirichletKernels.InteriorMaximum.lap_nonpos (g t) hi
    (f := fun z => (-1:ℝ) * scalar (g t) z)
    (contMDiffOn_const.mul (VolumeLower.scalar_smooth _))
    (Eventually.of_forall fun z => by
      change -1 * scalar (g t) z ≤ -1 * scalar (g t) x
      linarith [low t hs z])
  rw [MetricVariation.laplacian_scale] at hl
  have hd := (MetricVariation.scalarFlow M g _ (convex_Icc ..) flow t hs x).add
    (hasDerivAt_id' t).hasDerivWithinAt
  have mem : Icc 0 b ∈ 𝓝[<] t := Icc_mem_nhdsLT_of_mem ⟨ht',hs.2⟩
  have ds := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Iio t by simp)).mp
    (hd.mono_of_mem_nhdsWithin mem)
  have hn : laplacian (g t) (scalar (g t)) x +
      2 * MetricVariation.pair (g t) (ricci (g t)) (ricci (g t)) x + 1 ≤ 0 := by
    apply le_of_tendsto ds
    filter_upwards [self_mem_nhdsWithin,mem] with r (hr : r < t) hr'
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (low r hr' x)) (sub_nonpos.mpr hr.le)
  linarith [DefectSign.square_nonneg (g t) (ricci (g t)) x]



open Support.SpacetimeExtraction.LocalFrame in
lemma makeChart {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hm : Closed M) (f : X → M) (U : Set X) (ho : IsOpen U) (hi : InjOn f U)
    (hs : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ,X) M.model ∞ f x ∧
      (mfderiv 𝓘(ℝ,X) M.model f x).IsInvertible) :
    ∃ e : OpenPartialHomeomorph X M, (⇑e) = f ∧ e.source = U ∧
      ContMDiffOn M.model 𝓘(ℝ,X) ∞ e.symm e.target := by
  classical
  let : Nonempty X := ⟨0⟩
  let r := Function.invFunOn f U
  have left : LeftInvOn r f U := hi.leftInvOn_invFunOn
  have hmap (x) (hx : x ∈ U) : map f (𝓝 x) = 𝓝 (f x) := by
    let c := extChartAt M.model (f x)
    have hc := contMDiffAt_extChartAt (I := M.model) (x := f x) (n := ∞)
    have a := hs x hx
    have d := (hc.comp x a.1).contDiffAt.hasStrictFDerivAt (by simp)
    have inv := (isInvertible_mfderiv_extChartAt (I := M.model)
      (mem_extChartAt_source (f x))).comp a.2
    rw [← mfderiv_comp x (hc.mdifferentiableAt (by simp))
      (a.1.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at inv
    change (fderiv ℝ (c ∘ f) x).IsInvertible at inv
    obtain ⟨L,hL⟩ := inv
    change HasStrictFDerivAt (c ∘ f) (fderiv ℝ (c ∘ f) x) x at d
    rw [← hL] at d
    have eq := congrArg (map c.symm) d.map_nhds_eq_of_equiv
    have hi' : M.model.IsInteriorPoint (f x) :=
      (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
        (show f x ∉ M.model.boundary M by simp [hm.2])
    have hr : range M.model ∈ 𝓝 (c (f x)) := mem_interior_iff_mem_nhds.mp hi'
    rw [map_map,Function.comp_apply,← nhdsWithin_eq_nhds.mpr hr,
      map_extChartAt_symm_nhdsWithin_range] at eq
    refine Eq.trans (Filter.map_congr ?_) eq
    filter_upwards [a.1.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := M.model) (f x))] with y hy
    exact (c.left_inv hy).symm
  have hr : ContMDiffOn M.model 𝓘(ℝ,X) ∞ r (f '' U) := by
    rintro _ ⟨x,hx,rfl⟩
    have hp : Param f x := eventually_of_mem (ho.mem_nhds hx) hs
    obtain ⟨g,hg,hg'⟩ := hp.inverse
    apply ContMDiffAt.contMDiffWithinAt
    apply hg'.self_of_nhds.1.congr_of_eventuallyEq
    rw [← hmap x hx,EventuallyEq,eventually_map]
    filter_upwards [ho.mem_nhds hx,hg] with y hy he
    exact (left hy).trans he.symm
  have hot : IsOpen (f '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [← hmap x hx]
    exact image_mem_map (ho.mem_nhds hx)
  exact ⟨{ toFun := f, invFun := r, source := U, target := f '' U,
           map_source' := fun x hx => mem_image_of_mem f hx
           map_target' := by rintro _ ⟨x,hx,rfl⟩; rwa [left hx]
           left_inv' := left
           right_inv' := by rintro _ ⟨x,hx,rfl⟩; rw [left hx]
           open_source := ho, open_target := hot
           continuousOn_toFun := fun x hx => (hs x hx).1.continuousAt.continuousWithinAt
           continuousOn_invFun := hr.continuousOn }, rfl,rfl,hr⟩


abbrev Coeff (n : ℕ) := Fin n → Fin n → ℝ

variable {m n : ℕ}
def op (L : Space m ≃L[ℝ] (Fin n → ℝ)) : Coeff n →L[ℝ] MetricOp m :=
  let P := fun i => (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).comp L.toContinuousLinearMap
  ∑ i, ∑ j, ((ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : Coeff n →L[ℝ] (Fin n → ℝ))).smulRight
      ((P i).smulRight ((InnerProductSpace.toDual ℝ (Space m)).symm (P j)))

lemma op_apply (L : Space m ≃L[ℝ] (Fin n → ℝ)) (A : Coeff n) (v w : Space m) :
    ⟪op L A v,w⟫_ℝ = ∑ i, ∑ j, L v i * (L w j * A i j) := by
  simp only [op,ContinuousLinearMap.sum_apply,sum_inner,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,real_inner_smul_left,InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ContinuousLinearEquiv.coe_coe]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def affine (L : Space m ≃L[ℝ] (Fin n → ℝ)) (a : Fin n → ℝ) (d : ℝ) (y : Space m) :=
  a + d • L y

lemma affine_deriv (L : Space m ≃L[ℝ] (Fin n → ℝ)) (a : Fin n → ℝ) (d : ℝ) (y : Space m) :
    HasFDerivAt (affine L a d) (d • L.toContinuousLinearMap) y :=
  (L.toContinuousLinearMap.hasFDerivAt.const_smul d).const_add a

def factor (L : Space m ≃L[ℝ] (Fin n → ℝ)) := ‖op L‖ * (1 + ‖L.toContinuousLinearMap‖)

/-- Convert coefficient errors in a fixed frame to operator norm errors. -/
lemma bounds (L : Space m ≃L[ℝ] (Fin n → ℝ)) (a : Fin n → ℝ)
    {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (f : (Fin n → ℝ) → Coeff n)
    (y : Space m) (A : Coeff n) (ha : op L A = ContinuousLinearMap.id ℝ _)
    (h : ∀ i j, let z := affine L a d y
                let b := fun x => f x i j
                ContDiffAt ℝ ∞ b z ∧ |b z - A i j| < ε ∧ d * ‖fderiv ℝ b z‖ < ε) :
    let G := op L ∘ f ∘ affine L a d
    ContDiffAt ℝ ∞ G y ∧ ‖G y - ContinuousLinearMap.id ℝ _‖ ≤ factor L * ε ∧
      ‖fderiv ℝ G y‖ ≤ factor L * ε := by
  let z := affine L a d y
  have hf : ContDiffAt ℝ ∞ f z := contDiffAt_pi.mpr fun i =>
    contDiffAt_pi.mpr fun j => (h i j).1
  have hb : ‖f z - A‖ ≤ ε := (pi_norm_le_iff_of_nonneg he.le).mpr fun i =>
    (pi_norm_le_iff_of_nonneg he.le).mpr fun j => (h i j).2.1.le
  have hdf : ‖fderiv ℝ f z‖ ≤ ε / d := by
    refine (fderiv ℝ f z).opNorm_le_bound (div_pos he hd).le ?_
    intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    let P : Coeff n →L[ℝ] ℝ := (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i)
    have hd' := (P.hasFDerivAt.comp z (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
    change ‖(P.comp (fderiv ℝ f z)) v‖ ≤ _
    rw [← hd']
    exact ((fderiv ℝ (P ∘ f) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((le_div_iff₀' hd).mpr (h i j).2.2.le) (norm_nonneg _))
  have hs : ContDiffAt ℝ ∞ (affine L a d) y := by unfold affine; fun_prop
  refine ⟨(op L).contDiff.contDiffAt.comp y (hf.comp y hs),?_,?_⟩
  · change ‖op L (f z) - _‖ ≤ _
    rw [← ha, ← map_sub]
    exact ((op L).le_opNorm _).trans (mul_le_mul
      (le_mul_of_one_le_right (norm_nonneg _) (by simp)) hb (norm_nonneg _) (by unfold factor; positivity))
  · rw [((op L).hasFDerivAt.comp y ((hf.differentiableAt (by simp)).hasFDerivAt.comp y
        (affine_deriv L a d y))).fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    rw [factor,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    calc
      _ ≤ ε / d * (d * ‖L.toContinuousLinearMap‖) := by gcongr
      _ = ‖L.toContinuousLinearMap‖ * ε := by field_simp
      _ ≤ _ := by gcongr; simp


lemma parametrize (o : N) (F : N → M) (L : Space M.dim ≃L[ℝ] Model N)
    {d : ℝ} (hd : 0 < d) {U : Set N} (ho : IsOpen U)
    (hf : ContMDiffOn N.model M.model ∞ F U)
    (hj : ∀ x ∈ U, Function.Injective (mfderiv N.model M.model F x))
    (y : Space M.dim)
    (hz : affine L (extChartAt N.model o o) d y ∈ interior (extChartAt N.model o).target)
    (hu : (extChartAt N.model o).symm (affine L (extChartAt N.model o o) d y) ∈ U) :
    let e := extChartAt N.model o
    let z := affine L (e o) d y
    let f := (F ∘ e.symm) ∘ affine L (e o) d
    let D := mfderiv 𝓘(ℝ,Space M.dim) M.model f y
    ContMDiffAt 𝓘(ℝ,Space M.dim) M.model ∞ f y ∧ D.IsInvertible ∧
      ∀ v : Space M.dim, D v = d • ∑ i, L v i •
        mfderiv N.model M.model F (e.symm z) (chartFrame o (e.symm z) i) := by
  intro e z f D
  have h1 := hf.contMDiffAt (ho.mem_nhds hu)
  have h2 : ContMDiffAt 𝓘(ℝ,Model N) N.model ∞ e.symm z :=
    (contMDiffWithinAt_extChartAt_symm_target o (interior_subset hz)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hz)
  have h3 : ContDiffAt ℝ ∞ (affine L (e o) d) y := by unfold affine; fun_prop
  have hd1 := h1.mdifferentiableAt (by simp)
  have hd2 := h2.mdifferentiableAt (by simp)
  have eq (v : Space M.dim) : D v =
      mfderiv N.model M.model F (e.symm z) (mfderiv 𝓘(ℝ,Model N) N.model e.symm z (d • L v)) := by
    unfold D f
    rw [mfderiv_comp y (hd1.comp z hd2) (h3.contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_comp z hd1 hd2,mfderiv_eq_fderiv,(affine_deriv L (e o) d y).fderiv]
    rfl
  refine ⟨(h1.comp z h2).comp y h3.contMDiffAt,?_,?_⟩
  · have inj : Function.Injective D := by
      intro v w h
      have a := hj _ hu ((eq v).symm.trans (h.trans (eq w)))
      have hr : range N.model ∈ 𝓝 z := mem_of_superset (mem_interior_iff_mem_nhds.mp hz)
        (by rw [extChartAt_target]; exact inter_subset_right)
      have k := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (interior_subset hz)
      rw [mfderivWithin_of_mem_nhds hr] at k
      have b := congrArg (mfderiv N.model 𝓘(ℝ,Model N) e (e.symm z)) a
      have c : d • L v = d • L w :=
        (DFunLike.congr_fun k (d • L v)).symm.trans (b.trans (DFunLike.congr_fun k (d • L w)))
      exact L.injective (smul_right_injective _ hd.ne' c)
    change (D : Space M.dim →L[ℝ] Model M).IsInvertible
    let A : Space M.dim →L[ℝ] Model M := D
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Model,Space])).mp inj
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩
  · intro v
    rw [eq]
    have dec : L v = ∑ i, L v i • Pi.single i (1:ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [dec]
    let J : Model N →L[ℝ] Tangent N (e.symm z) := mfderiv 𝓘(ℝ,Model N) N.model e.symm z
    have hJ (i : Fin N.dim) : J (Pi.single i 1) = chartFrame o (e.symm z) i := KernelInterior.inverse_frame hz i
    change mfderiv N.model M.model F (e.symm z) (J (d • ∑ i, L v i • Pi.single i 1)) = _
    simp only [map_smul,map_sum,hJ]

lemma frame (o : N) (h : RiemannianMetric N) (dim : N.dim = m) :
    ∃ L : Space m ≃L[ℝ] Model N, ∀ v w,
      h.g o ((basis o).equivFun.symm (L v)) ((basis o).equivFun.symm (L w)) = ⟪v,w⟫_ℝ := by
  subst m
  obtain ⟨L,hL⟩ := TerminalEntropy.poleFrame h o
  let B : Model N ≃ₗ[ℝ] Model N := (basis o).equivFun
  refine ⟨L.trans B.toContinuousLinearEquiv,fun v w => ?_⟩
  change h.g o (B.symm (B (L v))) (B.symm (B (L w))) = _
  rw [B.symm_apply_apply,B.symm_apply_apply,hL]

lemma bilinear_sum {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X : Fin n → V) (v w : Fin n → ℝ) :
    B (∑ i, v i • X i) (∑ j, w j • X j) =
      ∑ i, ∑ j, v i * (w j * B (X i) (X j)) := by
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]


def Nice (G : RiemannianMetric M) (p : M) (ε : ℝ) :=
  ∃ (e : OpenPartialHomeomorph (Space M.dim) M) (P : Space M.dim → MetricOp M.dim),
    e 0 = p ∧ e.source = Metric.ball 0 1 ∧
    ContMDiffOn 𝓘(ℝ,Space M.dim) M.model ∞ e e.source ∧
    ContMDiffOn M.model 𝓘(ℝ,Space M.dim) ∞ e.symm e.target ∧
    ContDiffOn ℝ ∞ P (Metric.ball 0 1) ∧
    ∀ y ∈ Metric.ball (0 : Space M.dim) 1,
      (∀ v w, let D := mfderiv 𝓘(ℝ,Space M.dim) M.model e y
              ⟪P y v,w⟫_ℝ = G.g (e y) (D v) (D w)) ∧
      ‖P y - ContinuousLinearMap.id ℝ _‖ ≤ ε ∧ ‖fderiv ℝ P y‖ ≤ ε

/-- The spatial dilation cancels the metric rescaling in the pullback. -/
lemma nice (hm : Closed M) (o : N) (h : RiemannianMetric N) (p : M)
    (L : Space M.dim ≃L[ℝ] Model N)
    (hl : ∀ v w, h.g o ((basis o).equivFun.symm (L v))
      ((basis o).equivFun.symm (L w)) = ⟪v,w⟫_ℝ)
    {F : N → M} {U : Set N} {A G : RiemannianMetric M} {d ε : ℝ}
    (hd : 0 < d) (he : 0 < ε) (hc : ChartEstimate o h p F U A d ε)
    (hG : Scaled A G (d^2)⁻¹) : Nice G p (factor L * ε) := by
  obtain ⟨ho,_,_,hp,_,hf,hj,hemb,hh⟩ := hc
  let e := extChartAt N.model o
  let Z := affine L (e o) d
  let B := Metric.ball (0 : Space M.dim) 1
  let f := (F ∘ e.symm) ∘ Z
  let R := fun z i j => pulledCoefficient F A o i j z
  let P := op L ∘ R ∘ Z
  let V := fun i j => coefficient h o i j (e o)
  have hV : op L V = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    rw [op_apply,ContinuousLinearMap.id_apply,← hl,Module.Basis.equivFun_symm_apply,
      Module.Basis.equivFun_symm_apply,bilinear_sum]
    simp only [V,coefficient,e]
    rw [extChartAt_to_inv (I := N.model) o]
    simp only [chartFrame,Transport.Native.extend_self]
  have ok (y) (hy : y ∈ B) := hh (L y) (by
    rw [hl,real_inner_self_eq_norm_sq]
    have h1 : ‖y‖ < 1 := by simpa [B] using hy
    nlinarith [norm_nonneg y])
  have par (y) (hy : y ∈ B) := parametrize o F L hd ho hf hj y (ok y hy).1 (ok y hy).2.1
  have inj : InjOn f B := by
    intro v hv w hw heq
    have eq := congrArg Subtype.val (hemb.injective
      (a₁ := ⟨_,(ok v hv).2.1⟩) (a₂ := ⟨_,(ok w hw).2.1⟩) heq)
    have hZ : Z v = Z w := e.symm.injOn (interior_subset (ok v hv).1)
      (interior_subset (ok w hw).1) eq
    exact L.injective (smul_right_injective _ hd.ne' (add_left_cancel hZ))
  obtain ⟨E,hE,hB,hinv⟩ := makeChart hm f B Metric.isOpen_ball inj
    (fun y hy => ⟨(par y hy).1,(par y hy).2.1⟩)
  have bound (y) (hy : y ∈ B) : ContDiffAt ℝ ∞ P y ∧
      ‖P y - ContinuousLinearMap.id ℝ _‖ ≤ factor L * ε ∧ ‖fderiv ℝ P y‖ ≤ factor L * ε := by
    apply bounds L (e o) hd he R y V hV
    intro i j
    obtain ⟨hs,hb,hm'⟩ := (ok y hy).2.2 i j
    have hn : e.target ∈ 𝓝 (Z y) := mem_interior_iff_mem_nhds.mp (ok y hy).1
    refine ⟨hs.contDiffAt hn,hb,?_⟩
    have h1 := hm' 1 le_rfl (by norm_num)
    change (extChartAt N.model o).target ∈ 𝓝 (extChartAt N.model o o + d • L y) at hn
    rw [pow_one,norm_iteratedFDerivWithin_one _ (uniqueDiffWithinAt_of_mem_nhds hn),
      fderivWithin_of_mem_nhds hn] at h1
    exact h1
  refine ⟨E,P,?_,hB,?_,hinv,fun y hy => (bound y hy).1.contDiffWithinAt,
    fun y hy => ⟨?_,(bound y hy).2⟩⟩
  · rw [hE]
    simp [f,Z,affine,e,hp]
  · rw [hB,hE]
    exact fun y hy => (par y hy).1.contMDiffWithinAt
  · intro v w
    dsimp only
    rw [hE]
    have dv := (par y hy).2.2 v
    have dw := (par y hy).2.2 w
    change ⟪P y v,w⟫_ℝ = G.g (f y) _ _
    have cancel (X Y : Tangent M (f y)) : (d^2)⁻¹ * A.g (f y) (d • X) (d • Y) = A.g (f y) X Y := by
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      field_simp
    erw [dv,dw,hG,cancel,bilinear_sum]
    change ⟪op L (R (Z y)) v,w⟫_ℝ = _
    rw [op_apply]
    rfl


/-- At a sufficiently late sample the transported negative upper bound lies strictly
below the chart entropy lower bound. Only frequent defect concentration is needed. -/
lemma incompatible [ConnectedSpace M] {g : ℝ → RiemannianMetric M} {T C c : ℝ}
    {G : ℕ → ℝ → RiemannianMetric M} {A H b Q : ℕ → ℝ} {x : ℕ → M}
    (S : DefectLower.Samples g T C c G A H b Q x)
    (p : M) (r η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (hn : ∀ i, 0 ≤ η i)
    (hr : ∀ i, r i ≤ η i) (charts : ∀ i, Nice (G i 0) p (r i))
    (dist : ∀ i, distReal (G i 0) p (x i) ≤ H i)
    (sc : ∀ i y, -η i ≤ scalar (G i 0) y)
    (V : ∀ i t, Volume (G i t)) (u : ℕ → ℝ → M → ℝ)
    (hu : ∀ i, KernelCompact.Kernel (V i) 0 (b i) (x i) (u i))
    (norm : ∀ i, Normalized (V i 0) (u i 0))
    {β : ℝ} (hβ : 0 < β)
    (mass : ∃ᶠ i in atTop, β ≤ DefectLower.mass (V i) (u i) (x i) (b i) (Q i)) : False := by
  obtain ⟨φ,B,hp,ht⟩ := DefectTransport.transport
  have hC : 0 ≤ C := by
    have e := S.bound 0 0 ⟨le_rfl,S.horizon 0⟩ p
    rw [sub_zero] at e
    exact (mul_nonneg (Real.sqrt_nonneg _) (S.horizon 0).le).trans ((le_div_iff₀ (S.horizon 0)).mp e)
  obtain ⟨K,_,tr⟩ := ht M S.closed C hC
  obtain ⟨D,ε,_,he,est⟩ := CutoffEntropy.estimate M S.closed φ B hp
  have hsmall := S.small.sqrt
  rw [Real.sqrt_zero] at hsmall
  have h1 := hsmall.add (hsmall.const_mul (2*K))
  have h2 := S.small.add (hsmall.const_mul (2*K))
  have lower := (hη.const_mul (-D)).sub (S.small.const_mul (5*B/(1/10)^2))
  have upper := (Real.continuous_exp.continuousAt.tendsto.comp (S.small.const_mul (-(B/(1/10)^2)))).const_mul (-β)
  simp only [mul_zero,zero_add,sub_zero,Real.exp_zero,mul_one] at h1 h2 lower upper
  obtain ⟨i,hm,hH,ha,hb,he',hlt⟩ := (mass.and_eventually
    ((S.small.eventually (ge_mem_nhds (show (0:ℝ) < 1/10 by norm_num))).and
    ((h1.eventually (ge_mem_nhds (show (0:ℝ) < 1/20 by norm_num))).and
    ((h2.eventually (ge_mem_nhds (show (0:ℝ) < 1/20 by norm_num))).and
    ((hη.eventually (ge_mem_nhds he)).and
    (upper.eventually_lt lower (neg_lt_zero.mpr hβ))))))).exists
  have pos := S.horizon i
  have qp := S.positive i
  have bp := (half_pos pos).trans (S.lo i)
  have flow : IsFlow (G i) (Icc 0 (b i)) := DefectSign.restrictFlow (S.flow i)
    (fun _ h => ⟨h.1,h.2.trans_lt (S.hi i)⟩)
  have tiny : 1 / Real.sqrt (Q i) ≤ H i := by
    rw [one_div,← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt (S.inv i)).trans_eq (Real.sqrt_sq pos.le)
  have time : 0 ≤ b i - 1/(2*Q i) := by
    rw [show 1/(2*Q i) = (Q i)⁻¹/2 by ring]
    nlinarith [S.inv i,S.lo i]
  have t := tr (G i) (H i) (b i) (Q i) β bp (S.hi i) qp hβ ha
    ((add_le_add_left tiny _).trans hb) flow
    (fun s hs => S.bound i s ⟨hs.1,hs.2.trans_lt (S.hi i)⟩) (V i) (x i) (u i) (hu i) time
  have sets (m : RiemannianMetric M) :
      {y | distReal m (x i) y < 1 / Real.sqrt (Q i)} =
      {y | distance m (x i) y < ENNReal.ofReal (Real.sqrt (Q i))⁻¹} := by
    ext y
    simp only [mem_ofPred_eq,distReal,one_div]
    rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < (Real.sqrt (Q i))⁻¹),
      ENNReal.ofReal_toReal (DefectTransport.fin _ _ _)]
  have trans := t (by rw [sets]; exact hm)
  obtain ⟨e,P,h0,src,sm,inv,reg,data⟩ := charts i
  let s : Slice M := ⟨G i 0,V i 0,u i 0,x i,e,P,b i,H i,η i⟩
  have cut (L : ℝ) : cutoff (G i) (x i) φ (H i) K L 0 = weight (G i 0) (x i) φ L := by
    funext y
    simp [cutoff,weight,DistanceCutoff.shift]
  have sd : s.Data φ B := by
    refine ⟨norm i,bp,(S.hi i).le,by change H i ≤ 1; linarith,hn i,src,sm,inv,?_,reg,?_,?_⟩
    · change distReal (G i 0) (e 0) (x i) ≤ _
      rw [h0]
      exact (dist i).trans hH
    · intro y hy
      obtain ⟨a,b',c'⟩ := data y hy
      exact ⟨a,b'.trans (hr i),c'.trans (hr i),sc i _⟩
    · intro L hL
      have l := (trans L hL).2.2.2
      rw [cut] at l
      exact l
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,low⟩ := est s sd he'
  have up := (trans (1/10) (Or.inl rfl)).2.2.1
  dsimp only at up
  rw [cut,sub_zero] at up
  exact (not_lt_of_ge (low.trans up)) hlt


/-- D04.A07. Select the large scale first, then the singular sample at that scale. -/
theorem nonflat : Statement := by
  intro M N g T p closed sing L A hL hp hA o h hn hf _ conv entropy flat
  obtain ⟨hm,conn,ht,flow,C,bound⟩ := closed
  obtain ⟨q,t,c,hc,hq,_,ht',hs⟩ := sing
  have ho : N.model.IsInteriorPoint o :=
    (N.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      (show o ∉ N.model.boundary N by simp [hn])
  have slices (s : ℝ) (hneg : s < 0) :
      pointedConvergence (A := fun _ => M) (fun _ => p) (fun n => A n s) o (h s) := by
    obtain ⟨D,hD⟩ := conv (s-1) s (by linarith) hneg
    exact ⟨D,hD.2.1 s ⟨by linarith,le_rfl⟩⟩
  obtain ⟨D0,_⟩ := slices (-1) (by norm_num)
  obtain ⟨j,hj⟩ := D0.pointedEmbedding.exists
  obtain ⟨E,hE⟩ := frame o (h (-1)) (m := M.dim) hj.1
  obtain ⟨H,anti,pos,small⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have sel := SingularChoice.selection M N g T C c p q t hm ht flow bound hc hq ht' hs
    o h ho hf flat L A hL hp hA slices H pos anti small
  choose n d F U G data using sel
  let a := fun i => L (n i) / d i ^ 2
  have hd (i) : 0 < d i := (data i).2.1
  have ha (i) : 0 < a i := div_pos (hp _) (sq_pos_of_pos (hd i))
  have large : Tendsto a atTop atTop := by
    have tn : Tendsto n atTop atTop := tendsto_atTop_mono (f := id) (fun i => (data i).1) tendsto_id
    refine tendsto_atTop_mono (f := L ∘ n) (fun i => ?_) (hL.comp tn)
    exact le_div_self (hp _).le (sq_pos_of_pos (hd i))
      (pow_le_one₀ (hd i).le (data i).2.2.1)
  have pick (i) : ∃ k, Sample p q t T c (a i) (H i) (H i) (G i) k :=
    (data i).2.2.2.2.2.2.2.2.2.exists
  choose k hk using pick
  let x := fun i => q (k i)
  let b := fun i => H i - a i * (T - t (k i))
  let Q := fun i => rmNorm (G i (b i)) (x i)
  have S : DefectLower.Samples g T C c G a H b Q x := by
    refine ⟨hm,conn,ht,hc,large,small,ha,pos,?_,?_,?_,?_,?_,fun _ => rfl,?_,?_⟩
    all_goals
      intro i
      obtain ⟨_,_,_,_,_,_,sc,fl,bd,_⟩ := data i
      obtain ⟨_,lo,hi,lw,inv⟩ := hk i
      first | exact sc | exact fl | exact bd | exact lo | exact hi | exact lw | exact inv
  let V := fun i => (KernelCompact.volumes hm (G i)).some
  have kernels (i) : ∃ u, KernelCompact.Kernel (V i) 0 (b i) (x i) u ∧
      Normalized (V i 0) (u 0) := by
    have hb := (half_pos (pos i)).trans (S.lo i)
    have flow' : IsFlow (G i) (Icc 0 (b i)) := DefectSign.restrictFlow (S.flow i)
      (fun _ h => ⟨h.1,h.2.trans_lt (S.hi i)⟩)
    obtain ⟨u,hu,hu',_⟩ := (KernelCompact.existsUnique hm conn (G i) 0 (b i) hb flow').2 (V i) (x i)
    exact ⟨u,hu,hu' 0 ⟨le_rfl,hb⟩⟩
  choose u hu norm using kernels
  have time (i) : H i < a i * T := (data i).2.2.2.1
  obtain ⟨σ,_,_,_,_,_,_,_,β,mono,_,_,_,_,_,_,_,_,_,hβ,mass⟩ :=
    DefectLower.lower M g T C c hm conn ht flow bound hc entropy G a H b x large small
      (fun i => ⟨ha i,pos i,time i,S.scaled i,S.flow i,S.bound i,S.lo i,S.hi i,S.lower i,S.inv i⟩)
      V u hu
  obtain ⟨D,hD⟩ := scalar_floor hm ht flow
  let r := fun i => factor E * H i
  let η := fun i => r i + |D| / a i
  have lim : Tendsto η atTop (𝓝 0) := by
    simpa only [η,r,Function.comp_apply,div_eq_mul_inv,mul_zero,add_zero] using
      (small.const_mul (factor E)).add ((tendsto_inv_atTop_zero.comp large).const_mul |D|)
  have le (i) : r i ≤ η i := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (ha i).le)
  refine incompatible S p r η lim (fun i => le_trans ?_ (le i)) le ?_ ?_ ?_ V u hu norm
    hβ ?_
  · unfold r factor
    have := pos i
    positivity
  · intro i
    obtain ⟨_,_,_,_,ch,scale,_⟩ := data i
    exact nice hm o (h (-1)) p E hE (hd i) (pos i) ch scale
  · intro i
    exact (ENNReal.toReal_lt_of_lt_ofReal (hk i).1).le
  · intro i y
    have tai := ha i
    have hi : T + (0 - H i) / a i ∈ Ico 0 T := by
      rw [zero_sub,neg_div,← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr ((div_le_iff₀' tai).mpr (time i).le),
        sub_lt_self _ (div_pos (pos i) tai)⟩
    rw [DefectLower.scaled_eq tai (S.scaled i 0 ⟨le_rfl,pos i⟩),DefectLower.scalar_scale]
    have rr : 0 ≤ r i := by unfold r factor; have := pos i; positivity
    have hh := div_le_div_of_nonneg_right ((neg_le_neg (le_abs_self D)).trans (hD _ hi y)) tai.le
    rw [neg_div] at hh
    unfold η
    linarith
  · exact mono.tendsto_atTop.frequently (Eventually.of_forall mass).frequently

end IndexGeometry.GEO12.D04A07


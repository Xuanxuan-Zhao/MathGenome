import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Conformal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeGreenC2
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology CompactlySupported
namespace IndexGeometry.GEO12.Yamabe.SliceData.GreenC2
open Geometry TensorCalculus Transport.Native Sobolev
variable {M : Manifold} {x b : M} (g : RiemannianMetric M)
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

open P202.Geometry.ScalarCalculus
private abbrev R (b : M) := P202.ScalarData.rho (Transport.metric g) (Transport.index b)

private lemma density_eq (hx : x ∈ (chart b).source) : coordinateDensity g b x = R g b x := by
  have hx' : x ∈ (Atlas.chart M b).source := by simpa [chart, Atlas.chart] using hx
  unfold coordinateDensity R P202.ScalarData.rho
  dsimp only
  congr 2
  ext i j
  unfold P202.LeviCivitaData.metricMatrix
  rw [Matrix.of_apply]
  change g.g x (coordField b i x) (coordField b j x) = _
  rw [← Transport.frame_eq b x hx', ← Transport.frame_eq b x hx']
  exact (Transport.pairing_eq g x _ _).symm

private lemma base_mem (hx : x ∈ (chart b).source) :
    x ∈ (Transport.TB M).baseSet (Transport.index b) := by
  rw [Transport.base]
  simpa [chart, Atlas.chart] using hx

private lemma R_smooth (b : M) : ScalarOn M (chart b).source (R g b) := by
  apply Support.AtlasComparison.scalarOfAmbient
  intro y hy
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
  exact rho_smooth (Transport.metric g) (Transport.index b) ⟨y,base_mem hy⟩

private lemma R_pos (hx : x ∈ (chart b).source) : 0 < R g b x :=
  rho_positive (Transport.metric g) (Transport.index b) ⟨x,base_mem hx⟩

private lemma div_basis (hx : x ∈ (chart b).source) (i : Fin M.dim) :
    divergence g (coordField b i) x = (R g b x)⁻¹ * d (R g b) x (coordField b i x) := by
  have hx' : x ∈ (Atlas.chart M b).source := by simpa [chart, Atlas.chart] using hx
  let y : (Transport.TB M).baseSet (Transport.index b) := ⟨x,base_mem hx⟩
  have H := christoffel_rho P202.Geometry.LeviCivita.christoffel_formula
    (Transport.metric g) (Transport.connection g) (Transport.isLeviCivita g) (Transport.index b) y i
  have ho : IsOpen (chart b).source := isOpen_extChartAt_source b
  rw [← Transport.derivative_eq ho (R_smooth g b) hx]
  refine (trace_chart g hx (leviLinear g (diff_of_smooth ho hx (extend_smooth b (basis b i))))).trans ?_
  simp only [Transport.christoffel_eq, P202.ScalarData.coordinateDerivative, y,
    ← Transport.frame_eq b x hx'] at H
  exact H

private lemma target_open (hc : Closed M) (b : M) : IsOpen (chart b).target := by
  let := ModelWithCorners.Boundaryless.of_boundary_eq_empty hc.2
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have h := (chart b).map_target hy
  rw [← (chart b).right_inv hy]
  apply mem_interior_iff_mem_nhds.mp
  exact (M.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ b) (by simpa [chart] using h)).mp BoundarylessManifold.isInteriorPoint

open private chartEmbedding chartWeight chartIntegrand_embedding chartIntegrand_support from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

private lemma chart_formula [CompactSpace M] (P : ChartPartition M)
    {f : M → ℝ} (hf : Continuous f) (hs : tsupport f ⊆ (chart b).source)
    (F : Model M → ℝ) (h0 : ∀ z ∉ (chart b).target, F z = 0)
    (he : ∀ x ∈ (chart b).source, F (chart b x) = f x * R g b x) :
    integral P g f = ∫ z, F z := by
  let G := Transport.metric g
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let c := Atlas.chart M b
  have hm := M.compatible (chart_mem_atlas _ b)
  let u : C_c(M, ℝ) := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
  have hs' : tsupport u ⊆ c.source := by simpa [c,Atlas.chart,u,chart] using hs
  refine (Support.Integration.volumeComparison M g G (Transport.pairing_eq g) P u).symm.trans ?_
  rw [P202.Geometry.RiemannianVolume.integral_chart_sqrt G u K c hm hs']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ range (chartEmbedding c)
  · obtain ⟨p,rfl⟩ := hz
    have hp : p.val ∈ (chart b).source := by
      simp [chart]
    have hv : chartEmbedding c p = chart b p.val := (Support.AtlasComparison.extValue M b _).symm
    rw [chartIntegrand_embedding, hv, he _ hp, ← density_eq g hp, chartWeight,
      (P202.Geometry.RiemannianVolume.density_coordinates G K c hm p).1]
    change f p.val * _ = _
    congr 1
    unfold coordinateDensity P202.VolumeData.gramMatrix
    dsimp only [c]
    simp only [Support.Integration.frameCoords, G, Transport.pairing_eq g p.val]
  · have hn : z ∉ (chart b).target := by
      intro h
      refine hz ⟨⟨(chart b).symm z, ?_⟩, ?_⟩
      · simpa [chart, c, Atlas.chart] using (chart b).map_target h
      exact (Support.AtlasComparison.extValue M b _).symm.trans ((chart b).right_inv h)
    rw [h0 z hn]
    exact not_ne_iff.mp (mt (@chartIntegrand_support _ _ _ _ _ G u K c hm z) hz)

private lemma euclidean_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (v : Fin n → ℝ) :
    (∫ z, fderiv ℝ f z v) = 0 := by
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := MeasureTheory.volume) hs
  have hd := (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := MeasureTheory.volume) (hs.fderiv ℝ)
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hd) (by simpa using hi)
    (fun _ _ => differentiableAt_const _) (fun z _ => hf.differentiable one_ne_zero z)
  simpa using H

private lemma pull_deriv (hx : x ∈ (chart b).source) (i : Fin M.dim)
    {φ : Model M → ℝ} (hφ : ContDiff ℝ 1 φ) :
    d (φ ∘ chart b) x (coordField b i x) =
      fderiv ℝ φ (chart b x) (Pi.single i 1) := by
  have hm : MDifferentiableAt M.model 𝓘(ℝ, Model M) (chart b) x :=
    mdifferentiableAt_extChartAt (by simpa [chart] using hx)
  have he : components b x (coordField b i x) = components b b (basis b i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [coord_basis] at he
  unfold d
  rw [mfderiv_comp_apply x (hφ.differentiable (by simp) _).mdifferentiableAt hm,
    mfderiv_eq_fderiv]
  change fderiv ℝ φ _ (components b x (coordField b i x)) = _
  rw [he, Pi.basisFun_apply]

private lemma extension (hc : Closed M) {q : M → ℝ}
    (hq : ContMDiffOn M.model 𝓘(ℝ, ℝ) 1 q (chart b).source)
    (hs : tsupport q ⊆ (chart b).source) :
    ∃ φ : Model M → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ (chart b).target ∧ ∀ x ∈ (chart b).source, φ (chart b x) = q x := by
  classical
  let := hc.1
  let e := chart b
  let φ := e.target.indicator (q ∘ e.symm)
  have hk := (isClosed_tsupport q).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt b).mono hs)
  have hsub : tsupport φ ⊆ e '' tsupport q := by
    apply closure_minimal _ hk.isClosed
    intro y hy
    have hm : y ∈ e.target := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    refine ⟨_,subset_tsupport q ?_,e.right_inv hm⟩
    intro h
    exact hy ((indicator_of_mem hm _).trans h)
  have ht : tsupport φ ⊆ e.target := hsub.trans (image_subset_iff.mpr fun _ h => e.map_source (hs h))
  refine ⟨φ,contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset (isClosed_tsupport _) hsub,
    ht,fun y hy => ?_⟩
  · intro y
    by_cases h : y ∈ e.target
    · have hd := (hq.comp (contMDiffOn_extChartAt_symm b) e.mapsTo_symm).contDiffOn
      exact (hd.contDiffAt ((target_open hc b).mem_nhds h)).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((target_open hc b).mem_nhds h) fun _ hz => indicator_of_mem hz _)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht y) h))
  · change φ (e y) = _
    rw [show φ (e y) = _ from indicator_of_mem (e.map_source hy) (q ∘ e.symm),
      Function.comp_apply,e.left_inv hy]

private abbrev C1 (X : TangentField M) :=
  ContMDiff M.model (M.model.prod 𝓘(ℝ, Model M)) 1
    (fun y => (⟨y,X y⟩ : TangentBundle M.model M))

private def Good (P : ChartPartition M) (X : TangentField M) :=
  C1 X ∧ Continuous (divergence g X) ∧ integral P g (divergence g X) = 0

/- For a localized coefficient q, the density times div(q ∂ᵢ) is the
coordinate derivative of the zero extension of q times the density. -/
set_option maxHeartbeats 800000 in
private lemma component (hc : Closed M) (P : ChartPartition M)
    {q : M → ℝ} (hq : ContMDiffOn M.model 𝓘(ℝ, ℝ) 1 q (chart b).source)
    (hs : tsupport q ⊆ (chart b).source) (i : Fin M.dim) :
    Good g P (q • coordField b i) := by
  let := hc.1
  have ho : IsOpen (chart b).source := isOpen_extChartAt_source b
  have hX : VectorFieldOn M (chart b).source (coordField b i) := extend_smooth b _
  refine ⟨hq.smul_section_of_tsupport ho hs (hX.of_le (by simp)), ?_⟩
  let f := divergence g (q • coordField b i)
  have hsub : tsupport f ⊆ (chart b).source := by
    apply Subset.trans _ hs
    apply closure_minimal _ (isClosed_tsupport q)
    intro y hy
    by_contra hn
    apply hy
    apply Conformal.div_zero
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
    change q z • coordField b i z = (0 : Tangent M z)
    rw [show q z = 0 from hz,zero_smul]
  obtain ⟨φ,hφ,hk,ht,he⟩ := extension hc (hq.mul ((R_smooth g b).of_le (by simp)))
    ((tsupport_mul_subset_left (g := R g b)).trans hs)
  let F := fun z => fderiv ℝ φ z (Pi.single i 1)
  have eq (y : M) (hy : y ∈ (chart b).source) : F (chart b y) = f y * R g b y := by
    have ht' : φ ∘ chart b =ᶠ[𝓝 y] fun z => q z * R g b z :=
      eventuallyEq_of_mem (ho.mem_nhds hy) he
    have hq' := (hq.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)
    have hp := (R_pos g hy).ne'
    unfold F f
    rw [← pull_deriv hy i hφ, d_congr ht', d_mul hq' (diff_scalar_on ho hy (R_smooth g b)),
      Conformal.div_mul g hq' (diff_of_smooth ho hy hX), div_basis g hy]
    field_simp
    ring
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ (chart b).source
    · have hF : Continuous F := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have h := (hF.comp_continuousOn (continuousOn_extChartAt b)).div
        (R_smooth g b).continuousOn (fun _ h => (R_pos g h).ne')
      apply (h.continuousAt (ho.mem_nhds hy)).congr
      filter_upwards [ho.mem_nhds hy] with z hz
      exact (div_eq_iff (R_pos g hz).ne').mpr (eq z hz)
    exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsub y) hy)).symm
  refine ⟨hf,(chart_formula g P hf hsub F ?_ eq).trans (euclidean_zero hφ hk _)⟩
  intro z hz
  unfold F
  rw [fderiv_of_notMem_tsupport ℝ (mt (@ht z) hz)]
  rfl

private lemma linearity (hc : Closed M) (P : ChartPartition M) {u v : M → ℝ}
    (hu : Continuous u) (hv : Continuous v) (r : ℝ) :
    integral P g (fun y => u y + r * v y) = integral P g u + r * integral P g v := by
  let := hc.1
  let G := Transport.metric g
  obtain ⟨μ,⟨_,hfin,hμ⟩,_⟩ := P202.Geometry.RiemannianVolume.measure_representation_exists G
  let : IsFiniteMeasure μ := ⟨hfin _ isCompact_univ⟩
  have e (f : M → ℝ) (hf : Continuous f) : integral P g f = ∫ y, f y ∂μ := by
    let F : C_c(M, ℝ) := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
    exact (Support.Integration.volumeComparison M g G (Transport.pairing_eq g) P F).symm.trans (hμ F).symm
  rw [e (fun y => u y + r * v y) (hu.add (continuous_const.mul hv)),e _ hu,e _ hv,
    integral_add (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul r),
    integral_const_mul]

private lemma sum_good (hc : Closed M) (P : ChartPartition M) {ι : Type} (s : Finset ι)
    (W : ι → TangentField M) (hw : ∀ i, Good g P (W i)) : Good g P (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have he : divergence g 0 = fun _ => 0 := funext fun _ => Conformal.div_zero g EventuallyEq.rfl
    refine ⟨Bundle.contMDiff_zeroSection ℝ (Tangent M), ?_⟩
    rw [he]
    exact ⟨continuous_const,by simp [integral]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    let Z := ∑ j ∈ s, W j
    have he : divergence g (W i + Z) = fun x => divergence g (W i) x + divergence g Z x := by
      funext y
      have hd (v : Tangent M y) : leviCivita g (W i + Z) y v =
          leviCivita g (W i) y v + leviCivita g Z y v := by
        simpa only [nabla, extend_self, Z] using nabla_add_right g (diff_extend v)
          (((hw i).1 y).mdifferentiableAt (by simp)) ((ih.1 y).mdifferentiableAt (by simp))
      simp only [divergence, hd, map_add, LinearMap.add_apply, Conformal.tr_add]
    refine ⟨fun y => ((hw i).1 y).add_section (ih.1 y), ?_⟩
    change Continuous (divergence g (W i + Z)) ∧ integral P g (divergence g (W i + Z)) = 0
    rw [he]
    refine ⟨(hw i).2.1.add ih.2.1, ?_⟩
    simpa only [one_mul,(hw i).2.2,ih.2.2,zero_add] using linearity g hc P (hw i).2.1 ih.2.1 1

private lemma patch_good (hc : Closed M) (P : ChartPartition M)
    {X : TangentField M} (hX : C1 X) {u : M → ℝ} (hu : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ u)
    (hs : tsupport u ⊆ (chart b).source) : Good g P (u • X) := by
  let q := fun i y => u y * coframe b i y (X y)
  have hq (i) : ContMDiffOn M.model 𝓘(ℝ, ℝ) 1 (q i) (chart b).source := by
    intro y hy
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model b) y :=
      contMDiffAt_extChartAt' (by simpa [chart] using hy)
    have ht := he.contMDiffAt_tangentMap (X := (⟨y, X y⟩ : TangentBundle M.model M))
      (m := 1) (by simp)
    have h := (contMDiff_snd_tangentBundle_modelSpace (Model M) 𝓘(ℝ, Model M)
      (n := 1)).contMDiffAt.comp y (ht.comp y (hX y))
    exact (((hu y).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).mul
      ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y h)).contMDiffWithinAt
  let W := fun i => q i • coordField b i
  have he : u • X = ∑ i, W i := by
    funext y
    simp only [Finset.sum_apply, W, q, Pi.smul_apply', mul_smul, ← Finset.smul_sum]
    by_cases hy : y ∈ tsupport u
    · rw [coframe_span (hs hy)]
    simp [image_eq_zero_of_notMem_tsupport hy]
  rw [he]
  exact sum_good g hc P Finset.univ W fun i => component g hc P (hq i)
    ((tsupport_mul_subset_left (g := fun y => coframe b i y (X y))).trans hs) i

/- Decompose a C¹ field into finitely many coordinate fields with C¹
coefficients supported inside the corresponding chart domains. -/
private lemma divergence_C1 (hc : Closed M) (P : ChartPartition M)
    {X : TangentField M} (hX : C1 X) : Good g P X := by
  let := hc.1
  let U := fun a : M => (chart a).source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun a => isOpen_extChartAt_source a)
    (fun y _ => mem_iUnion.mpr ⟨y,mem_extChartAt_source y⟩)
  have H : univ ⊆ ⋃ i : s, U i := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨h,ht⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,h⟩,ht⟩
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i : s => U i) (fun _ => isOpen_extChartAt_source _) H
  let W : s → TangentField M := fun i => (p i : M → ℝ) • X
  have he : ∑ i, W i = X := by
    funext y
    have h := p.sum_eq_one (mem_univ y)
    rw [finsum_eq_sum_of_fintype] at h
    simp only [W, Finset.sum_apply, Pi.smul_apply', ← Finset.sum_smul, h, one_smul]
  exact he ▸ sum_good g hc P Finset.univ W (fun i => patch_good g hc P hX (p i).contMDiff (hp i))

private lemma direction_C1 {U : Set M} {X : TangentField M} {u : M → ℝ}
    (ho : IsOpen U) (hx : x ∈ U) (hu : ContMDiffAt M.model 𝓘(ℝ, ℝ) 2 u x)
    (hX : VectorFieldOn M U X) :
    ContMDiffAt M.model 𝓘(ℝ, ℝ) 1 (fun y => d u y (X y)) x := by
  have hs := (hX.contMDiffAt (ho.mem_nhds hx)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  have ht := hu.contMDiffAt_tangentMap (X := (⟨x,X x⟩ : TangentBundle M.model M))
    (m := 1) (by decide)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := 1)).contMDiffAt.comp x
    (ht.comp x hs)

open Bundle in
private lemma gradient_C1 {u : M → ℝ} (hu : ContMDiff M.model 𝓘(ℝ, ℝ) 2 u) :
    C1 (gradient g u) := by
  intro x
  have ho : IsOpen (chart x).source := isOpen_extChartAt_source x
  have hx : x ∈ (chart x).source := mem_extChartAt_source x
  let t := fun (i : Fin M.dim) (y : M) =>
    d u y (coordField x i y) • raised g (coframe x i) y
  have hs : ContMDiffAt M.model (M.model.prod 𝓘(ℝ, Model M)) 1
      (fun y : M => (⟨y, ∑ i, t i y⟩ : TangentBundle M.model M)) x := by
    apply ContMDiffAt.sum_section (t := t)
    intro i _
    have h := direction_C1 ho hx (hu x) (extend_smooth x (basis x i))
    exact h.smul_section (((raised_smooth g ho (coframe_smooth (x := x) i)).contMDiffAt
      (ho.mem_nhds hx)).of_le (by simp))
  apply hs.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  apply congrArg (fun v => (⟨y,v⟩ : TangentBundle M.model M))
  apply metric_ext g
  intro i
  rw [Conformal.grad_pair]
  simp only [t, map_sum, map_smul, smul_eq_mul, raised, metricDual M]
  have e := congrArg (mvfderiv M.model u y) (coframe_span hy (basis y i))
  simp only [map_sum, map_smul, smul_eq_mul] at e
  simpa only [mul_comm] using! e.symm

theorem identity : Specs.IndexGeometry.GEO12.YamabeGreenC2.result := by
  intro M hc _ _ g P u v hu hv
  have hg := gradient_C1 g hu
  have hy : C1 (v • gradient g u) := fun x =>
    ((hv x).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).smul_section (hg x)
  have hz := divergence_C1 g hc P hy
  have hl : Continuous (L₀ g u) :=
    (continuous_const.mul (divergence_C1 g hc P hg).2.1).add
      ((Conformal.smooth_cont (Conformal.scalar_smooth g)).mul hu.continuous)
  have he : (fun x => a M.dim * g.g x (gradient g u x) (gradient g v x) +
      scalar g x * u x * v x) = fun x => L₀ g u x * v x +
      a M.dim * divergence g (v • gradient g u) x := by
    funext x
    rw [Conformal.div_mul g ((hv x).mdifferentiableAt (by decide))
      ((hg x).mdifferentiableAt (by simp)), Conformal.grad_pair]
    unfold L₀ laplacian
    ring
  rw [he, linearity g hc P (u := fun x => L₀ g u x * v x) (hl.mul hv.continuous) hz.2.1, hz.2.2, mul_zero, add_zero]

end IndexGeometry.GEO12.Yamabe.SliceData.GreenC2

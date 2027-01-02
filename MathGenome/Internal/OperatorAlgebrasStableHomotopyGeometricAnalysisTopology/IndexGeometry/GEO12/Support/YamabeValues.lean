import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeValues
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeIdentities
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC03_02

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory
namespace IndexGeometry.GEO12.Yamabe
open Heat.C03_02 hiding scalar
open Geometry
set_option maxHeartbeats 800000
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {P : ChartPartition M} {I : Set ℝ}
  {g₀ : RiemannianMetric M} {g : ℝ → RiemannianMetric M} {u : ℝ → M → ℝ}

lemma intMono [CompactSpace M] (P : ChartPartition M) (G : RiemannianMetric M)
    {f h : M → ℝ} (hf : Continuous f) (hh : Continuous h) (hle : ∀ x, f x ≤ h x) :
    integral P G f ≤ integral P G h := by
  obtain ⟨μ,hμ,he⟩ := measureRep P G
  rw [he _ hf, he _ hh]
  exact integral_mono (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hle

lemma intPos [CompactSpace M] (P : ChartPartition M) (G : RiemannianMetric M)
    {f : M → ℝ} (hf : Continuous f) (hle : ∀ x, 0 ≤ f x) : 0 ≤ integral P G f := by
  obtain ⟨μ,hμ,he⟩ := measureRep P G
  rw [he _ hf]
  exact integral_nonneg hle

lemma avgLower [CompactSpace M] (P : ChartPartition M) (G : RiemannianMetric M)
    {b : ℝ} (hb : b ≤ 0) (h : ∀ x, b ≤ scalar G x) : b ≤ r P G := by
  obtain ⟨μ,hμ,he⟩ := measureRep P G
  have hs := Conformal.smooth_cont (Conformal.scalar_smooth G)
  have hh := intMono P G continuous_const hs h
  unfold r volume
  rw [he _ hs, he (fun _ => 1) continuous_const, integral_const, smul_eq_mul, mul_one]
  rw [he _ hs, he _ continuous_const, integral_const, smul_eq_mul, mul_comm] at hh
  by_cases hz : μ.real univ = 0
  · simpa [hz] using hb
  exact (le_div_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr hh

lemma decreasing {F D : ℝ → ℝ} (hi : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivWithinAt F (D t) I t) (hn : ∀ t ∈ I, D t ≤ 0) :
    AntitoneOn F I :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_iff_ordConnected.mpr hi)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht))

lemma lapMin (hc : Closed M) (hn : 1 ≤ M.dim) (G : RiemannianMetric M)
    {f : M → ℝ} (hf : ScalarOn M univ f) (x : M) (hm : IsMinOn f univ x) :
    0 ≤ laplacian G f x := by
  have h := minLaw hc (traceFormula (scalarData hc hn G)) f (fun _ => 0) hf
    contMDiffOn_const x (by simpa using hm)
  have e := ((constantSolves G 0 1 one_pos).2 x).unique (hasDerivAt_const 1 (0:ℝ))
  exact e ▸ (show laplacian G (fun _ => 0) x ≤ laplacian G f x from h)

lemma curvatureFloor (h : flow P I g₀ g) (hu : factor I g₀ g u)
    {m : ℝ} (hm : m ≤ 0) (hi : ∀ x, m ≤ scalar g₀ x)
    (T : ℝ) (hT : T ∈ I) (y : M) : m ≤ scalar (g T) y := by
  obtain ⟨hc,hn,h0,ho,hsub,_⟩ := id h
  let := hc.1
  have hs : Icc 0 T ⊆ I := ho.out h0 hT
  let F := fun z : ℝ × M => scalar (g z.1) z.2
  have cf : ContinuousOn F (Icc 0 T ×ˢ univ) :=
    (jointScalar (convex_iff_ordConnected.mpr ho) hn hu).continuousOn.mono
      (prod_mono hs Subset.rfl)
  by_contra! bad
  let ε := (m - F (T,y)) / (T+1)
  have ht0 : 0 ≤ T := hsub hT
  have ep : 0 < ε := div_pos (sub_pos.mpr bad) (by linarith)
  have et : ε * (T+1) = m - F (T,y) := div_mul_cancel₀ _ (by linarith)
  obtain ⟨⟨t,x⟩,⟨ht,_⟩,hx⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(T,y),⟨ht0,le_rfl⟩,trivial⟩ (cf.add (continuous_const.mul continuous_fst).continuousOn
      (g := fun z : ℝ × M => ε * z.1))
  have low (s) (hs' : s ∈ Icc 0 T) (z : M) :
      scalar (g t) x + ε*t ≤ scalar (g s) z + ε*s := hx (a := (s,z)) ⟨hs', trivial⟩
  change ε * (T+1) = m - scalar (g T) y at et
  have neg : scalar (g t) x < m := by
    linarith [low T ⟨ht0,le_rfl⟩ y, mul_nonneg ep.le ht.1]
  have pt : 0 < t := ht.1.lt_of_ne (by rintro rfl; rw [atZero hu h0] at neg; exact neg.not_ge (hi x))
  have mn : ∀ z, scalar (g t) x ≤ scalar (g t) z := fun z => by linarith [low t ht z]
  have hl := lapMin hc (by omega) (g t) (Conformal.scalar_smooth _) x (fun z _ => mn z)
  have nr := neg.le.trans hm
  have hr := avgLower P (g t) nr mn
  have hd := ((evolution M P I g₀ g h t (hs ht)).1 x).add
    (((hasDerivAt_id' t).hasDerivWithinAt (s := I)).const_mul ε)
  have H := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ I \ {t} by simp)).mp
    (hd.mono (sdiff_subset : I \ {t} ⊆ I))
  have H' := H.mono_left (show 𝓝[<] t ≤ 𝓝[I \ {t}] t from by
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pt)]
      with s (hs' : s < t) (hp : 0 < s)
    exact ⟨hs ⟨hp.le, hs'.le.trans ht.2⟩, hs'.ne⟩)
  have hh := le_of_tendsto H' (b := (0:ℝ)) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pt)]
      with s (hs' : s < t) (hp : 0 < s)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
      (low s ⟨hp.le, hs'.le.trans ht.2⟩ x)) (sub_nonpos.mpr hs'.le))
  have dn : 0 ≤ (M.dim : ℝ) - 1 := by linarith [dimPos hn]
  linarith [mul_nonneg dn hl, mul_nonneg_of_nonpos_of_nonpos nr (sub_nonpos.mpr hr)]

lemma rateOfFactor (h : flow P I g₀ g) (hu : factor I g₀ g u) : factorODE P I g u := by
  obtain ⟨v,hv,hd⟩ := makeFactor h
  have he (t) (ht : t ∈ I) (x : M) : u t x = v t x := by
    let z := basis x ⟨0, by have := h.2.1; omega⟩
    have hz : 0 < g₀.g x z z := g₀.positive x z ((basis x).ne_zero _)
    have e := mul_right_cancel₀ hz.ne' (((hu.2.2 t ht x).2 z z).symm.trans
      ((hv.2.2 t ht x).2 z z))
    have ee := congrArg (fun a : ℝ => a ^ c M.dim) e
    rwa [← Real.rpow_mul (hu.2.2 t ht x).1.le, ← Real.rpow_mul (hv.2.2 t ht x).1.le,
      mul_comm _ (c M.dim), exponents h.2.1, Real.rpow_one, Real.rpow_one] at ee
  intro t ht x
  rw [he t ht x]
  exact (hd t ht x).congr (fun s hs => he s hs x) (he t ht x)

theorem curvatureBounds : Specs.IndexGeometry.GEO12.Yamabe.curvatureBounds := by
  intro M _ P I g₀ g u h hu m t ht
  obtain ⟨hc,hn,h0,ho,hsub,_⟩ := id h
  let := hc.1
  have hm : m ≤ 0 := min_le_left _ _
  have low := curvatureFloor h hu hm (fun x => (min_le_right _ _).trans
    (csInf_le (isCompact_range (Conformal.smooth_cont (Conformal.scalar_smooth g₀))).bddBelow
      (mem_range_self x)))
  have hv : 0 ≤ volume P g₀ := intPos _ _ continuous_const (fun _ => zero_le_one)
  have dr := decreasing ho (F := fun s => r P (g s))
    (fun s hs => (evolution M P I g₀ g h s hs).2) (by
      intro s hs
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (dimPos hn).le) (by positivity))
        (intPos _ _ (((Conformal.smooth_cont (Conformal.scalar_smooth _)).sub
          continuous_const).pow 2) (fun _ => sq_nonneg _)))
  have high (s) (hs : s ∈ I) : r P (g s) ≤ r P g₀ := by
    rw [← atZero hu h0]
    exact dr h0 hs (hsub hs)
  refine ⟨avgLower P _ hm (low t ht), high t ht, fun x => ⟨low t ht x, ?_⟩⟩
  let B := c M.dim * (r P g₀ - m)
  have du := rateOfFactor h hu
  have dh := decreasing ho (F := fun s => Real.exp (-B*s) * u s x)
    (fun s hs => (((hasDerivAt_id' s).const_mul (-B)).exp.hasDerivWithinAt).mul (du s hs x))
    (by
      intro s hs
      have ec : 0 ≤ c M.dim := div_nonneg (dimPos hn).le (by norm_num)
      have he : -B + -c M.dim * (scalar (g s) x - r P (g s)) ≤ 0 := by
        unfold B
        nlinarith [mul_nonneg ec (sub_nonneg.mpr (low s hs x)),
          mul_nonneg ec (sub_nonneg.mpr (high s hs))]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos (-B*s)).le (hu.2.2 s hs x).1.le) he])
  have hh := dh h0 ht (hsub ht)
  simp only [mul_zero,Real.exp_zero,hu.2.1,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at hh
  exact hh

open SmoothManifolds
open scoped ENNReal
lemma densityExists (G : RiemannianMetric M) :
    ∃ D : PositiveDensity M, D.value = volumeDensity G := by
  have hp (x : M) (b : Frame M x) : 0 < (gram G x b).det :=
    (MetricVolumeResults.bilinear_gram_posDef (G.g x) (G.symm x) (G.positive x) b).det_pos
  refine ⟨⟨volumeDensity G, fun x b => Real.sqrt_pos.2 (hp x b), ?_, ?_⟩, rfl⟩
  · intro x b d
    rw [MetricVariation.volumeDensity_change G x d, MetricVariation.volumeDensity_change G x b,
      ← mul_assoc, ← abs_mul, mul_comm ((b.toMatrix d).det), ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix]
  · intro U ho b hb x hx
    have hd := TensorCalculus.smooth_det (x := x) (fun y => gram G y (b y))
      (fun i j => (G.smooth U ho _ _ (hb i) (hb j) x hx).contMDiffAt (ho.mem_nhds hx))
    exact ((contDiffAt_id.sqrt (hp x (b x)).ne').comp_contMDiffAt (x := x) (f := fun y => (gram G y (b y)).det) hd).contMDiffWithinAt


lemma volumeRep (hc : Closed M) (P : ChartPartition M) (G : RiemannianMetric M) :
    ∃ μ : Heat.Volume G, ∀ f : M → ℝ, Continuous f →
      integral P G f = ∫ x, f x ∂μ.ν.μ := by
  classical
  let := hc.1
  obtain ⟨D,hD⟩ := densityExists G
  obtain ⟨μ,_,_,he,hchart⟩ := P202.Geometry.RiemannianVolume.measure_chart_exists (Transport.metric G)
  refine ⟨⟨D,hD,⟨μ,?_⟩⟩, fun f hf => ?_⟩
  · intro b
    let e := Sobolev.Scale.openChart hc b
    let d := Atlas.chart M b
    let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
    have hd := M.compatible (chart_mem_atlas _ b)
    ext s hs
    have hm := e.continuousOn.aemeasurable (μ := μ) e.open_source.measurableSet
    have hb : MeasurableSet (e ⁻¹' s ∩ e.source) := by
      have hh := (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_image'
        (e.continuousOn.domRestrict.measurable hs)
      convert hh using 1
      ext x
      exact ⟨fun h => ⟨⟨x,h.2⟩,h.1,rfl⟩, fun ⟨x,hx,he⟩ => he ▸ ⟨hx,x.property⟩⟩
    change Measure.map e (μ.restrict e.source) s =
      ((MeasureTheory.volume.restrict e.target).withDensity
      (fun y => ENNReal.ofReal (Sobolev.rho D b (e.symm y)))) s
    rw [Measure.map_apply_of_aemeasurable hm hs, Measure.restrict_apply' e.open_source.measurableSet,
      ← lintegral_indicator_one hb, (hchart K d hd).1 _ (measurable_one.indicator hb)
        (fun x hx => by
          have h : x ∈ e.source := by
            by_contra hn
            exact hx (indicator_of_notMem (fun hh => hn hh.2) _)
          simpa [e,Sobolev.Scale.openChart,Sobolev.chart,d,Atlas.chart] using h),
      withDensity_apply _ hs, Measure.restrict_restrict hs, ← lintegral_indicator
        (hs.inter e.open_target.measurableSet)]
    congr 1
    funext z
    by_cases hz : z ∈ e.target
    · obtain ⟨x,hx,rfl⟩ := e.surjOn hz
      have hxd : x ∈ d.source := by
        simpa [e,Sobolev.Scale.openChart,Sobolev.chart,d,Atlas.chart] using hx
      have eq : Real.sqrt (P202.VolumeData.gramMatrix (Transport.metric G) K d hd ⟨x,hxd⟩).det =
          Sobolev.rho D b x := by
        rw [WeakEmbedding.rho_eq_frame D b x hx, hD]
        unfold volumeDensity gram P202.VolumeData.gramMatrix
        simp only [d,Support.Integration.frameCoords, Transport.pairing_eq G x, Conformal.frame_coord hx]
        rfl
      have ee : e x = (d x).val := Support.AtlasComparison.extValue M b x
      simp only [Set.indicator, e.left_inv hx]
      simp only [P202.VolumeData.chartLIntegrand, ee, dite_eq_left (d x).property,
        dite_eq_left (d.map_source hxd), d.left_inv hxd]
      by_cases hsx : e x ∈ s
      · simp [← ee,hsx,hx,hz,eq]
      · simp [← ee,hsx]
    · rw [indicator_of_notMem (fun h => hz h.2)]
      unfold P202.VolumeData.chartLIntegrand
      split
      · split
        · rename_i h ht
          exact (hz (show z ∈ e.target from by
            rw [← show e (d.symm ⟨z,h⟩) = z from
              (Support.AtlasComparison.extValue M b _).trans (congrArg Subtype.val (d.right_inv ht))]
            apply e.map_source
            simpa [e,Sobolev.Scale.openChart,Sobolev.chart,d,Atlas.chart] using d.map_target ht)).elim
        · rfl
      · rfl
  · let F : CompactlySupportedContinuousMap M ℝ := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
    exact (Support.Integration.volumeComparison M G _ (Transport.pairing_eq G) P F).symm.trans
      (he F).symm

section Kernel
variable {μ : Heat.Volume g₀} {K : ScalarKernel M}

lemma evolveAdd (hc : Closed M) (hn : 1 ≤ M.dim) (hk : Fundamental μ K)
    {s : ℝ} (hs : 0 < s) {f : M → ℝ} (hf : Continuous f) (t : ℝ) (ht : 0 ≤ t) (x : M) :
    evolve μ K f (t+s) x = evolve μ K (evolve μ K f s) t x := by
  obtain ⟨cf,sf,_⟩ := hk.2 f hf
  let v := fun r : ℝ => evolve μ K f (r+s)
  have cv : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ) :=
    cf.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨add_nonneg hz.1 hs.le,trivial⟩)
  have sv : Heat.ScalarSolves g₀ v := by
    intro r hr
    obtain ⟨a,b⟩ := sf (r+s) (add_pos hr hs)
    exact ⟨a,fun y => by simpa [v] using! (b y).comp r ((hasDerivAt_id' r).add_const s)⟩
  obtain ⟨cd,sd,_⟩ := hk.2 _ (Conformal.smooth_cont (sf s hs).1)
  have hm : MinimumLaw g₀ := minLaw hc (traceFormula (scalarData hc hn g₀))
  exact le_antisymm (scalarCompare hc hm sd sv cd cv (by simp [v,evolve]) t ht x)
    (scalarCompare hc hm sv sd cv cd (by simp [v,evolve]) t ht x)

lemma kernelAdd (hc : Closed M) (hn : 1 ≤ M.dim) (hk : Fundamental μ K)
    (sym : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : M) :
    K (t+s) x = evolve μ K (K t x) s := by
  let := hc.1
  let := Heat.Spectrum.finiteDensity hc μ.ν
  let := openPositive hc μ
  have ct : Continuous (K t x) := (hk.1 t ht).comp (continuous_const.prodMk continuous_id)
  have ca : Continuous (K (t+s) x) :=
    (hk.1 _ (add_pos ht hs)).comp (continuous_const.prodMk continuous_id)
  have cb := Conformal.smooth_cont (((hk.2 _ ct).2.1 s hs).1)
  let f := fun y => K (t+s) x y - evolve μ K (K t x) s y
  have cf : Continuous f := ca.sub cb
  have eq : (∫ y, K (t+s) x y * f y ∂μ.ν.μ) =
      ∫ y, evolve μ K (K t x) s y * f y ∂μ.ν.μ := by
    rw [← ((hk.2 f cf).2.2 _ (add_pos ht hs) x).2, evolveAdd hc hn hk hs cf t ht.le x]
    simp only [evolve,ite_eq_right ht.ne',ite_eq_right hs.ne', ← integral_const_mul, ← integral_mul_const]
    have ci : Continuous (Function.uncurry (fun z y => K t x z * (K s z y * f y))) :=
      (ct.comp continuous_fst).mul ((hk.1 s hs).mul (cf.comp continuous_snd))
    rw [integral_integral_swap
      (ci.integrable_of_hasCompactSupport (μ := μ.ν.μ.prod μ.ν.μ) (HasCompactSupport.of_compactSpace _))]
    congr 1
    funext y
    congr 1
    funext z
    rw [sym s hs z y]
    ring
  funext y
  by_contra h
  have hp := integral_pos_of_integrable_nonneg_nonzero (μ := μ.ν.μ) (x := y) (cf.mul cf)
    ((cf.mul cf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun z => mul_self_nonneg _) (mul_self_ne_zero.mpr (sub_ne_zero.mpr h))
  have hz : (∫ z, f z * f z ∂μ.ν.μ) = 0 := by
    simp only [show ∀ z, f z * f z = K (t+s) x z * f z - evolve μ K (K t x) s z * f z from
      fun z => sub_mul _ _ _]
    erw [integral_sub ((ca.mul cf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((cb.mul cf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), eq, sub_self]
  exact hp.ne' hz

lemma uniformHeat [ConnectedSpace M] (hc : Closed M) (hn : 1 ≤ M.dim)
    (hk : Fundamental μ K) (sym : ∀ t, 0 < t → ∀ x y, K t x y = K t y x) :
    ∃ T d : ℝ, 0 < T ∧ 0 < d ∧ ∀ t, T ≤ t → ∀ x y, d ≤ K t x y := by
  let := hc.1
  let := Heat.Spectrum.finiteDensity hc μ.ν
  let := openPositive hc μ
  have mass := ((scalarTheorem hc hn g₀ μ).2 K hk).1.1
  have ct (t) (ht : 0 < t) (x : M) : Continuous (K t x) :=
    (hk.1 t ht).comp (continuous_const.prodMk continuous_id)
  have chain {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {x y z : M}
      (h : 0 < K t x z) (h' : 0 < K s y z) : 0 < K (t+s) x y := by
    rw [kernelAdd hc hn hk sym ht hs, evolve, ite_eq_right hs.ne']
    have cf := (ct s hs y).mul (ct t ht x)
    exact integral_pos_of_integrable_nonneg_nonzero (x := z) cf
      (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun w => mul_nonneg ((mass s hs y).1 w) ((mass t ht x).1 w)) (mul_pos h' h).ne'
  have diag (t) (ht : 0 < t) (x : M) : 0 < K t x x := by
    have hp := half_pos ht
    obtain ⟨z,hz⟩ : ∃ z, 0 < K (t/2) x z := by
      by_contra! hh
      have he : K (t/2) x = fun _ => 0 := funext fun z =>
        le_antisymm (hh z) ((mass _ hp x).1 z)
      have h := (mass _ hp x).2.1
      simp [he] at h
    simpa using chain hp hp hz hz
  let U := fun t : Ioi (0:ℝ) => {z : M × M | 0 < K t z.1 z.2}
  have mono : Monotone U := by
    intro s t h z hz
    rcases h.eq_or_lt with rfl|h
    · exact hz
    have ht : 0 < t.val - s.val := sub_pos.mpr h
    have hh := chain s.property ht (x := z.1) (z := z.2) hz (diag _ ht z.2)
    rwa [add_sub_cancel] at hh
  have cover : (univ : Set (M × M)) ⊆ ⋃ t, U t := by
    rintro ⟨x,y⟩ _
    let V := {z : M | ∃ t : ℝ, 0 < t ∧ 0 < K t x z}
    have hop : IsOpen V := by
      apply isOpen_iff_mem_nhds.mpr
      rintro z ⟨t,ht,hz⟩
      filter_upwards [(isOpen_lt continuous_const (ct t ht x)).mem_nhds hz] with w hw
      exact ⟨t,ht,hw⟩
    have hcl : IsClosed V := by
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      filter_upwards [(isOpen_lt continuous_const (ct 1 one_pos z)).mem_nhds
        (diag 1 one_pos z)] with w hw
      rintro ⟨t,ht,hw'⟩
      exact hz ⟨t+1,by linarith,chain ht one_pos hw' hw⟩
    have all := IsClopen.eq_univ (s := V) ⟨hcl,hop⟩ ⟨x,1,one_pos,diag 1 one_pos x⟩
    obtain ⟨t,ht,hy⟩ := show y ∈ V from all.symm ▸ mem_univ y
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,hy⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_directed_cover U
    (fun t => isOpen_lt continuous_const (hk.1 t t.property)) cover mono.directed_le
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hk.1 T T.property).continuousOn
  let d := K T z.1 z.2
  have low (x y : M) : d ≤ K T x y := hz (a := (x,y)) trivial
  refine ⟨T,d,T.property,hT (mem_univ z),?_⟩
  intro t ht x y
  rcases ht.eq_or_lt with rfl|hlt
  · exact low x y
  have hs := sub_pos.mpr hlt
  conv_rhs => rw [← add_sub_cancel T.val t, kernelAdd hc hn hk sym T.property hs]
  exact scalarCompare hc (minLaw hc (traceFormula (scalarData hc hn g₀)))
    (hk.2 _ (ct T T.property x)).2.1 (constantSolves _ d)
    (hk.2 _ (ct T T.property x)).1 continuousOn_const (by simpa [evolve] using low x)
    _ hs.le y

lemma heatCompare (hc : Closed M) (hn : 1 ≤ M.dim) (hk : Fundamental μ K)
    (b : ℝ) {v : M → ℝ} (hv : ScalarOn M univ v)
    (hf : ∀ x, laplacian g₀ v x ≤ b * v x) (t : ℝ) (ht : 0 ≤ t) (x : M) :
    evolve μ K v t x ≤ Real.exp (b*t) * v x := by
  obtain ⟨cf,sf,_⟩ := hk.2 v (Conformal.smooth_cont hv)
  apply sub_nonneg.mp
  refine minimumPrinciple (w := fun s y => Real.exp (b*s) * v y - evolve μ K v s y)
    hc 0 (((continuous_const.mul continuous_fst).rexp.mul
      ((Conformal.smooth_cont hv).comp continuous_snd)).continuousOn.sub cf)
      (by simp [evolve]) ?_ t ht x
  intro s hs y _ hm
  have law : MinimumLaw g₀ := minLaw hc (traceFormula (scalarData hc hn g₀))
  have hl := law (fun z => Real.exp (b*s) * v z) _ (contMDiffOn_const.mul hv)
    (sf s hs).1 y hm
  rw [MetricVariation.laplacian_scale] at hl
  refine ⟨_, ((((hasDerivAt_id' s).const_mul b).exp).mul_const (v y)).sub
    ((sf s hs).2 y), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hf y) (Real.exp_pos (b*s)).le]

lemma totalSource (hc : Closed M) (P : ChartPartition M) (G : RiemannianMetric M)
    (C : ℝ) {v : M → ℝ} (hv : ScalarOn M univ v) :
    integral P G (fun x => -a M.dim * laplacian G v x + C * v x) =
      C * integral P G v := by
  have hg := Conformal.grad_smooth G hv
  have hl : Continuous (laplacian G v) := Conformal.smooth_cont (Conformal.div_smooth G hg)
  let := hc.1
  have hz : integral P G (laplacian G v) = 0 := divergenceZero hc P G hg
  rw [integralLinear hc P G _ _ hl (Conformal.smooth_cont hv),hz,mul_zero,zero_add]

lemma heatWindow (hc : Closed M) (hn : 1 ≤ M.dim) (hk : Fundamental μ K)
    (sym : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
    {T d A C : ℝ} (ht : 0 < T) (hd : 0 < d) (ha : 0 < A) (hc' : 0 < C)
    (low : ∀ t, A*T ≤ t → ∀ x y, d ≤ K t x y) (x y : M) :
    T * Real.exp (-C * (T*2)) * d ≤
      ∫ s in Icc (1:ℝ) 2, T * Real.exp (-C * (T*s)) * K (A * (T*s)) x y := by
  have ck : ContinuousOn (fun s => K (A * (T*s)) x y) (Icc (1:ℝ) 2) := by
    let b := A*T/2
    have hb : 0 < b := by unfold b; positivity
    have ct : Continuous (K b x) := (hk.1 b hb).comp (continuous_const.prodMk continuous_id)
    have co := (hk.2 _ ct).1
    have hp (s) (hs : s ∈ Icc (1:ℝ) 2) : 0 < A*(T*s)-b := by
      unfold b
      nlinarith [mul_le_mul_of_nonneg_left hs.1 (mul_pos ha ht).le]
    refine (co.comp (f := fun s => (A*(T*s)-b,y)) (by fun_prop)
      (fun s hs => ⟨(hp s hs).le,trivial⟩)).congr ?_
    intro s hs
    change K _ x y = evolve μ K (K b x) _ y
    rw [← kernelAdd hc hn hk sym hb (hp s hs), add_sub_cancel]
  have cf : ContinuousOn (fun s : ℝ => T * Real.exp (-C * (T*s)) * K (A*(T*s)) x y)
      (Icc (1:ℝ) 2) := ContinuousOn.mul (by fun_prop) ck
  have h := setIntegral_mono_on (integrableOn_const (μ := MeasureTheory.volume)
      (C := T * Real.exp (-C*(T*2)) * d) isCompact_Icc.measure_lt_top.ne)
    (cf.integrableOn_compact isCompact_Icc) measurableSet_Icc (by
      intro s hs
      have e := mul_le_mul_of_nonneg_left hs.2 ht.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left e (neg_nonpos.mpr hc'.le))) ht.le)
        (low _ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le hs.1) ha.le) x y)
        hd.le (by positivity))
  norm_num [setIntegral_const,Real.volume_Icc] at h
  simpa only [neg_mul] using h

lemma heatTaylor (hc : Closed M) (hn : 1 ≤ M.dim) (hk : Fundamental μ K)
    {v : M → ℝ} (hv : ScalarOn M univ v) :
    ∃ B : ℝ, ∀ t, 0 ≤ t → ∀ x,
      evolve μ K v t x ≤ v x + t * laplacian g₀ v x + B*t^2 := by
  let := hc.1
  let L := laplacian g₀ v
  have hl : ScalarOn M univ L := Conformal.div_smooth _ (Conformal.grad_smooth g₀ hv)
  have hll : Continuous (laplacian g₀ L) :=
    Conformal.smooth_cont (Conformal.div_smooth _ (Conformal.grad_smooth g₀ hl))
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hll.continuousOn
  have hb (y : M) : laplacian g₀ L y ≤ 2*B := by
    have he := hB y (mem_univ y)
    rw [Real.norm_eq_abs] at he
    linarith [abs_nonneg (laplacian g₀ L y),le_abs_self (laplacian g₀ L y)]
  obtain ⟨cv,sv,_⟩ := hk.2 _ (Conformal.smooth_cont hv)
  let W := fun s y => v y - (-s * L y) - (-(B*s^2))
  have cw : Continuous (Function.uncurry W) := by
    have c := Conformal.smooth_cont hv
    have d := Conformal.smooth_cont hl
    unfold W Function.uncurry
    fun_prop
  refine ⟨B,fun t ht x => ?_⟩
  rw [show v x + t * laplacian g₀ v x + B*t^2 = W t x by unfold W L; ring]
  apply sub_nonneg.mp
  refine minimumPrinciple (w := fun s y => W s y - evolve μ K v s y) hc 0
    (cw.continuousOn.sub cv) (by simp [W,evolve]) ?_ t ht x
  intro s hs y _ hm
  have tr : TraceFormula g₀ := traceFormula (scalarData hc hn g₀)
  have h1 : ScalarOn M univ (fun z => -s * L z) := contMDiffOn_const.mul hl
  have hw : ScalarOn M univ (W s) := (hv.sub h1).sub contMDiffOn_const
  have hmin := minLaw hc tr _ _ hw (sv s hs).1 y hm
  have eq : laplacian g₀ (W s) y = L y + s * laplacian g₀ L y := by
    have hz : laplacian g₀ (fun _ => -(B*s^2)) y = 0 :=
      ((constantSolves g₀ (-(B*s^2)) 1 one_pos).2 y).unique (hasDerivAt_const _ _)
    rw [tr _ hw]
    unfold W
    rw [traceSub hc g₀ (hv.sub h1) contMDiffOn_const,
      traceSub hc g₀ hv h1, ← tr _ hv, ← tr _ h1,
      ← tr (fun _ => -(B*s^2)) contMDiffOn_const, hz,MetricVariation.laplacian_scale]
    unfold L
    ring
  rw [eq] at hmin
  refine ⟨_, (((hasDerivAt_const s (v y)).sub ((hasDerivAt_id' s).neg.mul_const (L y))).sub
    (((hasDerivAt_id' s).pow 2).const_mul B).neg).sub ((sv s hs).2 y),?_⟩
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left (hb y) hs.le]

lemma heatLinear (hk : Fundamental μ K) {v w : M → ℝ} (hv : Continuous v)
    (hw : Continuous w) (a b : ℝ) {t : ℝ} (ht : 0 < t) (x : M) :
    evolve μ K (fun y => a*v y + b*w y) t x =
      a * evolve μ K v t x + b * evolve μ K w t x := by
  have hi := ((hk.2 v hv).2.2 t ht x).1
  have hj := ((hk.2 w hw).2.2 t ht x).1
  simp only [evolve,ite_eq_right ht.ne',← integral_const_mul]
  rw [← integral_add (hi.const_mul a) (hj.const_mul b)]
  congr 1
  funext y
  ring

lemma heatLapBound (hc : Closed M) (hn : 1 ≤ M.dim) (hk : Fundamental μ K)
    {v : M → ℝ} (hv : ScalarOn M univ v) {t : ℝ} (ht : 0 < t) (x : M) :
    laplacian g₀ (evolve μ K v t) x ≤ evolve μ K (laplacian g₀ v) t x := by
  obtain ⟨B,hB⟩ := heatTaylor hc hn hk hv
  have cv := Conformal.smooth_cont hv
  have cl : Continuous (laplacian g₀ v) :=
    Conformal.smooth_cont (Conformal.div_smooth _ (Conformal.grad_smooth g₀ hv))
  have hd := (((hk.2 v cv).2.1 t ht).2 x).tendsto_slope_zero_right
  have he : Tendsto (fun s : ℝ => evolve μ K (laplacian g₀ v) t x + B*s)
      (𝓝[>] 0) (𝓝 (evolve μ K (laplacian g₀ v) t x)) := by
    simpa [Pi.add_def,Pi.mul_def] using! (continuousAt_const (y := evolve μ K (laplacian g₀ v) t x) |>.add
      (continuousAt_const (y := B) |>.mul (continuousAt_id (x := (0:ℝ))))).continuousWithinAt
        (s := Ioi 0) |>.tendsto
  apply le_of_tendsto_of_tendsto hd he
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [smul_eq_mul, inv_mul_le_iff₀ hs,evolveAdd hc hn hk hs cv t ht.le]
  let F := fun y => 1*v y + s * laplacian g₀ v y
  have cf : Continuous F := (continuous_const.mul cv).add (continuous_const.mul cl)
  have cc : Continuous (fun y => 1 * F y + 1 * (B*s^2)) :=
    (continuous_const.mul cf).add continuous_const
  have cs := Conformal.smooth_cont ((hk.2 v cv).2.1 s hs).1
  have law : MinimumLaw g₀ := minLaw hc (traceFormula (scalarData hc hn g₀))
  have hh := scalarCompare hc law (hk.2 _ cc).2.1 (hk.2 _ cs).2.1
    (hk.2 _ cc).1 (hk.2 _ cs).1 (by simpa [evolve,F] using hB s hs.le) t ht.le x
  rw [heatLinear hk cf (w := fun _ => B*s^2) continuous_const 1 1 ht,
    ((scalarTheorem hc hn g₀ μ).2 K hk).1.2.1 t ht.le] at hh
  unfold F at hh
  rw [heatLinear hk cv cl 1 s ht] at hh
  linarith

lemma windowCont (hk : Fundamental μ K) {T A : ℝ} (ht : 0 < T) (ha : 0 < A)
    {f : M → ℝ} (hf : Continuous f) (x : M) :
    ContinuousOn (fun s => evolve μ K f (A*(T*s)) x) (Icc (1:ℝ) 2) :=
  (hk.2 _ hf).1.comp (f := fun s => (A*(T*s),x)) (by fun_prop)
    (fun s hs => ⟨mul_nonneg ha.le (mul_nonneg ht.le (zero_le_one.trans hs.1)),trivial⟩)

lemma weightedWindow (hc : Closed M) (hn : 1 ≤ M.dim) (hk : Fundamental μ K)
    {T A C : ℝ} (ht : 0 < T) (ha : 0 < A) {v : M → ℝ} (hv : ScalarOn M univ v)
    (x : M) :
    let f := fun y => -A * laplacian g₀ v y + C * v y
    (∫ s in Icc (1:ℝ) 2, T * Real.exp (-C*(T*s)) * evolve μ K f (A*(T*s)) x) ≤
      Real.exp (-C*T) * evolve μ K v (A*T) x -
      Real.exp (-C*(T*2)) * evolve μ K v (A*(T*2)) x := by
  intro f
  have cv := Conformal.smooth_cont hv
  have cl : Continuous (laplacian g₀ v) :=
    Conformal.smooth_cont (Conformal.div_smooth _ (Conformal.grad_smooth g₀ hv))
  have cf : Continuous f := (continuous_const.mul cl).add (continuous_const.mul cv)
  let H := fun s => -(Real.exp (-C*(T*s)) * evolve μ K v (A*(T*s)) x)
  let D := fun s => -(Real.exp (-C*(T*s)) * (-C*(T*1)) * evolve μ K v (A*(T*s)) x +
    Real.exp (-C*(T*s)) * (laplacian g₀ (evolve μ K v (A*(T*s))) x * (A*(T*1))))
  have ch : ContinuousOn H (Icc (1:ℝ) 2) :=
    (ContinuousOn.mul (by fun_prop) (windowCont hk ht ha cv x)).neg
  have cφ : ContinuousOn (fun s => T * Real.exp (-C*(T*s)) * evolve μ K f (A*(T*s)) x)
      (Icc (1:ℝ) 2) := ContinuousOn.mul (by fun_prop) (windowCont hk ht ha cf x)
  have hpos (s) (hs : s ∈ Ioo (1:ℝ) 2) : 0 < A*(T*s) :=
    mul_pos ha (mul_pos ht (zero_lt_one.trans hs.1))
  have hder (s) (hs : s ∈ Ioo (1:ℝ) 2) : HasDerivWithinAt H (D s) (Ioi s) s := by
    have du := ((hk.2 v cv).2.1 _ (hpos s hs)).2 x
    exact (((((hasDerivAt_id' s).const_mul T).const_mul (-C)).exp.mul
      (du.comp s (((hasDerivAt_id' s).const_mul T).const_mul A))).neg).hasDerivWithinAt
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (by norm_num : (1:ℝ) ≤ 2)
    ch hder (cφ.integrableOn_compact isCompact_Icc) (by
      intro s hs
      unfold f D
      rw [heatLinear hk cl cv (-A) C (hpos s hs)]
      linarith only [mul_le_mul_of_nonneg_left (heatLapBound hc hn hk hv (hpos s hs) x)
        (mul_nonneg (mul_nonneg ht.le ha.le) (Real.exp_pos (-C*(T*s))).le)])
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc] at h
  simpa only [H,mul_one,neg_sub_neg] using h
theorem inverseBound : Specs.IndexGeometry.GEO12.Yamabe.inverseBound := by
  intro M _ hc hn P G C hC
  let := hc.1
  have h1 : 1 ≤ M.dim := by omega
  obtain ⟨μ,he⟩ := volumeRep hc P G
  let := Heat.Spectrum.finiteDensity hc μ.ν
  obtain ⟨K,hw,sym⟩ := weakExistence hc h1 μ
  have hk := weakFundamental hc (minLaw hc (traceFormula (scalarData hc h1 G))) hw
  obtain ⟨S,d,hs,hd,low⟩ := uniformHeat hc h1 hk sym
  let A := a M.dim
  have ha : 0 < A := div_pos (mul_pos (by norm_num) (by linarith [dimPos hn])) (dimPos hn)
  let T := S/A
  have ht : 0 < T := div_pos hs ha
  have eq : A*T = S := mul_div_cancel₀ _ ha.ne'
  let k := T * Real.exp (-C*(T*2)) * d
  refine ⟨μ,K,T,k,hk,ht,by unfold k; positivity,
    heatWindow hc h1 hk sym ht hd ha hC (by rw [eq]; exact low),?_⟩
  intro v hv f hf x W
  have bound (y : M) : laplacian G v y ≤ C/A * v y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    have h : 0 ≤ -A * laplacian G v y + C * v y := hf y
    linarith
  have cv := Conformal.smooth_cont hv
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty cv.continuousOn
  have hvp (y : M) : 0 ≤ v y := by
    apply le_trans _ (hz (mem_univ y))
    exact nonneg_of_mul_nonneg_right ((lapMin hc h1 G hv z hz).trans (bound z)) (div_pos hC ha)
  have cl : Continuous (laplacian G v) :=
    Conformal.smooth_cont (Conformal.div_smooth _ (Conformal.grad_smooth G hv))
  have cf : Continuous f := (continuous_const.mul cl).add (continuous_const.mul cv)
  constructor
  · have cw : ContinuousOn (fun s => T * Real.exp (-C*(T*s)) * evolve μ K f (A*(T*s)) x)
        (Icc (1:ℝ) 2) := ContinuousOn.mul (by fun_prop) (windowCont hk ht ha cf x)
    have h := setIntegral_mono_on (integrableOn_const (μ := MeasureTheory.volume)
        (C := k * integral P G f) isCompact_Icc.measure_lt_top.ne)
      (cw.integrableOn_compact isCompact_Icc) measurableSet_Icc (by
        intro s hs'
        have ht' : S ≤ A*(T*s) := eq ▸ mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right ht.le hs'.1) ha.le
        have hm : d * integral P G f ≤ evolve μ K f (A*(T*s)) x := by
          rw [he _ cf, ← integral_const_mul, evolve, ite_eq_right (hs.trans_le ht').ne']
          exact integral_mono ((continuous_const.mul cf).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) ((hk.2 f cf).2.2 _ (hs.trans_le ht') x).1
            (fun y => mul_le_mul_of_nonneg_right (low _ ht' x y) (hf y))
        unfold k
        rw [mul_assoc _ d]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hs'.2 ht.le)
            (neg_nonpos.mpr hC.le))) ht.le) hm (mul_nonneg hd.le (intPos P G cf hf))
              (by positivity))
    norm_num [setIntegral_const,Real.volume_Icc] at h
    simpa only [W,neg_mul] using h
  · apply (weightedWindow hc h1 hk ht ha (C := C) hv x).trans
    have hnon := ((scalarTheorem hc h1 G μ).2 K hk).1.2.2 v
      (cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (A*(T*2)) (by positivity) hvp x
    apply (sub_le_self _ (mul_nonneg (Real.exp_pos _).le hnon)).trans
    have hh := heatCompare hc h1 hk (C/A) hv bound (A*T) (mul_pos ha ht).le x
    rw [show C / A * (A * T) = C*T by field_simp] at hh
    rwa [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
end Kernel

lemma volumePositive [ConnectedSpace M] (hc : Closed M) (P : ChartPartition M)
    (G : RiemannianMetric M) : 0 < volume P G := by
  obtain ⟨μ,he⟩ := volumeRep hc P G
  let := Heat.Spectrum.finiteDensity hc μ.ν
  let := openPositive hc μ
  obtain ⟨z⟩ := (inferInstance : Nonempty M)
  unfold volume
  rw [he _ continuous_const]
  exact integral_pos_of_integrable_nonneg_nonzero (x := z) continuous_const
    (integrable_const _) (fun _ => zero_le_one) one_ne_zero

lemma massBound [CompactSpace M] (P : ChartPartition M) (G : RiemannianMetric M)
    {v : M → ℝ} (hv : Continuous v) (hp : ∀ x, 0 < v x)
    {U Q : ℝ} (hQ : 1 ≤ Q) (hu : ∀ x, v x ≤ U)
    (he : integral P G (fun x => v x ^ Q) = volume P G) :
    U ^ (1-Q) * volume P G ≤ integral P G v := by
  have cq : Continuous (fun x => v x ^ Q) := hv.rpow_const (fun x => Or.inl (hp x).ne')
  have hm : ∀ x, U ^ (1-Q) * v x ^ Q ≤ v x := by
    intro x
    apply le_trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (hp x) (hu x) (sub_nonpos.mpr hQ))
      (Real.rpow_pos_of_pos (hp x) Q).le)
    rw [← Real.rpow_add (hp x),sub_add_cancel,Real.rpow_one]
  have h := intMono P G (continuous_const.mul cq) hv hm
  obtain ⟨μ,hμ,e⟩ := measureRep P G
  rw [← he,e _ cq,e _ hv,← integral_const_mul]
  rw [e _ (continuous_const.mul cq),e _ hv] at h
  exact h

theorem positiveBound : Specs.IndexGeometry.GEO12.Yamabe.positiveBound := by
  intro M _ P I g₀ g u h hu S hS m U
  obtain ⟨hc,hn,h0,_,hsub,_⟩ := id h
  let := hc.1
  have hV := volumePositive hc P g₀
  have hm : m ≤ 0 := min_le_left _ _
  have hb := curvatureBounds M P I g₀ g u h hu
  have hr : m ≤ r P g₀ := by
    rw [← atZero hu h0]
    exact (hb 0 h0).1
  have hc' : 0 ≤ c M.dim := div_nonneg (dimPos hn).le (by norm_num)
  have hp : 1 ≤ p M.dim := (le_div_iff₀ (dimPos hn)).mpr (by linarith)
  have hq : 1 ≤ q M.dim := by unfold q; linarith
  have hU : 0 < U := Real.exp_pos _
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (Conformal.smooth_cont (Conformal.scalar_smooth g₀)).continuousOn
  let C := 1 + |scalar g₀ z| + |m| * U ^ (p M.dim - 1)
  have hC : 0 < C := by unfold C; positivity
  have cap (x : M) : scalar g₀ x + |m| * U ^ (p M.dim - 1) ≤ C := by
    unfold C
    exact add_le_add_left ((show scalar g₀ x ≤ scalar g₀ z from hz (mem_univ x)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))) _
  obtain ⟨_,_,_,k,_,_,hk,_,inv⟩ := inverseBound M hc hn P g₀ C hC
  refine ⟨C,k,hC,hk,cap,by positivity,?_⟩
  intro t ht htS x
  have up (y : M) : u t y ≤ U := ((hb t ht).2.2 y).2.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htS (mul_nonneg hc' (sub_nonneg.mpr hr))))
  have pos (y : M) := (hu.2.2 t ht y).1
  have hs := slice hu ht
  refine ⟨up x,?_,?_⟩
  · rw [mul_assoc (k*C)]
    exact mul_le_mul_of_nonneg_left (massBound P g₀ (Conformal.smooth_cont hs) pos hq up
      ((conservation M P I g₀ g h t ht).2 u hu)) (mul_pos hk hC).le
  · have hsour (y : M) : 0 ≤ -a M.dim * laplacian g₀ (u t) y + C * u t y := by
      have he := Conformal.curvature M hn g₀ (g t) (u t) hs pos
        (fun w => (hu.2.2 t ht w).2) y
      rw [critical hn,q,add_sub_cancel_right] at he
      change scalar (g t) y * u t y ^ p M.dim =
        -a M.dim * laplacian g₀ (u t) y + scalar g₀ y * u t y at he
      have e : u t y ^ p M.dim = u t y ^ (p M.dim - 1) * u t y := by
        rw [Real.rpow_sub (pos y),Real.rpow_one,div_mul_cancel₀ _ (pos y).ne']
      rw [e] at he
      have hh := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (pos y).le (up y) (sub_nonneg.mpr hp)) (abs_nonneg m)
      have hl : -|m| ≤ scalar (g t) y := (neg_abs_le m).trans (((hb t ht).2.2 y).1)
      have hpos := Real.rpow_pos_of_pos (pos y) (p M.dim - 1)
      have hge := mul_le_mul_of_nonneg_right hl hpos.le
      have hle : 0 ≤ scalar (g t) y * u t y ^ (p M.dim - 1) + C - scalar g₀ y := by
        linarith [cap y]
      linarith only [he,mul_nonneg hle (pos y).le]
    have hw := inv (u t) hs hsour x
    have hres := hw.1.trans hw.2
    rw [totalSource hc P g₀ C hs, ← mul_assoc] at hres
    exact hres

end IndexGeometry.GEO12.Yamabe

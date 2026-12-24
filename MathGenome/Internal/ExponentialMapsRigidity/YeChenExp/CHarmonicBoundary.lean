import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHarmonicBoundary
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MeasureLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.GreenIntegral
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Geometry.Manifold.SmoothApprox
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory D12Complex Metric
open scoped Topology ENNReal ContDiff Laplacian

namespace YeChenExp

open Specs.YeChenExp.CHarmonicBoundary (angularProbability harmonicMeasureAtZero_type)

abbrev riemannCircleMeasure : Specs.YeChenExp.CHarmonicBoundary.riemannCircleMeasure_type :=
  Specs.YeChenExp.CHarmonicBoundary.riemannCircleMeasure

private abbrev angles := Ioc (0 : ℝ) (2 * Real.pi)

private def angleFinite : FiniteMeasure ℝ :=
  ⟨volume.restrict angles, inferInstance⟩

private theorem angleFinite_ne_zero : angleFinite ≠ 0 := by
  intro h
  have h' := congrArg (fun μ : FiniteMeasure ℝ => (μ : Measure ℝ) univ) h
  change volume.restrict angles univ = 0 at h'
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at h'
  exact (not_le_of_gt (by positivity : 0 < 2 * Real.pi)) h'

private theorem angular_integral (f : ℝ → ℝ) :
    (∫ θ, f θ ∂(angularProbability : Measure ℝ)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  change (∫ θ, f θ ∂(angleFinite.normalize : Measure ℝ)) = _
  rw [← angleFinite.average_eq_integral_normalize angleFinite_ne_zero,
    intervalIntegral.integral_of_le (by positivity)]
  simp [average, angleFinite, Real.volume_Ioc, ENNReal.toReal_inv, Real.pi_nonneg]

private theorem circle_mem_disk {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    circleMap (0 : ℂ) r θ ∈ unitDisk := by
  change circleMap (0 : ℂ) r θ ∈ ball 0 1
  rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem circle_map_continuousOn {ψ : ℂ → ℂ} (hψ : HolomorphicOn unitDisk ψ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (ψ ∘ circleMap 0 r) univ :=
  (show ContinuousOn ψ unitDisk from fun z hz =>
    (hψ.2 z hz).continuousAt.continuousWithinAt).comp
    (continuous_circleMap _ _).continuousOn (fun θ _ => circle_mem_disk hr θ)

private theorem circle_test_integral {ψ : ℂ → ℂ} (hψ : HolomorphicOn unitDisk ψ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u : ℂ → ℝ} (hu : Continuous u) :
    (∫ z, u z ∂(riemannCircleMeasure ψ r : Measure ℂ)) = Real.circleAverage (u ∘ ψ) 0 r := by
  rw [riemannCircleMeasure, Specs.YeChenExp.CHarmonicBoundary.riemannCircleMeasure,
    ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable
      ((continuousOn_univ.mp (circle_map_continuousOn hψ hr)).measurable)
      hu.stronglyMeasurable, angular_integral, Real.circleAverage_def]
  rfl

private theorem circle_ae_mem {O : Set ℂ} {ψ : ℂ → ℂ}
    (hψ : HolomorphicOn unitDisk ψ) (hm : MapsTo ψ unitDisk O)
    (hO : MeasurableSet O) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ z ∂(riemannCircleMeasure ψ r : Measure ℂ), z ∈ O := by
  rw [riemannCircleMeasure, Specs.YeChenExp.CHarmonicBoundary.riemannCircleMeasure,
    ProbabilityMeasure.toMeasure_map,
    ae_map_iff (continuousOn_univ.mp (circle_map_continuousOn hψ hr)).measurable.aemeasurable (p := fun z => z ∈ O) hO]
  exact Eventually.of_forall (fun θ => hm (circle_mem_disk hr θ))

private theorem weakLimit_avoids_open {ι : Type*} {l : Filter ι} [l.NeBot]
    {μi : ι → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto μi l (𝓝 μ)) {G : Set ℂ} (hG : IsOpen G)
    (hzero : ∀ᶠ i in l, (μi i : Measure ℂ) G = 0) :
    (μ : Measure ℂ) G = 0 := by
  have hle := weak_limit_open_le_liminf h G hG
  exact le_antisymm (hle.trans (liminf_le_of_frequently_le' (hzero.mono fun _ h => h.le).frequently)) bot_le

private theorem circle_limit_support {ι : Type*} {l : Filter ι} [l.NeBot]
    {O : Set ℂ} {ψ φ : ℂ → ℂ} (hpair : BiholomorphicPair unitDisk O ψ φ)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝[Ioo (0 : ℝ) 1] 1))
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto (fun i => riemannCircleMeasure ψ (r i)) l (𝓝 μ)) :
    (μ : Measure ℂ).support ⊆ frontier O := by
  obtain ⟨hψ, hφ, hm, hm', hl, _⟩ := hpair
  have hrange : ∀ᶠ i in l, r i ∈ Ioo (0 : ℝ) 1 :=
    hr.eventually self_mem_nhdsWithin
  have hc := weakLimit_avoids_open hμ isClosed_closure.isOpen_compl (by
    filter_upwards [hrange] with i hi
    exact ae_iff.mp ((circle_ae_mem hψ hm hφ.1.measurableSet hi).mono
      (fun z hz => subset_closure hz))) 
  intro x hx
  have hxc : x ∈ closure O := by
    by_contra hn
    exact (ne_of_gt ((mem_probability_support μ x).mp hx _
      (isClosed_closure.isOpen_compl.mem_nhds hn))) hc
  rw [frontier, hφ.1.interior_eq]
  refine ⟨hxc, ?_⟩
  intro hxo
  have hxφ := hm' hxo
  change φ x ∈ ball 0 1 at hxφ
  rw [mem_ball, dist_zero_right] at hxφ
  obtain ⟨t, hxt, ht⟩ := exists_between hxφ
  let G := O ∩ φ ⁻¹' ball 0 t
  have hG : IsOpen G :=
    (show ContinuousOn φ O from fun z hz =>
      (hφ.2 z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage hφ.1 isOpen_ball
  have hxG : x ∈ G := ⟨hxo, by simpa [mem_ball, dist_zero_right] using hxt⟩
  have htr : ∀ᶠ i in l, t < r i :=
    (hr.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds ht)
  have hGzero := weakLimit_avoids_open hμ hG (by
    filter_upwards [hrange, htr] with i hi hit
    rw [riemannCircleMeasure, Specs.YeChenExp.CHarmonicBoundary.riemannCircleMeasure,
    ProbabilityMeasure.toMeasure_map, Measure.map_apply
      (continuousOn_univ.mp (circle_map_continuousOn hψ hi)).measurable hG.measurableSet]
    suffices (ψ ∘ circleMap 0 (r i)) ⁻¹' G = ∅ by rw [this, measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    intro θ hθ
    have hnorm := hθ.2
    change dist (φ (ψ (circleMap 0 (r i) θ))) 0 < t at hnorm
    rw [hl (circle_mem_disk hi θ), dist_zero_right, norm_circleMap_zero,
      abs_of_pos hi.1] at hnorm
    exact (not_lt_of_ge hit.le) hnorm)
  exact (ne_of_gt ((mem_probability_support μ x).mp hx _ (hG.mem_nhds hxG))) hGzero


private theorem circle_limit_test {ι : Type*} {l : Filter ι} [l.NeBot]
    {O : Set ℂ} {ψ φ : ℂ → ℂ} (hpair : BiholomorphicPair unitDisk O ψ φ)
    (hb : Bornology.IsBounded O)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝[Ioo (0 : ℝ) 1] 1))
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto (fun i => riemannCircleMeasure ψ (r i)) l (𝓝 μ))
    {u : ℂ → ℝ} (hu : ContinuousOn u (closure O)) :
    Tendsto (fun i => ∫ z, u z ∂(riemannCircleMeasure ψ (r i) : Measure ℂ)) l
      (𝓝 (∫ z, u z ∂(μ : Measure ℂ))) := by
  have : CompactSpace (closure O) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let f := BoundedContinuousFunction.mkOfCompact (⟨_, hu.domRestrict⟩ : C(closure O, ℝ))
  obtain ⟨g, _, hg⟩ := f.exists_norm_eq_domRestrict_eq_of_closed isClosed_closure
  have hgu : EqOn g u (closure O) := fun z hz => by
    exact congrArg (fun k : BoundedContinuousFunction (closure O) ℝ => k ⟨z, hz⟩) hg
  have hae : ∀ᵐ z ∂(μ : Measure ℂ), z ∈ closure O :=
    (ae_iff.mpr Measure.measure_compl_support :
      ∀ᵐ z ∂(μ : Measure ℂ), z ∈ (μ : Measure ℂ).support).mono (fun _ hz =>
      frontier_subset_closure (circle_limit_support hpair hr hμ hz))
  rw [integral_congr_ae (hae.mono (fun z hz => (hgu hz).symm))]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g).congr' ?_
  filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
  exact integral_congr_ae ((circle_ae_mem hpair.1 hpair.2.2.1 hpair.2.1.1.measurableSet hi).mono
    (fun z hz => hgu (subset_closure hz)))

private theorem circle_test_integral_on_closure {O : Set ℂ} {ψ φ : ℂ → ℂ}
    (hpair : BiholomorphicPair unitDisk O ψ φ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {u : ℂ → ℝ} (hu : ContinuousOn u (closure O)) :
    (∫ z, u z ∂(riemannCircleMeasure ψ r : Measure ℂ)) = Real.circleAverage (u ∘ ψ) 0 r := by
  obtain ⟨g, hg⟩ := (⟨_, hu.domRestrict⟩ : C(closure O, ℝ)).exists_restrict_eq isClosed_closure
  have eq : EqOn g u (closure O) := fun z hz => congrArg (fun k : C(closure O, ℝ) => k ⟨z, hz⟩) hg
  rw [integral_congr_ae ((circle_ae_mem hpair.1 hpair.2.2.1 hpair.2.1.1.measurableSet hr).mono
    (fun z hz => (eq (subset_closure hz)).symm)), circle_test_integral hpair.1 hr g.continuous]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hz' : z ∈ unitDisk := mem_ball.mpr (by
    rw [mem_sphere, abs_of_pos hr.1] at hz
    exact hz.trans_lt hr.2)
  exact eq (subset_closure (hpair.2.2.1 hz'))

private theorem circle_limit_representation {ι : Type*} {l : Filter ι} [l.NeBot]
    {O : Set ℂ} {ψ φ : ℂ → ℂ} (hpair : BiholomorphicPair unitDisk O ψ φ)
    (hb : Bornology.IsBounded O) (hψ0 : ψ 0 = 0)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝[Ioo (0 : ℝ) 1] 1))
    {μ : ProbabilityMeasure ℂ} (hμ : Tendsto (fun i => riemannCircleMeasure ψ (r i)) l (𝓝 μ))
    {u : ℂ → ℝ} (hu : ContinuousOn u (closure O)) (hh : HarmonicOn O u) :
    (∫ z, u z ∂(μ : Measure ℂ)) = u 0 := by
  have hlim := circle_limit_test hpair hb hr hμ hu
  have hconst : (fun i => ∫ z, u z ∂(riemannCircleMeasure ψ (r i) : Measure ℂ)) =ᶠ[l]
      (fun _ => u 0) := by
    filter_upwards [hr.eventually self_mem_nhdsWithin] with i hi
    rw [circle_test_integral_on_closure hpair hi hu]
    have hclosed : closedBall (0 : ℂ) (r i) ⊆ unitDisk := by
      intro z hz
      exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hi.2)
    rw [harmonic_mean_value unitDisk (u ∘ ψ)
      (harmonic_pullback O unitDisk u ψ hh hpair.1 hpair.2.2.1) 0 (r i) hi.1 hclosed]
    exact congrArg u hψ0
  exact tendsto_nhds_unique (hlim.congr' hconst) tendsto_const_nhds

private def circleMeasureOnClosure {O : Set ℂ} {ψ : ℂ → ℂ} (h0 : (0 : ℂ) ∈ O)
    (hm : MapsTo ψ unitDisk O) (r : ℝ) : ProbabilityMeasure (closure O) :=
  if hr : r ∈ Ioo (0 : ℝ) 1 then
    angularProbability.map (fun θ => ⟨ψ (circleMap 0 r θ), subset_closure (hm (circle_mem_disk hr θ))⟩)
  else
    ⟨Measure.dirac ⟨0, subset_closure h0⟩, inferInstance⟩

private theorem map_circleMeasureOnClosure {O : Set ℂ} {ψ : ℂ → ℂ}
    (h0 : (0 : ℂ) ∈ O) (hψ : HolomorphicOn unitDisk ψ) (hm : MapsTo ψ unitDisk O)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (circleMeasureOnClosure h0 hm r).map (Subtype.val : closure O → ℂ) =
      riemannCircleMeasure ψ r := by
  have he : circleMeasureOnClosure h0 hm r = angularProbability.map
      (fun θ => (⟨ψ (circleMap 0 r θ), subset_closure (hm (circle_mem_disk hr θ))⟩ : closure O)) := by
    unfold circleMeasureOnClosure
    exact dite_eq_left hr
  rw [he]
  apply Subtype.ext
  apply Measure.map_map measurable_subtype_coe
  exact ((continuousOn_univ.mp (circle_map_continuousOn hψ hr)).subtype_mk _).measurable

/-- A weak cluster measure of the inner circle measures, supported on the
boundary and representing all harmonic functions continuous on the closure. -/
theorem exists_circle_limit_harmonic_representation
    {O : Set ℂ} {ψ φ : ℂ → ℂ} (h0 : (0 : ℂ) ∈ O)
    (hb : Bornology.IsBounded O) (hpair : BiholomorphicPair unitDisk O ψ φ) (hψ0 : ψ 0 = 0) :
    ∃ (F : Ultrafilter ℝ) (μ : ProbabilityMeasure ℂ),
      (F : Filter ℝ) ≤ 𝓝[Ioo (0 : ℝ) 1] 1 ∧
      Tendsto (riemannCircleMeasure ψ) F.toFilter (𝓝 μ) ∧
      (μ : Measure ℂ).support ⊆ frontier O ∧
      ∀ u : ℂ → ℝ, ContinuousOn u (closure O) → HarmonicOn O u →
        (∫ z, u z ∂(μ : Measure ℂ)) = u 0 := by
  have : CompactSpace (closure O) :=
    isCompact_iff_compactSpace.mp (isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨F, hF⟩ := exists_ultrafilter_le (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ))
  obtain ⟨ν, hν, _⟩ := weak_ultralimit_existsUnique F (circleMeasureOnClosure h0 hpair.2.2.1)
  let μ := ν.map (Subtype.val : closure O → ℂ)
  have hμ : Tendsto (riemannCircleMeasure ψ) F.toFilter (𝓝 μ) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν
      continuous_subtype_val).congr' ?_
    filter_upwards [hF self_mem_nhdsWithin] with r hr
    exact map_circleMeasureOnClosure h0 hpair.1 hpair.2.2.1 hr
  exact ⟨F, μ, hF, hμ, circle_limit_support hpair hF hμ,
    fun _ hu hh => circle_limit_representation hpair hb hψ0 hF hμ hu hh⟩


open Specs.YeChenExp.GreenIntegral
  (circularMean circleFormIntegral fluxForm divergence InteriorHoles excisedDisk InteriorCircularHoles exciseClosedDisks)
open InnerProductSpace

private theorem gradient_re (u : ℂ → ℝ) (z : ℂ) :
    (gradient u z).re = fderiv ℝ u z 1 := by
  rw [← inner_gradient_left (𝕜 := ℝ)]
  simp only [Complex.inner, Complex.conj_re, one_mul]

private theorem gradient_im (u : ℂ → ℝ) (z : ℂ) :
    (gradient u z).im = fderiv ℝ u z Complex.I := by
  rw [← inner_gradient_left (𝕜 := ℝ)]
  simp only [Complex.inner, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, zero_mul, one_mul, zero_sub, neg_neg]

private theorem gradient_smooth {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) : ContDiffOn ℝ 1 (gradient u) U := by
  have he : gradient u =
      (fun z => (fderiv ℝ u z 1 : ℂ) + (fderiv ℝ u z Complex.I : ℂ) * Complex.I) := by
    funext z
    apply Complex.ext <;> simp [gradient_re, gradient_im, Complex.mul_re, Complex.mul_im]
  have hf := hu.fderiv_of_isOpen (m := 1) hU (by norm_num)
  have h1 := hf.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hI := hf.clm_apply (contDiffOn_const (c := Complex.I))
  rw [he]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hI).mul contDiffOn_const)

private theorem divergence_gradient {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {z : ℂ} (hz : z ∈ U) :
    divergence (gradient u) z = Δ u z := by
  have hg := ((gradient_smooth hU hu) z hz).differentiableWithinAt (by norm_num)
  have hd := hg.differentiableAt (hU.mem_nhds hz)
  have hre := (Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have him := (Complex.imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have he₁ : (Complex.reCLM ∘ gradient u) = (fun z => fderiv ℝ u z 1) := funext (gradient_re u)
  have he₂ : (Complex.imCLM ∘ gradient u) = (fun z => fderiv ℝ u z Complex.I) :=
    funext (gradient_im u)
  rw [he₁] at hre
  rw [he₂] at him
  have hfd := ((hu z hz).contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)
  simp only [divergence, laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]
  have e₁ := congrArg (fun f : ℂ →L[ℝ] ℝ => f 1) hre
  have e₂ := congrArg (fun f : ℂ →L[ℝ] ℝ => f Complex.I) him
  rw [fderiv_clm_apply (hfd.differentiableAt (by norm_num)) (differentiableAt_const _)] at e₁ e₂
  simpa using congrArg₂ (· + ·) e₁.symm e₂.symm

private theorem circularMean_hasDerivAt {u : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) {t : ℝ} (ht : closedBall (0 : ℂ) (Real.exp t) ⊆ U) :
    HasDerivAt (circularMean u 0)
      ((∫ z in ball (0 : ℂ) (Real.exp t), Δ u z ∂planeArea) / (2 * Real.pi)) t := by
  have hflux := circularGradientFlux u 0 t U hU (sphere_subset_closedBall.trans ht)
    (hu.of_le (by norm_num))
  have hgreen := excisedDiskDivergence 0 0 (Real.exp t) Fin.elim0 Fin.elim0 U
    (gradient u) (Real.exp_pos t) (by simp [InteriorHoles, InteriorCircularHoles])
    hU (by simpa [excisedDisk, exciseClosedDisks,
      closure_ball _ (Real.exp_pos t).ne'] using ht) (gradient_smooth hU hu)
  simp only [excisedDisk, exciseClosedDisks, iUnion_of_empty, sdiff_empty,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hgreen
  rw [← hgreen] at hflux
  convert hflux using 2
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro z hz
  exact (divergence_gradient hU hu (ht (ball_subset_closedBall hz))).symm


private theorem integral_superlevel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {g f : X → ℝ} (hg : Measurable g) (hf : Measurable f) (a : ℝ)
    (hi : Integrable (fun x => max (a + g x) 0 * f x) μ) :
    IntegrableOn (fun s => ∫ x in {x | -g x < s}, f x ∂μ) (Iic a) ∧
    (∫ s in Iic a, ∫ x in {x | -g x < s}, f x ∂μ) =
      ∫ x, max (a + g x) 0 * f x ∂μ := by
  let K : X × ℝ → ℝ := {p | -g p.1 < p.2}.indicator (f ∘ Prod.fst)
  have hK : Measurable K := (hf.comp measurable_fst).indicator
    (measurableSet_lt (hg.comp measurable_fst).neg measurable_snd)
  have hsection (x : X) (c : ℝ) :
      (∫ s in Iic a, (Ioi (-g x)).indicator (fun _ => c) s) = max (a + g x) 0 * c := by
    rw [setIntegral_indicator measurableSet_Ioi, Iic_inter_Ioi, setIntegral_const,
      measureReal_def, Real.volume_Ioc, sub_neg_eq_add, smul_eq_mul]
    by_cases h : 0 ≤ a + g x
    · rw [max_eq_left h, ENNReal.toReal_ofReal h]
    · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.toReal_zero]
  have hnorm (x : X) : (∫ s in Iic a, ‖K (x, s)‖) = max (a + g x) 0 * ‖f x‖ := by
    convert hsection x ‖f x‖ using 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun s => by by_cases h : -g x < s <;> simp [K, h])
  have hKi : Integrable K (μ.prod (volume.restrict (Iic a))) := by
    apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall (fun x => by
        change IntegrableOn ((Ioi (-g x)).indicator (fun _ : ℝ => f x)) (Iic a)
        rw [integrableOn_indicator_iff (measurableSet_Ioi.nullMeasurableSet), inter_comm, Iic_inter_Ioi]
        exact integrableOn_const (measure_Ioc_lt_top.ne))
    · simp_rw [hnorm]
      convert hi.norm using 1
      ext x
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (a + g x) (0 : ℝ))]
  have hs (s : ℝ) : (∫ x, K (x, s) ∂μ) = ∫ x in {x | -g x < s}, f x ∂μ :=
    integral_indicator (measurableSet_lt hg.neg measurable_const)
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, ← hs] using hKi.integral_prod_right
  · simp_rw [← hs]
    rw [← integral_integral_swap (f := fun x s => K (x, s)) hKi]
    exact integral_congr_ae (Eventually.of_forall fun x => hsection x (f x))

open D12Complex.HarmonicFoundation (coordinateLaplacian_eq_laplacian
  coordinateLaplacian_comp_holomorphic)

private theorem contDiffOn_riemannMap {ψ : ℂ → ℂ} {n : ℕ∞ω}
    (hψ : HolomorphicOn unitDisk ψ) : ContDiffOn ℝ n ψ unitDisk :=
  ((show DifferentiableOn ℂ ψ unitDisk from fun z hz =>
    (hψ.2 z hz).differentiableWithinAt).contDiffOn hψ.1).restrict_scalars ℝ

private theorem conformal_radial_derivative {O U : Set ℂ} {ψ φ : ℂ → ℂ}
    (hpair : BiholomorphicPair unitDisk O ψ φ) (hU : IsOpen U) (hOU : O ⊆ U)
    {η : ℂ → ℝ} (hη : ContDiffOn ℝ 2 η U) {t : ℝ} (ht : t < 0) :
    HasDerivAt (circularMean (η ∘ ψ) 0)
      ((∫ z in ψ '' ball (0 : ℂ) (Real.exp t), Δ η z ∂planeArea) / (2 * Real.pi)) t := by
  have hψ := hpair.1
  have hm := hpair.2.2.1.mono_right hOU
  have hcomp := hη.comp (contDiffOn_riemannMap hψ) hm
  have hsub : closedBall (0 : ℂ) (Real.exp t) ⊆ unitDisk := by
    intro z hz
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (Real.exp_lt_one_iff.mpr ht))
  have hd := circularMean_hasDerivAt hψ.1 hcomp hsub
  have hsub' := ball_subset_closedBall.trans hsub
  rw [integral_image_eq_integral_abs_det_fderiv_smul planeArea isOpen_ball.measurableSet
    (fun z hz => ((hψ.2 z (hsub' hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt)
    (hpair.2.2.2.2.1.injOn.mono hsub')]
  convert hd using 2
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro z hz
  have hchain := coordinateLaplacian_comp_holomorphic U unitDisk η ψ hU hη hψ hm z (hsub' hz)
  rw [coordinateLaplacian_eq_laplacian _ _
      ((hcomp z (hsub' hz)).contDiffAt (hψ.1.mem_nhds (hsub' hz))),
    coordinateLaplacian_eq_laplacian _ _
      ((hη _ (hm (hsub' hz))).contDiffAt (hU.mem_nhds (hm (hsub' hz))))] at hchain
  rw [hchain]
  change |Jac ψ z| * Δ η (ψ z) = _
  rw [show Jac ψ z = ‖deriv ψ z‖ ^ 2 from
    D12Complex.ConformalArea.real_jacobian unitDisk ψ hψ z (hsub' hz),
    abs_of_nonneg (sq_nonneg _)]


open private planeGreen_at_pole ball_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem green_eq_on_domain {O : Set ℂ} {ψ φ : ℂ → ℂ}
    (hO : IsRiemannComponent O 0) (hc : connectedComponentIn O 0 = O)
    (hpair : BiholomorphicPair unitDisk O ψ φ) (hψ0 : ψ 0 = 0) :
    EqOn (planeGreen O 0) (fun z => -Real.log ‖φ z‖) O := by
  intro z hz
  have hzero : φ 0 = 0 := by simpa only [hψ0] using hpair.2.2.2.2.1 (mem_ball_self zero_lt_one)
  by_cases he : z = 0
  · simp [he, hzero, planeGreen_at_pole]
  · exact planeGreen_eq_riemann hO (hc.symm ▸ hpair) hψ0 (hc.symm ▸ hz) he

private theorem green_measurable {O : Set ℂ} {ψ φ : ℂ → ℂ}
    (hO : IsRiemannComponent O 0) (hc : connectedComponentIn O 0 = O)
    (hpair : BiholomorphicPair unitDisk O ψ φ) (hψ0 : ψ 0 = 0) :
    Measurable (planeGreen O 0) := by
  classical
  have hφ : ContinuousOn φ O := fun z hz => (hpair.2.1.2 z hz).continuousAt.continuousWithinAt
  have hp : Measurable (O.piecewise φ (fun _ => 0)) :=
    hφ.measurable_piecewise continuous_const.continuousOn hO.1.measurableSet
  have he : planeGreen O 0 = (fun z => -Real.log ‖O.piecewise φ (fun _ => 0) z‖) := by
    funext z
    by_cases hz : z ∈ O
    · rw [piecewise_eq_of_mem _ _ _ hz, green_eq_on_domain hO hc hpair hψ0 hz]
    · rw [piecewise_eq_of_notMem _ _ _ hz, show planeGreen O 0 z = 0 from planeGreen_zero (hc.symm ▸ hz)]
      simp
  rw [he]
  exact hp.norm.log.neg

private theorem integrable_log_disk {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => -Real.log (‖z‖ / R)) (ball 0 R) planeArea := by
  apply integrableOn_ball_of_norm_le_rpow (C := R) (α := 1)
    (by simp [Complex.finrank_real_complex]) (by simp [Complex.finrank_real_complex])
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (planeArea.ae_ne (0 : ℂ))] with z hz hz0
    rw [mem_ball, dist_zero_right] at hz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hd : 0 < ‖z‖ / R := div_pos hpos hR
    rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hd.le
      (div_le_one₀ hR |>.mpr hz.le))), Real.rpow_neg_one, ← div_eq_mul_inv]
    rw [← Real.log_inv, inv_div]
    linarith [Real.log_le_sub_one_of_pos (div_pos hR hpos)]
  · exact (measurable_norm.div_const R).log.neg.aestronglyMeasurable

private theorem planeGreen_integrable_bounded {O : Set ℂ} {ψ φ : ℂ → ℂ}
    (hO : IsRiemannComponent O 0) (hc : connectedComponentIn O 0 = O)
    (hpair : BiholomorphicPair unitDisk O ψ φ) (hψ0 : ψ 0 = 0) (hb : Bornology.IsBounded O) :
    IntegrableOn (planeGreen O 0) O planeArea := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : ℂ)
  have hR0 : 0 < R := pos_of_mem_ball (hR hO.2.1)
  have hg : IntegrableOn (fun z : ℂ => -Real.log (‖z‖ / R)) O planeArea :=
    (integrable_log_disk hR0).mono_set hR
  apply hg.mono' (green_measurable hO hc hpair hψ0).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hO.1.measurableSet,
    ae_restrict_of_ae (planeArea.ae_ne (0 : ℂ))] with z hz hz0
  rw [Real.norm_eq_abs, abs_of_pos (planeGreen_pos hO (hc.symm ▸ hz) hz0)]
  have hle := planeGreen_mono (y := z) hO (ball_riemann hR0 (hR hO.2.1)) hR
  have hdisc := planeGreen_disk (c := 0) (a := 0) (z := z) hR0 (hR hO.2.1) (hR hz)
  dsimp only at hdisc
  have hval : Specs.YeChenExp.Green.planeGreen (Specs.YeChenExp.Base.disk 0 R) 0 z =
      -Real.log (‖z‖ / R) := by
    simpa [norm_div, Complex.norm_real, abs_of_pos hR0] using hdisc
  exact hle.trans_eq hval


private theorem laplacian_continuousOn {η : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hη : ContDiffOn ℝ 2 η V) : ContinuousOn (Δ η) V := by
  have h := (gradient_smooth hV hη).continuousOn_fderiv_of_isOpen hV le_rfl
  have h1 := h.clm_apply (continuousOn_const (c := (1 : ℂ)))
  have hI := h.clm_apply (continuousOn_const (c := Complex.I))
  exact ((Complex.continuous_re.comp_continuousOn h1).add
    (Complex.continuous_im.comp_continuousOn hI)).congr
      (fun _ hz => (divergence_gradient hV hη hz).symm)

private theorem circularMean_tendsto_atBot {u : ℂ → ℝ} (hu : ContinuousAt u 0)
    (hU : ContinuousOn u unitDisk) :
    Tendsto (circularMean u 0) atBot (𝓝 (u 0)) := by
  have hlim (θ : ℝ) : Tendsto (fun t => circleMap (0 : ℂ) (Real.exp t) θ) atBot (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_circleMap_zero, abs_of_pos (Real.exp_pos _)] using Real.tendsto_exp_atBot
  have hneg : ∀ᶠ t : ℝ in atBot, t < 0 := Iio_mem_atBot 0
  have h := tendsto_integral_filter_of_norm_le_const (μ := (angularProbability : Measure ℝ))
    (F := fun t θ => u (circleMap 0 (Real.exp t) θ)) (f := fun _ => u 0)
    (by
      filter_upwards [hneg] with t ht
      exact (hU.comp (continuous_circleMap _ _).continuousOn
        (fun θ _ => circle_mem_disk ⟨Real.exp_pos t, Real.exp_lt_one_iff.mpr ht⟩ θ)
        |> continuousOn_univ.mp).aestronglyMeasurable)
    (by
      have hb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < ‖u 0‖ + 1 :=
        hu.norm.tendsto.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨e, he, hes⟩ := Metric.mem_nhds_iff.mp hb
      refine ⟨‖u 0‖ + 1, ?_⟩
      filter_upwards [Real.tendsto_exp_atBot.eventually (Iio_mem_nhds he)] with t ht
      exact Eventually.of_forall (fun θ => (hes (by
        simpa [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos (Real.exp_pos t)]
          using ht)).le))
    (Eventually.of_forall (fun θ => hu.tendsto.comp (hlim θ)))
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    change (∫ θ, u (circleMap 0 (Real.exp t) θ) ∂(angularProbability : Measure ℝ)) = _
    rw [angular_integral, circularMean, div_eq_mul_inv, mul_comm])

private theorem superlevel_ae_eq_riemannImage {O : Set ℂ} {ψ φ : ℂ → ℂ}
    (hO : IsRiemannComponent O 0) (hc : connectedComponentIn O 0 = O)
    (hpair : BiholomorphicPair unitDisk O ψ φ) (hψ0 : ψ 0 = 0)
    {t : ℝ} (ht : t < 0) :
    {z | -planeGreen O 0 z < t} =ᵐ[planeArea] ψ '' ball 0 (Real.exp t) := by
  have hb : ball (0 : ℂ) (Real.exp t) ⊆ unitDisk :=
    ball_subset_ball (Real.exp_lt_one_iff.mpr ht).le
  filter_upwards [planeArea.ae_ne (0 : ℂ)] with z hz0
  apply propext
  by_cases hz : z ∈ O
  · have hp : φ z ≠ 0 := fun h => hz0 (by simpa [h, hψ0] using (hpair.2.2.2.2.2 hz).symm)
    rw [green_eq_on_domain hO hc hpair hψ0 hz, neg_neg, Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hp)]
    constructor
    · intro h
      exact ⟨φ z, by simpa [mem_ball, dist_zero_right] using h, hpair.2.2.2.2.2 hz⟩
    · rintro ⟨w, hw, rfl⟩
      rw [hpair.2.2.2.2.1 (hb hw)]
      simpa [mem_ball, dist_zero_right] using hw
  · have hg : planeGreen O 0 z = 0 := planeGreen_zero (hc.symm ▸ hz)
    rw [hg, neg_zero]
    exact iff_of_false (not_lt.mpr ht.le)
      (fun ⟨w, hw, he⟩ => hz (he ▸ hpair.2.2.1 (hb hw)))

private theorem green_test_limit {O V : Set ℂ} {ψ φ : ℂ → ℂ}
    (hO : IsRiemannComponent O 0) (hc : connectedComponentIn O 0 = O)
    (hb : Bornology.IsBounded O) (hpair : BiholomorphicPair unitDisk O ψ φ) (hψ0 : ψ 0 = 0)
    (hV : IsOpen V) (hOV : closure O ⊆ V) {η : ℂ → ℝ} (hη : ContDiffOn ℝ 2 η V) :
    IntegrableOn (fun z => planeGreen O 0 z * Δ η z) O planeArea ∧
      Tendsto (fun r => Real.circleAverage (η ∘ ψ) 0 r) (𝓝[Ioo (0 : ℝ) 1] 1)
        (𝓝 (η 0 + (2 * Real.pi)⁻¹ * ∫ z in O, planeGreen O 0 z * Δ η z ∂planeArea)) := by
  classical
  let g := planeGreen O 0
  let f := O.piecewise (Δ η) (fun _ => 0)
  let m := planeArea.restrict O
  have hgm : Measurable g := green_measurable hO hc hpair hψ0
  have hfm : Measurable f := ((laplacian_continuousOn hV hη).mono (subset_closure.trans hOV))
    |>.measurable_piecewise continuous_const.continuousOn hO.1.measurableSet
  have hfe : f =ᵐ[m] Δ η :=
    (ae_restrict_mem hO.1.measurableSet).mono (fun _ hz => piecewise_eq_of_mem _ _ _ hz)
  have hgi : Integrable g m := planeGreen_integrable_bounded hO hc hpair hψ0 hb
  have hgp : ∀ᵐ z ∂m, 0 ≤ g z := by
    filter_upwards [ae_restrict_mem hO.1.measurableSet, ae_restrict_of_ae (planeArea.ae_ne (0 : ℂ))]
      with z hz hz0
    exact (planeGreen_pos hO (hc.symm ▸ hz) hz0).le
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    ((laplacian_continuousOn hV hη).mono hOV)
  have hfi : Integrable (fun z => g z * f z) m :=
    hgi.mul_bdd hfm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hO.1.measurableSet, hfe] with z hz he
      rw [he]
      exact hB z (subset_closure hz))
  have hfi' : Integrable (fun z => g z * Δ η z) m :=
    hfi.congr (hfe.mono (fun z he => congrArg (g z * ·) he))
  refine ⟨hfi', ?_⟩
  have hmajor (t : ℝ) (ht : t ≤ 0) :
      ∀ᵐ z ∂m, ‖max (t + g z) 0 * f z‖ ≤ ‖g z * f z‖ := by
    filter_upwards [hgp] with z hz
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_right (t + g z) (0 : ℝ)), abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_right (max_le (by linarith) hz) (abs_nonneg _)
  have hmki (t : ℝ) (ht : t ≤ 0) : Integrable (fun z => max (t + g z) 0 * f z) m :=
    hfi.norm.mono ((measurable_const.add hgm).max measurable_const |>.mul hfm).aestronglyMeasurable
      (by simpa using hmajor t ht)
  have hder (s : ℝ) (hs : s < 0) :
      HasDerivAt (circularMean (η ∘ ψ) 0)
        ((∫ z in {z | -g z < s}, f z ∂m) / (2 * Real.pi)) s := by
    have hm' := conformal_radial_derivative hpair hV (subset_closure.trans hOV) hη hs
    have hset : {z | -g z < s} ⊆ O := by
      intro z hz
      by_contra hn
      have hg : g z = 0 := planeGreen_zero (hc.symm ▸ hn)
      exact (not_lt.mpr hs.le) (by simpa [hg] using hz)
    have hsmeas : MeasurableSet {z | -g z < s} := measurableSet_lt hgm.neg measurable_const
    dsimp only [m]
    rw [Measure.restrict_restrict₀ hsmeas.nullMeasurableSet,
      inter_eq_self_of_subset_left hset]
    have he : (∫ z in {z | -g z < s}, f z ∂planeArea) =
        ∫ z in ψ '' ball (0 : ℂ) (Real.exp s), Δ η z ∂planeArea := by
      have hEq : EqOn f (Δ η) {z | -g z < s} :=
        fun z hz => piecewise_eq_of_mem O (Δ η) (fun _ => 0) (hset hz)
      exact (setIntegral_congr_fun hsmeas hEq).trans
        (setIntegral_congr_set (superlevel_ae_eq_riemannImage hO hc hpair hψ0 hs))
    simpa only [he] using hm'
  have hηψ : ContinuousOn (η ∘ ψ) unitDisk :=
    hη.continuousOn.comp (contDiffOn_riemannMap (n := 0) hpair.1).continuousOn
      (hpair.2.2.1.mono_right (subset_closure.trans hOV))
  have hbot := circularMean_tendsto_atBot
    ((hηψ 0 (mem_ball_self zero_lt_one)).continuousAt (hpair.1.1.mem_nhds
      (mem_ball_self zero_lt_one))) hηψ
  have hformula (t : ℝ) (ht : t < 0) :
      circularMean (η ∘ ψ) 0 t =
        η 0 + (2 * Real.pi)⁻¹ * ∫ z, max (t + g z) 0 * f z ∂m := by
    obtain ⟨hi, he⟩ := integral_superlevel hgm hfm t (hmki t ht.le)
    have hcalc := integral_Iic_of_hasDerivAt_of_tendsto'
      (fun s hs => hder s (hs.trans_lt ht)) (hi.div_const (2 * Real.pi)) hbot
    rw [integral_div, he, Function.comp_apply, hψ0, div_eq_inv_mul] at hcalc
    linarith only [hcalc]
  let L := 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)
  have hl : Tendsto Real.log L (𝓝 0) := by
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds : L ≤ 𝓝 1)
  have hval : Tendsto (fun r : ℝ => ∫ z, max (Real.log r + g z) 0 * f z ∂m) L
      (𝓝 (∫ z, g z * Δ η z ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z * f z‖)
      (Eventually.of_forall (fun r => ((measurable_const.add hgm).max
        measurable_const |>.mul hfm).aestronglyMeasurable))
      ?_ hfi.norm ?_
    · filter_upwards [self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1) (a := 1)] with r hr
      exact hmajor (Real.log r) (Real.log_nonpos hr.1.le hr.2.le)
    · filter_upwards [hgp, hfe] with z hz he
      simpa [max_eq_left hz, he] using
        ((hl.add_const (g z)).max (tendsto_const_nhds (x := (0 : ℝ)))).mul_const (f z)
  refine (hval.const_mul _ |>.const_add _).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1) (a := 1)] with r hr
  have he := hformula (Real.log r) (Real.log_neg hr.1 hr.2)
  simpa only [circularMean, Real.exp_log hr.1, Real.circleAverage_def, smul_eq_mul,
    div_eq_inv_mul] using he.symm


private theorem integral_dist_le_of_dist_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ} {ε : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ x, dist (f x) (g x) ≤ ε) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε := by
  rw [dist_eq_norm, ← integral_sub hf hg]
  simpa [measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g x) (C := ε)
      (Eventually.of_forall
      (fun x => by simpa [dist_eq_norm] using h x)))

theorem harmonicMeasureAtZero : harmonicMeasureAtZero_type := by
  intro O ψ φ ho hs hb h0 hp hp0
  have hc := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn h0
  have hO : IsRiemannComponent O 0 :=
    isRiemannComponent_of_domain ho hs
      (fun he => NormedSpace.unbounded_univ ℂ ℂ (he ▸ hb)) h0
  obtain ⟨F, μ, hF, hμ, hsupport, hrepresent⟩ :=
    exists_circle_limit_harmonic_representation h0 hb hp hp0
  have hsmooth (V : Set ℂ) (η : ℂ → ℝ) (hV : IsOpen V) (hOV : closure O ⊆ V)
      (hη : ContDiffOn ℝ 2 η V) :=
    green_test_limit hO hc hb hp hp0 hV hOV hη
  have htest (V : Set ℂ) (η : ℂ → ℝ) (hV : IsOpen V) (hOV : closure O ⊆ V)
      (hη : ContDiffOn ℝ 2 η V) :
      (∫ z, η z ∂(μ : Measure ℂ)) =
          η 0 + (2 * Real.pi)⁻¹ * ∫ z in O, planeGreen O 0 z * Δ η z ∂planeArea ∧
      Tendsto (fun r => ∫ z, η z ∂(riemannCircleMeasure ψ r : Measure ℂ))
        (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (∫ z, η z ∂(μ : Measure ℂ))) := by
    have hcont := hη.continuousOn.mono hOV
    have hlim := (hsmooth V η hV hOV hη).2.congr' (by
      filter_upwards [self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1) (a := 1)] with r hr
      exact (circle_test_integral_on_closure hp hr hcont).symm)
    have he := tendsto_nhds_unique (circle_limit_test hp hb hF hμ hcont) (hlim.mono_left hF)
    exact ⟨he, he ▸ hlim⟩
  refine ⟨μ, ?_, hsupport, hrepresent, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨η, hη, hdist, _⟩ := f.continuous.exists_contDiff_approx 2
      continuous_const (fun _ => show 0 < ε / 3 by positivity)
    have hηb : ∃ C, ∀ z, ‖η z‖ ≤ C := by
      refine ⟨ε / 3 + ‖f‖, fun z => ?_⟩
      exact (norm_le_norm_sub_add (η z) (f z)).trans
        (add_le_add (by simpa [dist_eq_norm] using (hdist z).le) (f.norm_coe_le_norm z))
    have hηi (ν : ProbabilityMeasure ℂ) : Integrable η (ν : Measure ℂ) := by
      obtain ⟨C, hC⟩ := hηb
      exact (integrable_const C).mono' hη.continuous.aestronglyMeasurable
        (Eventually.of_forall hC)
    have hηlim := (htest univ η isOpen_univ (subset_univ _) hη.contDiffOn).2
    filter_upwards [Metric.tendsto_nhds.mp hηlim (ε / 3) (by positivity)] with r hr
    have hleft := integral_dist_le_of_dist_le (f.integrable (riemannCircleMeasure ψ r : Measure ℂ))
      (hηi (riemannCircleMeasure ψ r)) (fun z => by rw [dist_comm]; exact (hdist z).le)
    have hright := integral_dist_le_of_dist_le (hηi μ) (f.integrable (μ : Measure ℂ))
      (fun z => (hdist z).le)
    exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)
  · intro V η hV hOV hη
    have hη₂ := hη.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    exact ⟨(hsmooth V η hV hOV hη₂).1, (htest V η hV hOV hη₂).1⟩

end YeChenExp

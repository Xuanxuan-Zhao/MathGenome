import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakGradientField
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LipschitzSobolev
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LocalScalarCalculus
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakChartMeasure
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakChartTests

open Set TopologicalSpace MeasureTheory Filter
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData SmoothManifolds.BundleData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0701.WeakLaplacianSpec Geo0701.WeakGradientFieldSpec
open scoped ENNReal Topology

set_option linter.style.haveILetI false

namespace Geo0701.WeakGradientField

noncomputable section

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem chart_source (c : TangentIndex S) : (chart c).source = c.val.source := by
  simp [chart, OpenPartialHomeomorph.transHomeomorph]

private theorem mem_baseSet (c : TangentIndex S) {p : M} (hp : p ∈ (chart c).source) :
    p ∈ (tangentBundle S).baseSet c := by
  rw [(tangentRealization S).baseSet c]
  exact chart_source c ▸ hp

private theorem coord_pairing_ext (g : RiemannianMetric S) (c : TangentIndex S)
    {p : M} (hp : p ∈ (chart c).source) {v w : TangentSpace S p}
    (h : ∀ i : Fin n, pairing g p v (coordinateVector c i p) =
      pairing g p w (coordinateVector c i p)) : v = w := by
  apply P202.Geometry.LeviCivita.pairing_ext g p
  intro Z
  rw [← P202.Geometry.LeviCivita.coordinate_expansion c p (mem_baseSet c hp) (Z.val p)]
  simp only [map_sum, map_smul, h]

/-- Pull a chartwise almost-everywhere statement back through a countable chart cover. -/
private theorem ae_of_ae_charts (g : RiemannianMetric S) (U : Opens M) (P : M → Prop) :
    letI : MeasurableSpace M := borel M
    (∀ c : TangentIndex S, ∀ᵐ x ∂P201Specs.domainMeasure (chartDomain c U),
      P ((chart c).symm x)) →
    ∀ᵐ p ∂(P202.CutNullData.volume g).restrict U, P p := by
  classical
  letI : MeasurableSpace M := borel M
  letI : SecondCountableTopology M := S.topologicalManifold.secondCountable
  intro h
  let A (c : TangentIndex S) := (chart c).source ∩ (U : Set M)
  have hcover : (U : Set M) ⊆ ⋃ c, A c := by
    intro p hp
    obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, chart_source ⟨c, hc⟩ ▸ hpc, hp⟩
  obtain ⟨s, hs, hsub⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set M)).elim_countable_subcover
    A (fun c => (chart c).open_source.inter U.isOpen) hcover
  have hEq : (U : Set M) = ⋃ c ∈ s, A c :=
    hsub.antisymm (iUnion₂_subset fun _ _ => inter_subset_right)
  rw [hEq, ae_restrict_biUnion_iff A hs]
  exact fun c _ => (WeakChartMeasure.ae_chart_iff.{u} g c U P).mpr (h c)

theorem ae_unique : ae_uniqueType.{u} := by
  intro n M _ S g U f G H
  letI : MeasurableSpace M := borel M
  intro hG hH
  apply ae_of_ae_charts g U (fun p => G p = H p)
  intro c
  let Ω := chartDomain c U
  let q := (chart c).symm
  let cov (K : (p : M) → TangentSpace S p) (i : Fin n) (x : P201Specs.Space n) :=
    pairing g (q x) (K (q x)) (coordinateVector c i (q x))
  have hei (i : Fin n) : cov G i =ᵐ[P201Specs.domainMeasure Ω] cov H i :=
    (P102.U4.regular_injectivity n ℝ Ω _ _ ((hG c).2 i).2.1 ((hH c).2 i).2.1).mp
      (((hG c).2 i).2.2.symm.trans ((hH c).2 i).2.2)
  filter_upwards [ae_all_iff.mpr hei, ae_restrict_mem Ω.isOpen.measurableSet] with x he hx
  exact coord_pairing_ext g c (q.map_source hx.1) (he ·)

private theorem locallyLipschitz_coord
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M)
    (f : M → ℝ) (hf : locallyLipschitz g U f) (c : TangentIndex S) :
    LocallyLipschitzOn (chartDomain c U : Set (P201Specs.Space n)) (f ∘ (chart c).symm) := by
  intro x hx
  obtain ⟨r, hr, _, L, hL⟩ := WeakChartTests.locallyLipschitz_in_chart.{u} g U f c hf x hx
  exact ⟨L, Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), hL⟩

private theorem relCompact_continuous_memLp_top {V Ω : P201Specs.Domain n}
    {F : P201Specs.Space n → ℝ} (hF : ContinuousOn F Ω)
    (hV : P201Specs.InteriorH2.RelativelyCompactIn V Ω) :
    MemLp F ∞ (P201Specs.domainMeasure V) := by
  obtain ⟨C, hC⟩ := hV.1.exists_bound_of_continuousOn (hF.mono hV.2)
  apply memLp_top_of_bound
    ((hF.mono (subset_closure.trans hV.2)).aestronglyMeasurable V.isOpen.measurableSet) C
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

private theorem finite_domain {V Ω : P201Specs.Domain n}
    (hV : P201Specs.InteriorH2.RelativelyCompactIn V Ω) :
    IsFiniteMeasure (P201Specs.domainMeasure V) :=
  ⟨by
    rw [P201Specs.domainMeasure, Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt (hV.1.measure_lt_top (μ := volume))⟩

private theorem locallyIntegrableOn_of_memLp_top_locally {Ω : P201Specs.Domain n}
    {F : P201Specs.Space n → ℝ}
    (h : ∀ V : P201Specs.Domain n, P201Specs.InteriorH2.RelativelyCompactIn V Ω →
      MemLp F ∞ (P201Specs.domainMeasure V)) :
    LocallyIntegrableOn F Ω volume := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
  let V : P201Specs.Domain n := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
  have hV : P201Specs.InteriorH2.RelativelyCompactIn V Ω :=
    ⟨(isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans
        ((Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hsub)⟩
  letI := finite_domain hV
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)),
    (h V hV).integrable (by simp)⟩

private theorem classical_partial_locallyIntegrable {Ω : P201Specs.Domain n}
    {F : P201Specs.Space n → ℝ} (hn : 1 ≤ n) (hF : LocallyLipschitzOn (Ω : Set _) F)
    (i : Fin n) :
    LocallyIntegrableOn (fun x => fderiv ℝ F x (P201Specs.coordinate n i)) Ω volume :=
  locallyIntegrableOn_of_memLp_top_locally fun V hV =>
    (LipschitzSobolev.weakDerivatives hn Ω F hF V hV i).1

private theorem regularDistribution_classical_partial {Ω : P201Specs.Domain n}
    {F : P201Specs.Space n → ℝ} (hn : 1 ≤ n) (hF : LocallyLipschitzOn (Ω : Set _) F)
    (i : Fin n) :
    P201Specs.distributionDerivative ({i} : P201Specs.MultiIndex n)
      (P201Specs.regularDistribution Ω F) =
      P201Specs.regularDistribution Ω (fun x => fderiv ℝ F x (P201Specs.coordinate n i)) :=
  P102.U4.weakDerivative_of_locallyLipschitzOn hn Ω F (fderiv ℝ F) hF
    ((LipschitzSobolev.aeDifferentiable hn Ω F hF).mono fun _ hx => hx.hasFDerivAt) i
    (classical_partial_locallyIntegrable hn hF i)

private theorem covComponent_eq_classical_partial
    (g : RiemannianMetric S) {U : Opens M} {f : M → ℝ} {G : (p : M) → TangentSpace S p}
    (hG : isWeakGradient g U f G) (c : TangentIndex S)
    (hn : 1 ≤ n) (hF : LocallyLipschitzOn (chartDomain c U : Set _) (f ∘ (chart c).symm))
    (i : Fin n) :
    let q := (chart c).symm
    (fun x => pairing g (q x) (G (q x)) (coordinateVector c i (q x))) =ᵐ[
      P201Specs.domainMeasure (chartDomain c U)]
      fun x => fderiv ℝ (f ∘ q) x (P201Specs.coordinate n i) := by
  exact (P102.U4.regular_injectivity n ℝ (chartDomain c U) _ _
    ((hG c).2 i).2.1 (classical_partial_locallyIntegrable hn hF i)).mp
    (((hG c).2 i).2.2.symm.trans (regularDistribution_classical_partial hn hF i))

private theorem inverse_metric_continuousOn (g : RiemannianMetric S)
    (U : Opens M) (c : TangentIndex S) (i j : Fin n) :
    ContinuousOn (fun x => (metricMatrix g c ((chart c).symm x))⁻¹ i j) (chartDomain c U) := by
  intro x hx
  have ht : x ∈ (chart c).target := hx.1
  have h := P202.Geometry.ScalarCalculus.inverse_metric_smooth g c
    ⟨(chart c).symm x, mem_baseSet c ((chart c).symm.map_source ht)⟩ i j
  have hcont : ContinuousAt (fun p : M => (metricMatrix g c p)⁻¹ i j) ((chart c).symm x) := h.1
  exact (hcont.comp ((chart c).symm.continuousAt ht)).continuousWithinAt

private theorem component_memLp_top (g : RiemannianMetric S)
    (U : Opens M) (G : (p : M) → TangentSpace S p) (c : TangentIndex S)
    (V : P201Specs.Domain n) (hV : P201Specs.InteriorH2.RelativelyCompactIn V (chartDomain c U))
    (hc : ∀ j : Fin n, MemLp
      (fun x => pairing g ((chart c).symm x) (G ((chart c).symm x))
        (coordinateVector c j ((chart c).symm x))) ∞ (P201Specs.domainMeasure V))
    (i : Fin n) :
    MemLp (fun x => (((tangentBundle S).trivialization c)
      ⟨(chart c).symm x, G ((chart c).symm x)⟩).2 i) ∞ (P201Specs.domainMeasure V) := by
  let q := (chart c).symm
  let term (j : Fin n) (x : P201Specs.Space n) :=
    (metricMatrix g c (q x))⁻¹ i j * pairing g (q x) (G (q x)) (coordinateVector c j (q x))
  have hm (j : Fin n) : MemLp (term j) ∞ (P201Specs.domainMeasure V) :=
    (relCompact_continuous_memLp_top (inverse_metric_continuousOn g U c i j) hV).mul (hc j)
  have hsum := memLp_finsetSum Finset.univ (fun j _ => hm j)
  apply hsum.ae_eq
  filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
  have hxΩ : x ∈ chartDomain c U := hV.2 (subset_closure hx)
  have hq := mem_baseSet c (q.map_source hxΩ.1)
  exact (P202.Geometry.LeviCivita.coordinates_from_metric g c (q x) hq (G (q x)) i).symm

theorem component_bounds : component_boundsType.{u} := by
  intro n M _ S _ g U f G hn hf hG c V hV i
  letI := finite_domain hV
  let q := (chart c).symm
  have hF := locallyLipschitz_coord g U f hf c
  have hc (j : Fin n) : MemLp
      (fun x => pairing g (q x) (G (q x)) (coordinateVector c j (q x)))
      ∞ (P201Specs.domainMeasure V) := by
    apply (LipschitzSobolev.weakDerivatives hn _ _ hF V hV j).1.ae_eq
    exact (covComponent_eq_classical_partial g hG c hn hF j).symm.filter_mono
      (ae_mono (Measure.restrict_mono_set _ (subset_closure.trans hV.2)))
  have hm := component_memLp_top g U G c V hV hc i
  exact ⟨hm.mono_exponent le_top, hm, (hc i).mono_exponent le_top, hc i⟩

private abbrev toCoordinateSpace (n : ℕ) : Euclidean n ≃L[ℝ] P201Specs.Space n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private theorem chart_apply (c : TangentIndex S) (p : M) :
    chart c p = toCoordinateSpace n (c.val p).val := rfl

private abbrev supCoordinates (c : TangentIndex S) (f : M → ℝ) : Euclidean n → ℝ :=
  (f ∘ (chart c).symm) ∘ toCoordinateSpace n

private abbrev tangentCoordinates (c : TangentIndex S) (p : M) (hp : p ∈ c.val.source) :=
  (tangentStructure S).fiberCoordinates.equiv c.val c.property p hp

private theorem pullback_germ {E : Type*} (c : TangentIndex S)
    {p : M} (hp : p ∈ c.val.source) {F : Euclidean n → E} {f : M → E}
    (he : (fun y => F (c.val y).val) =ᶠ[𝓝 p] f) :
    F =ᶠ[𝓝 (c.val p).val] (f ∘ (chart c).symm) ∘ toCoordinateSpace n := by
  have hpc : p ∈ (chart c).source := chart_source c ▸ hp
  have hpt : chart c p ∈ (chart c).target := (chart c).map_source hpc
  have hc : Tendsto ((chart c).symm ∘ toCoordinateSpace n) (𝓝 (c.val p).val) (𝓝 p) := by
    have ha : ContinuousAt (toCoordinateSpace n) (c.val p).val :=
      (toCoordinateSpace n).continuous.continuousAt
    have hb : ContinuousAt (chart c).symm (toCoordinateSpace n (c.val p).val) := by
      rw [← chart_apply]
      exact (chart c).symm.continuousAt hpt
    have ht := hb.comp ha
    simpa only [ContinuousAt, Function.comp_apply, ← chart_apply, (chart c).left_inv hpc] using ht
  have ht : ∀ᶠ z in 𝓝 (c.val p).val, toCoordinateSpace n z ∈ (chart c).target :=
    (toCoordinateSpace n).continuous.continuousAt.preimage_mem_nhds
      ((chart c).open_target.mem_nhds (chart_apply c p ▸ hpt))
  filter_upwards [he.comp_tendsto hc, ht] with z hz hzt
  change F (c.val ((chart c).symm (toCoordinateSpace n z))).val =
    f ((chart c).symm (toCoordinateSpace n z)) at hz
  have hr := (chart c).right_inv hzt
  rw [chart_apply] at hr
  rwa [(toCoordinateSpace n).injective hr] at hz

/-- The chart differential acts on a tangent vector independently of the chart
whenever the scalar function is differentiable at that point in one chart. -/
private theorem chart_differential_change (f : M → ℝ) (c d : TangentIndex S)
    {p : M} (hp : p ∈ c.val.source) (hd : p ∈ d.val.source)
    (hf : DifferentiableAt ℝ (supCoordinates c f) (c.val p).val)
    (v : TangentSpace S p) :
    fderiv ℝ (supCoordinates d f) (d.val p).val (tangentCoordinates d p hd v) =
      fderiv ℝ (supCoordinates c f) (c.val p).val (tangentCoordinates c p hp v) := by
  obtain ⟨W, hW, hpW, F, hF, he⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 d.val d.property c.val c.property) hd hp
  have hrep : (fun y => F (d.val y).val) =ᶠ[𝓝 p] (fun y => (c.val y).val) := he
  have hFp := hrep.eq_of_nhds
  have hJ := SmoothManifolds.TangentBundle.transition_jacobian S
    (tangentStructure S).fiberCoordinates d.val c.val d.property c.property p hd hp
    W F hW hpW hF hrep v
  change tangentCoordinates c p hp v =
    fderiv ℝ F (d.val p).val (tangentCoordinates d p hd v) at hJ
  have hdF := (hF.differentiableOn (by simp) _ hpW).differentiableAt (hW.mem_nhds hpW)
  have hcomp := (show HasFDerivAt (supCoordinates c f) _ (F (d.val p).val) from
    hFp.symm ▸ hf.hasFDerivAt).comp (d.val p).val hdF.hasFDerivAt
  have hpc : p ∈ (chart c).source := chart_source c ▸ hp
  have hep : (fun y => (supCoordinates c f ∘ F) (d.val y).val) =ᶠ[𝓝 p] f := by
    filter_upwards [hrep, (chart c).open_source.mem_nhds hpc] with y hy hys
    change f ((chart c).symm (toCoordinateSpace n (F (d.val y).val))) = f y
    rw [hy, ← chart_apply, (chart c).left_inv hys]
  have heq : supCoordinates d f =ᶠ[𝓝 (d.val p).val] supCoordinates c f ∘ F :=
    (pullback_germ d hd hep).symm
  have hdComp := (hcomp.congr_of_eventuallyEq heq).fderiv
  rw [hdComp, ContinuousLinearMap.comp_apply, hFp, hJ]

private theorem supCoordinates_hasFDerivAt (f : M → ℝ) (c : TangentIndex S) (p : M)
    (hf : DifferentiableAt ℝ (f ∘ (chart c).symm) (chart c p)) :
    HasFDerivAt (supCoordinates c f)
      ((fderiv ℝ (f ∘ (chart c).symm) (chart c p)).comp (toCoordinateSpace n : _ →L[ℝ] _))
      (c.val p).val := by
  rw [chart_apply] at hf ⊢
  let L : Euclidean n →L[ℝ] P201Specs.Space n := (toCoordinateSpace n).toContinuousLinearMap
  have hL : HasFDerivAt (toCoordinateSpace n) L (c.val p).val := L.hasFDerivAt
  exact hf.hasFDerivAt.comp _ hL

private theorem supCoordinates_partial (f : M → ℝ) (c : TangentIndex S) (p : M)
    (hf : DifferentiableAt ℝ (f ∘ (chart c).symm) (chart c p)) (i : Fin n) :
    fderiv ℝ (supCoordinates c f) (c.val p).val (Pi.single i 1) =
      fderiv ℝ (f ∘ (chart c).symm) (chart c p) (P201Specs.coordinate n i) := by
  rw [(supCoordinates_hasFDerivAt f c p hf).fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  rw [show P201Specs.coordinate n i = EuclideanSpace.basisFun (Fin n) ℝ i from rfl,
    EuclideanSpace.basisFun_apply]
  rfl

private def chartAt (S : SmoothManifold n .euclidean M) (p : M) :
    {c : TangentIndex S // p ∈ c.val.source} := by
  have h : ∃ c : TangentIndex S, p ∈ c.val.source := by
    obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
    exact ⟨⟨c, hc⟩, hpc⟩
  exact ⟨h.choose, h.choose_spec⟩

/-- Use a chart through each point to take the metric dual of the derivative.
The only points used in the weak identification are differentiability points. -/
private def gradient (g : RiemannianMetric S) (f : M → ℝ) (p : M) : TangentSpace S p :=
  let c := chartAt S p
  (P202.ScalarData.musical g p).symm
    ((fderiv ℝ (supCoordinates c.val f) (c.val.val p).val).toLinearMap.comp
      (tangentCoordinates c.val p c.property).toLinearMap)

private theorem gradient_coord (g : RiemannianMetric S) (f : M → ℝ) (c : TangentIndex S)
    {p : M} (hp : p ∈ (chart c).source)
    (hf : DifferentiableAt ℝ (f ∘ (chart c).symm) (chart c p)) (i : Fin n) :
    pairing g p (gradient g f p) (coordinateVector c i p) =
      fderiv ℝ (f ∘ (chart c).symm) (chart c p) (P201Specs.coordinate n i) := by
  let d := chartAt S p
  have hpc : p ∈ c.val.source := chart_source c ▸ hp
  rw [← supCoordinates_partial f c p hf]
  rw [← P202.Geometry.GreenDivergenceCore.coordinateVector_coordinates c p hpc i]
  change pairing g p (gradient g f p) (coordinateVector c i p) =
    fderiv ℝ (supCoordinates c f) (c.val p).val (tangentCoordinates c p hpc (coordinateVector c i p))
  rw [← chart_differential_change f c d.val hpc d.property
    (supCoordinates_hasFDerivAt f c p hf).differentiableAt]
  rw [← P202.Geometry.ScalarCalculus.musical_apply]
  simp [gradient, d]

theorem exists_weak_gradient : exists_weak_gradientType.{u} := by
  intro n M _ S _ g U f hn hf
  let G := gradient g f
  have hF (c : TangentIndex S) := locallyLipschitz_coord g U f hf c
  have he (c : TangentIndex S) :
      let q := (chart c).symm
      ∀ᵐ x ∂P201Specs.domainMeasure (chartDomain c U), ∀ i : Fin n,
        pairing g (q x) (G (q x)) (coordinateVector c i (q x)) =
          fderiv ℝ (f ∘ q) x (P201Specs.coordinate n i) := by
    let q := (chart c).symm
    filter_upwards [LipschitzSobolev.aeDifferentiable hn _ _ (hF c),
      ae_restrict_mem (chartDomain c U).isOpen.measurableSet] with x hx hΩ i
    have hxt : x ∈ (chart c).target := hΩ.1
    have hqx : chart c (q x) = x := (chart c).right_inv hxt
    simpa only [hqx] using
      gradient_coord g f c (q.map_source hxt) (hqx.symm ▸ hx) i
  refine ⟨G, ?_, he⟩
  intro c
  let Ω := chartDomain c U
  let q := (chart c).symm
  let cov (i : Fin n) (x : P201Specs.Space n) :=
    pairing g (q x) (G (q x)) (coordinateVector c i (q x))
  have he' (i : Fin n) : cov i =ᵐ[P201Specs.domainMeasure Ω]
      fun x => fderiv ℝ (f ∘ q) x (P201Specs.coordinate n i) :=
    (he c).mono fun _ hx => hx i
  have hc (i : Fin n) : LocallyIntegrableOn (cov i) Ω volume :=
    (locallyIntegrableOn_congr (he' i)).mpr (classical_partial_locallyIntegrable hn (hF c) i)
  refine ⟨(hF c).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet, fun i => ⟨?_, hc i, ?_⟩⟩
  · apply locallyIntegrableOn_of_memLp_top_locally
    intro V hV
    apply component_memLp_top g U G c V hV (fun j => ?_) i
    apply (LipschitzSobolev.weakDerivatives hn _ _ (hF c) V hV j).1.ae_eq
    exact (he' j).symm.filter_mono
      (ae_mono (Measure.restrict_mono_set _ (subset_closure.trans hV.2)))
  · exact (regularDistribution_classical_partial hn (hF c) i).trans
      ((P102.U4.regular_injectivity n ℝ Ω _ _ (hc i)
        (classical_partial_locallyIntegrable hn (hF c) i)).mpr (he' i)).symm

private theorem smooth_classical_partial (g : RiemannianMetric S) (f : M → ℝ)
    (c : TangentIndex S) {p : M} (hp : p ∈ (chart c).source)
    (hf : _root_.Specs.Geo0701.LocalScalarCalculus.SmoothAt (S := S) f p) (i : Fin n) :
    pairing g p (_root_.Specs.Geo0701.LocalScalar.gradientValue g f p) (coordinateVector c i p) =
      fderiv ℝ (f ∘ (chart c).symm) (chart c p) (P201Specs.coordinate n i) := by
  have hp' : p ∈ c.val.source := chart_source c ▸ hp
  have hvec := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf
  obtain ⟨W, hW, hpW, F, hF, hrep⟩ := hvec.2 c.val c.property hp'
  have he := pullback_germ c hp' hrep
  have hdF := (hF.differentiableOn (by simp) _ hpW).differentiableAt (hW.mem_nhds hpW)
  have hdSup : DifferentiableAt ℝ (supCoordinates c f) (c.val p).val :=
    (hdF.hasFDerivAt.congr_of_eventuallyEq he.symm).differentiableAt
  have hd : DifferentiableAt ℝ (f ∘ (chart c).symm) (chart c p) := by
    have hbase : (toCoordinateSpace n).symm (chart c p) = (c.val p).val := by
      rw [chart_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hdSup' := hbase.symm ▸ hdSup
    have hcomp := hdSup'.comp (chart c p) (toCoordinateSpace n).symm.differentiableAt
    simpa only [supCoordinates, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply]
      using hcomp
  obtain ⟨C, _, _⟩ := P202.Geometry.LeviCivita.exists_unique g
  rw [(LocalScalarCalculus.scalar_identities g C f p hf).1,
    _root_.Specs.Geo0701.LocalScalar.differentialValue, ← supCoordinates_partial f c p hd i,
    ← he.fderiv_eq]
  rw [P202.Geometry.GreenDivergenceCore.scalarDerivative_ambient c.val c.property p hp'
    hvec F W hW hpW hF hrep,
    P202.Geometry.GreenDivergenceCore.coordinateVector_coordinates c p hp' i]

theorem ae_eq_classical : ae_eq_classicalType.{u} := by
  intro n M _ S _ g U f G
  letI : MeasurableSpace M := borel M
  intro hn hf hG V hVU hsmooth
  apply ae_of_ae_charts g V
  intro c
  let q := (chart c).symm
  have hsub : (chartDomain c V : Set (P201Specs.Space n)) ⊆ chartDomain c U :=
    fun _ hx => ⟨hx.1, hVU hx.2⟩
  have he (i : Fin n) := (covComponent_eq_classical_partial g hG c hn
    (locallyLipschitz_coord g U f hf c) i).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hsub))
  filter_upwards [ae_all_iff.mpr he, ae_restrict_mem (chartDomain c V).isOpen.measurableSet]
    with x hx hxV
  have hxt : x ∈ (chart c).target := hxV.1
  have hqV : q x ∈ V := hxV.2
  refine coord_pairing_ext g c (q.map_source hxt) (fun i => (hx i).trans ?_)
  rw [smooth_classical_partial g f c (q.map_source hxt) (hsmooth (q x) hqV) i,
    (chart c).right_inv hxt]

end

end Geo0701.WeakGradientField

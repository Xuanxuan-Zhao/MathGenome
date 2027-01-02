import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeExpFamily
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeNormalDensity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff CompactlySupported
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open SmoothManifolds.MetricVolumeData SmoothManifolds.DensityIntegrationData
open P202.Geometry.RiemannianVolume
open P202.VolumeData (gramMatrix chartLIntegrand)
open P202.MetricData (tangentStructure)
namespace IndexGeometry.GEO12.Yamabe.NormalFamily
open Geometry
set_option maxHeartbeats 1200000
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
    (c : TangentIndex s.normal.S)

open SmoothManifolds.DensityIntegrationResults SmoothManifolds.MetricVolumeResults
open SmoothManifolds.MapData
open P202.VolumeData (density compactMetricDensity densityIntegral)

private lemma tuple_norm {n : ℕ} {X : Type} [TopologicalSpace X] {a : SmoothManifolds.ModelKind}
    {S : SmoothManifold n a X} (g : P202.MetricData.RiemannianMetric S) (x : X)
    (v : Fin n → SmoothManifolds.TangentData.TangentSpace S x) :
    tupleEvaluation (density g x) v =
      Real.sqrt (Matrix.of (fun i j => P202.MetricData.pairing g x (v i) (v j))).det := by
  unfold tupleEvaluation
  rw [(density_properties g).1]
  unfold determinantNorm determinantMetric
  simp only [LinearMap.BilinForm.exteriorPower, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
  congr 1
  exact Matrix.det_transpose _

/-- Pull back the metric density along the identity between the two presentations.
Equality on a single coordinate determinant determines the entire density line. -/
private lemma transport_integral (G : P202.MetricData.RiemannianMetric M.presentation)
    (hg : ∀ x v w, P202.MetricData.pairing G x (s.normal.e x v) (s.normal.e x w) =
      P202.MetricData.pairing s.normal.m x v w) (f : C_c(M, ℝ)) :
    P202.VolumeData.integral s.normal.m f = P202.VolumeData.integral G f := by
  let e : Diffeomorph s.normal.S.smoothStructure.val M.presentation.smoothStructure.val :=
    ⟨Equiv.refl M,s.normal.backward,s.normal.forward⟩
  obtain ⟨σ,hs,he⟩ := SmoothManifolds.DensityIntegralResults.diffeomorphism
    s.normal.S M.presentation e _ _ (densityIntegral_properties _).1
    (densityIntegral_properties _).1 (fun x => (s.normal.e x).toLinearMap)
    s.normal.differential (compactMetricDensity G f)
  suffices σ = compactMetricDensity s.normal.m f by rw [this] at he; exact he
  suffices σ.field = (compactMetricDensity s.normal.m f).field by
    cases σ
    congr
  rw [hs]
  funext x
  obtain ⟨d,hd,hx⟩ := s.normal.S.smoothStructure.property.1.1 x
  let K := (tangentStructure s.normal.S).fiberCoordinates
  apply (densityCoefficient_bijective K d hd ⟨x,hx⟩).1
  let v := fun i => (K.equiv d hd x hx).symm ((Pi.basisFun ℝ (Fin M.dim)) i)
  change f x * (density G x).val (exteriorPower.map M.dim (s.normal.e x).toLinearMap
    (exteriorPower.ιMulti ℝ M.dim v)) = f x * tupleEvaluation (density s.normal.m x) v
  rw [exteriorPower.map_apply_ιMulti]
  change f x * tupleEvaluation (density G x) (fun i => s.normal.e x (v i)) = _
  simp only [tuple_norm,hg]

private abbrev weight (p : c.val.source) :=
  Real.sqrt (gramMatrix s.normal.m (tangentStructure s.normal.S).fiberCoordinates
    c.val c.property p).det

private lemma weight_extension (o : M) (ho : o ∈ c.val.source) :
    ∃ D : Euclidean M.dim → ℝ, ContDiffAt ℝ ∞ D (c.val o).val ∧
      ∀ᶠ p in 𝓝 (⟨o,ho⟩ : c.val.source), D (c.val p.val).val = weight s c p := by
  let K := (tangentStructure s.normal.S).fiberCoordinates
  let p : c.val.source := ⟨o,ho⟩
  let d := c.val.subtypeRestr (s := ⟨c.val.source,c.val.open_source⟩) ⟨p⟩
  obtain ⟨U,hU,hu,D,hD,he⟩ := ((density_properties s.normal.m).2.1 K c.val c.property p).2
    d ⟨⟨p⟩,c.val,c.property,rfl⟩ (by unfold d; rw [OpenPartialHomeomorph.subtypeRestr_source]; exact ho)
  refine ⟨D,hD.contDiffAt (hU.mem_nhds hu),?_⟩
  filter_upwards [he] with q hq
  exact hq.trans (density_coordinates s.normal.m K c.val c.property q).1

variable {n : ℕ}
private def jac (H : Params n × Euclidean n → Euclidean n) (p : Params n × Euclidean n) :=
  fderiv ℝ (fun y => H (p.1,y)) p.2

private lemma jac_regular {H : Params n × Euclidean n → Euclidean n} {a : Params n}
    (h : ContDiffAt ℝ ∞ H (a,0)) (hi : Function.Bijective (jac H (a,0))) :
    ContDiffAt ℝ 1 (fun p => |(jac H p).det|) (a,0) := by
  have hj : ContDiffAt ℝ 1 (jac H) (a,0) := by
    apply ContDiffAt.fderiv (f := fun p : Params n × Euclidean n => fun y => H (p.1,y))
      (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
    exact h.comp (f := fun q : (Params n × Euclidean n) × Euclidean n => (q.1.1,q.2)) ((a,0),0) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ 1 (fun p => (jac H p).det) (a,0) := by
    have hm : ContDiffAt ℝ 1 (fun p i j => jac H p (Pi.single j 1) i) (a,0) := by
      apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      exact (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).contDiffAt.comp _
        (hj.clm_apply contDiffAt_const)
    have hc := ((matrix_det_smooth n).of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt.comp _ hm
    change ContDiffAt ℝ 1 (fun p => LinearMap.det (jac H p).toLinearMap) (a,0)
    simp_rw [← LinearMap.det_toMatrix']
    exact hc
  apply ContDiffAt.abs (n := 1) hd
  exact mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
    (not_not.mpr (LinearMap.ker_eq_bot.mpr hi.1))

/-- Keeping the parameters as output coordinates gives a triangular differential.
The inverse function theorem then supplies injectivity on one joint neighborhood. -/
private lemma joint_inj {H : Params n × Euclidean n → Euclidean n} {a : Params n}
    (h : ContDiffAt ℝ ∞ H (a,0)) (hi : Function.Bijective (jac H (a,0))) :
    ∃ U ∈ 𝓝 (a,(0 : Euclidean n)), InjOn (fun p => (p.1,H p)) U := by
  let L := fderiv ℝ H (a,0)
  let A := (ContinuousLinearMap.fst ℝ (Params n) (Euclidean n)).prod L
  have hd : HasFDerivAt H L (a,0) := (h.differentiableAt (by simp)).hasFDerivAt
  have he : jac H (a,0) = L.comp (ContinuousLinearMap.inr ℝ (Params n) (Euclidean n)) := by
    exact (hd.comp (0 : Euclidean n) ((hasFDerivAt_const a _).prodMk
      (hasFDerivAt_id _))).fderiv
  have ha : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ hxy
    have hx : x = 0 := congrArg Prod.fst hxy
    subst x
    have hy : y = 0 := hi.1 (by rw [map_zero,he]; exact congrArg Prod.snd hxy)
    rw [hy]; rfl
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨ha,LinearMap.injective_iff_surjective.mp ha⟩).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ∞ (fun p => (p.1,H p)) (a,0) := contDiffAt_fst.prodMk h
  have hf' : HasFDerivAt (fun p => (p.1,H p)) (e : _ →L[ℝ] _) (a,0) :=
    (hasFDerivAt_fst).prodMk hd
  let b := hf.toOpenPartialHomeomorph _ hf' (by simp)
  exact ⟨b.source,b.open_source.mem_nhds (hf.mem_toOpenPartialHomeomorph_source hf' (by simp)),b.injOn⟩

private def localMass (f : M → ℝ) :=
  chartLIntegrand s.normal.m (c.val.source.indicator (fun x => ENNReal.ofReal (f x)))
    (tangentStructure s.normal.S).fiberCoordinates c.val c.property

private lemma localMass_eq (f : M → ℝ) (x : M) (hx : x ∈ c.val.source) :
    localMass s c f (c.val x).val =
      ENNReal.ofReal (f x) * ENNReal.ofReal (weight s c ⟨x,hx⟩) := by
  unfold localMass chartLIntegrand
  rw [dite_eq_left (c.val x).property, dite_eq_left (c.val.map_source hx)]
  simp only [Subtype.coe_eta, c.val.left_inv hx, indicator_of_mem hx]

private lemma localMass_le (f : C_c(M, ℝ)) (hn : ∀ x, 0 ≤ f x) :
    (∫⁻ y, localMass s c f y) ≤ ENNReal.ofReal (P202.VolumeData.integral s.normal.m f) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,_,hfin,he,hc⟩ := measure_chart_exists s.normal.m
  let : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  unfold localMass
  rw [← (hc _ c.val c.property).1 (c.val.source.indicator (fun x => ENNReal.ofReal (f x))) (f.continuous.measurable.ennreal_ofReal.indicator
    c.val.open_source.measurableSet) support_indicator_subset, ← he f,
    ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn)]
  exact lintegral_mono (indicator_le_self' fun _ _ => bot_le)

/-- Evaluate the same density on the orthonormal frame and on the coordinate basis. -/
private lemma normalize (j : ℕ) (hj : s.x j ∈ c.val.source)
    (A : Euclidean M.dim →L[ℝ] Euclidean M.dim)
    (hA : ∀ y, A y = (tangentStructure s.normal.S).fiberCoordinates.equiv c.val c.property
      (s.x j) hj ((s.frame j).symm y)) :
    |A.det| * weight s c ⟨s.x j,hj⟩ = 1 := by
  let e := (tangentStructure s.normal.S).fiberCoordinates.equiv c.val c.property (s.x j) hj
  let b := Pi.basisFun ℝ (Fin M.dim)
  let ρ := density s.normal.m (s.x j)
  have h := tuple_basis (fiberPullback e.symm.toLinearMap ρ) b (A.toLinearMap ∘ b)
  rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one,fiber_pullback,fiber_pullback] at h
  have h' : e.symm.toLinearMap ∘ (A.toLinearMap ∘ b) =
      fun i => (s.frame j).symm (Pi.single i 1) := by
    funext i
    change e.symm (A (b i)) = _
    rw [hA,show (tangentStructure s.normal.S).fiberCoordinates.equiv c.val c.property
      (s.x j) hj = e from rfl,LinearEquiv.symm_apply_apply]
    simp [b]
  rw [h'] at h
  have hm : Matrix.of (fun i k => P202.MetricData.pairing s.normal.m (s.x j)
      ((s.frame j).symm (Pi.single i 1)) ((s.frame j).symm (Pi.single k 1))) = 1 := by
    ext i k
    exact (s.orthonormal j i k).trans Matrix.one_apply.symm
  unfold ρ at h
  rw [tuple_norm,hm,Matrix.det_one,Real.sqrt_one,tuple_norm] at h
  exact h.symm

private lemma integrate_chart (E : Euclidean M.dim → M)
    (H : Euclidean M.dim → Euclidean M.dim) (D : Euclidean M.dim → ℝ)
    (B : Set (Euclidean M.dim)) (hb : IsOpen B) (hi : InjOn H B)
    (hd : ∀ y ∈ B, DifferentiableAt ℝ H y)
    (he : ∀ y ∈ B, ∃ h : E y ∈ c.val.source,
      (c.val (E y)).val = H y ∧ D (H y) = weight s c ⟨E y,h⟩)
    (hj : ContinuousOn (fun y => |(fderiv ℝ H y).det| * D (H y)) B)
    (f : C_c(M, ℝ)) (hn : ∀ x, 0 ≤ f x) :
    let F := fun y => f (E y) * B.indicator (fun z => |(fderiv ℝ H z).det| * D (H z)) y
    Measurable F ∧ (∫⁻ y, ENNReal.ofReal (F y)) ≤ ENNReal.ofReal (P202.VolumeData.integral s.normal.m f) := by
  classical
  intro F
  have hc : ContinuousOn E B := by
    intro y hy
    obtain ⟨h,hy',_⟩ := he y hy
    apply ContinuousAt.continuousWithinAt
    apply chart_tendsto c.val h
    · filter_upwards [hb.mem_nhds hy] with z hz using (he z hz).choose
    · rw [hy']
      exact (hd y hy).continuousAt.tendsto.congr' (by
        filter_upwards [hb.mem_nhds hy] with z hz using (he z hz).choose_spec.1.symm)
  let G := fun y => f (E y) * (|(fderiv ℝ H y).det| * D (H y))
  have hF : F = B.indicator G := by
    funext y
    by_cases hy : y ∈ B <;> simp [F,G,hy]
  rw [hF]
  constructor
  · exact ((f.continuous.comp_continuousOn hc).mul hj).measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) hb.measurableSet
  have hi' := lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := H) (f' := fderiv ℝ H)
    MeasureTheory.volume hb.measurableSet (fun y hy => (hd y hy).hasFDerivAt.hasFDerivWithinAt)
    hi (localMass s c f)
  refine le_trans ?_ (localMass_le s c f hn)
  refine le_trans ?_ (setLIntegral_le_lintegral (H '' B) (localMass s c f))
  rw [hi',show (fun y => ENNReal.ofReal (B.indicator G y)) =
      B.indicator (fun y => ENNReal.ofReal (G y)) by
        funext y; by_cases h : y ∈ B <;> simp [h],lintegral_indicator hb.measurableSet]
  apply le_of_eq
  apply setLIntegral_congr_fun hb.measurableSet
  intro y hy
  obtain ⟨h,h1,h2⟩ := he y hy
  dsimp only [G]
  rw [h2,← h1,localMass_eq s c f _ h,ENNReal.ofReal_mul (hn _),
    ENNReal.ofReal_mul (abs_nonneg _),mul_left_comm]

private abbrev lp (n : ℕ) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm

private lemma origin (j : ℕ) (hj : s.x j ∈ c.val.source)
    (H : Euclidean M.dim → Euclidean M.dim)
    (he : ∀ᶠ y in 𝓝 (0 : Euclidean M.dim),
      (c.val (expPoint s j (lp M.dim y))).val = H y) :
    |(fderiv ℝ H 0).det| * weight s c ⟨s.x j,hj⟩ = 1 := by
  let e := (tangentStructure s.normal.S).fiberCoordinates.equiv c.val c.property (s.x j) hj
  let A := ((s.frame j).symm.trans e).toContinuousLinearEquiv
  let k := fun y => (⟨s.x j,e.symm y⟩ : P202.GeodesicData.Phase s.normal.S)
  have hd : HasFDerivAt (fun y => (c.val (P202.ExponentialData.exponential s.normal.F (k y))).val)
      (ContinuousLinearMap.id ℝ (Euclidean M.dim)) (A 0) := by
    rw [map_zero]
    exact Geo0701.C0106.derivative_zero _ _ _ s.normal.maximal _ _ c.property hj
  have hA : HasFDerivAt H (A : _ →L[ℝ] _) 0 := by
    apply (hd.comp 0 A.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [← hy]
    change _ = (c.val (P202.ExponentialData.exponential s.normal.F
      ⟨s.x j,e.symm (e ((s.frame j).symm y))⟩)).val
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [hA.fderiv]
  exact normalize s c j hj _ (fun _ => rfl)

private lemma pi_family (o : M) (W : Fin M.dim → Euclidean M.dim)
    (ho : o ∈ c.val.source) (hx : Tendsto s.x atTop (𝓝 o))
    (hw : Tendsto (components s c) atTop (𝓝 W)) :
    let a := limitParams c o W
    ∃ H : Params M.dim × Euclidean M.dim → Euclidean M.dim,
      ContDiffAt ℝ ∞ H (a,0) ∧ H (a,0) = (c.val o).val ∧ Function.Bijective (jac H (a,0)) ∧
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Euclidean M.dim),
        expPoint s p.1 (lp M.dim p.2) ∈ c.val.source ∧
        (c.val (expPoint s p.1 (lp M.dim p.2))).val = H (params s c p.1,p.2) := by
  intro a
  obtain ⟨G,hG,h0,he,hi⟩ := exp_family s c o W ho hx hw
  let L := lp M.dim
  have hz : L 0 = 0 := map_zero _
  refine ⟨fun p => G (p.1,L p.2), ?_, by dsimp only; rw [hz]; exact h0, ?_, ?_⟩
  · have h : ContDiffAt ℝ ∞ G (a,L 0) := hz.symm ▸ hG
    exact h.comp (f := fun p : Params M.dim × Euclidean M.dim => (p.1,L p.2)) _
      (contDiffAt_fst.prodMk (L.contDiff.contDiffAt.comp _ contDiffAt_snd))
  · have hd : DifferentiableAt ℝ (fun z => G (a,z)) (L 0) := by
      rw [hz]
      exact (hG.differentiableAt (by simp)).comp (f := fun z => (a,z)) _
        ((differentiableAt_const a).prodMk differentiableAt_id)
    change Function.Bijective (fderiv ℝ ((fun z => G (a,z)) ∘ L) 0)
    rw [fderiv_comp _ hd L.differentiableAt,hz,L.fderiv]
    exact hi.comp L.bijective
  · have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.continuousAt (x := 0) |>.tendsto
    exact (tendsto_fst.prodMk (ht.comp tendsto_snd)).eventually he

private lemma integral_eq (f : C_c(M, ℝ)) :
    P202.VolumeData.integral s.normal.m f = integral P g₀ f := by
  refine (transport_integral s (Transport.metric g₀) ?_ f).trans
    (Support.Integration.volumeComparison M g₀ _ (Transport.pairing_eq g₀) P f)
  intro x v w
  rw [s.normal.metric, ← Transport.pairing_eq g₀,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

private lemma exp_zero (j : ℕ) : expPoint s j (lp M.dim 0) = s.x j := by
  unfold expPoint
  change P202.ExponentialData.fiberExponential s.normal.F (s.x j) ((s.frame j).symm 0) = _
  rw [map_zero]
  exact (Geo0701.C0106.zero_section _ _ _ s.normal.maximal _).2

/-- The Jacobian formula uses endomorphisms of the Pi space. Transfer the integral
back to the Euclidean inner product space by the volume-preserving coordinate map. -/
private lemma flat_test (j : ℕ) (H : Euclidean M.dim → Euclidean M.dim)
    (D : Euclidean M.dim → ℝ)
    (B : Set (Euclidean M.dim)) (hb : IsOpen B) (hi : InjOn H B)
    (hd : ∀ y ∈ B, DifferentiableAt ℝ H y)
    (he : ∀ y ∈ B, ∃ h : expPoint s j (lp M.dim y) ∈ c.val.source,
      (c.val (expPoint s j (lp M.dim y))).val = H y ∧
      D (H y) = weight s c ⟨expPoint s j (lp M.dim y),h⟩)
    (hj : ContinuousOn (fun y => |(fderiv ℝ H y).det| * D (H y)) B)
    (f : M → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    let F := fun z : Flat M.dim => f (expPoint s j z) *
      B.indicator (fun y => |(fderiv ℝ H y).det| * D (H y)) z.ofLp
    Measurable F ∧ (∫⁻ z, ENNReal.ofReal (F z)) ≤ ENNReal.ofReal (integral P g₀ f) := by
  intro F
  let : CompactSpace M := (s.normalized j).1.1
  let g : C_c(M, ℝ) := ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace _⟩
  obtain ⟨hm,hl⟩ := integrate_chart s c (fun y => expPoint s j (lp M.dim y))
    H D B hb hi hd he hj g hn
  have hm' : Measurable F := hm.comp (PiLp.volume_preserving_ofLp (Fin M.dim)).measurable
  refine ⟨hm',?_⟩
  rw [← (PiLp.volume_preserving_toLp (Fin M.dim)).lintegral_comp hm'.ennreal_ofReal]
  rw [integral_eq s g] at hl
  exact hl

/-- A single smooth germ represents the local volume factors of the moving exponential maps.
Only the tail of the sequence and a common ball contribute to the integrals. -/
theorem density_family : densityFamilyType := by
  classical
  intro M P g₀ s c o W ho hx hw
  let a := limitParams c o W
  let t := params s c
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Euclidean M.dim)
  let E := fun j y => expPoint s j (lp M.dim y)
  obtain ⟨H,hH,h0,hi,he⟩ := pi_family s c o W ho hx hw
  obtain ⟨D,hD,hde⟩ := weight_extension s c o ho
  obtain ⟨U,hU,hui⟩ := joint_inj hH hi
  have ht : Tendsto t atTop (𝓝 a) :=
    (continuous_subtype_val.continuousAt.tendsto.comp
      ((c.val.continuousAt ho).tendsto.comp hx)).prodMk_nhds hw
  have hp : Tendsto (fun p : ℕ × Euclidean M.dim => (t p.1,p.2)) l (𝓝 (a,0)) :=
    (ht.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hE : Tendsto (fun p : ℕ × Euclidean M.dim => E p.1 p.2) l (𝓝 o) := by
    apply chart_tendsto c.val ho (he.mono fun _ h => h.1)
    rw [← h0]
    exact (hH.continuousAt.tendsto.comp hp).congr' (he.mono fun _ h => h.2.symm)
  let G := fun p => |(jac H p).det| * D (H p)
  have hG : ContDiffAt ℝ 1 G (a,0) := by
    rw [← h0] at hD
    exact (jac_regular hH hi).mul ((hD.comp _ hH).of_le (by simp))
  obtain ⟨V,hV,hsub⟩ := (mem_nhds_subtype _ _ _).mp hde
  have good : ∀ᶠ p in l, (t p.1,p.2) ∈ U ∧
      ContDiffAt ℝ 1 H (t p.1,p.2) ∧ ContinuousAt G (t p.1,p.2) ∧
      ∃ h : E p.1 p.2 ∈ c.val.source, (c.val (E p.1 p.2)).val = H (t p.1,p.2) ∧
        D (H (t p.1,p.2)) = weight s c ⟨E p.1 p.2,h⟩ := by
    filter_upwards [hp.eventually hU,hp.eventually ((hH.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually
      (by simp)),hp.eventually (hG.eventually (by simp)),he,hE.eventually hV] with p hu hh hg he' hv
    refine ⟨hu,hh,hg.continuousAt,he'.1,he'.2,?_⟩
    exact (congrArg D he'.2.symm).trans (hsub (a := ⟨E p.1 p.2,he'.1⟩) hv)
  obtain ⟨A,hA,b,hb,hgood⟩ := eventually_prod_iff.mp good
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp hb
  let B := Metric.ball (0 : Euclidean M.dim) r
  have hB : B ∈ 𝓝 (0 : Euclidean M.dim) := Metric.ball_mem_nhds _ hr
  let J := fun j (z : Flat M.dim) =>
    if A j then B.indicator (fun y => G (t j,y)) z.ofLp else 0
  refine ⟨J,?_,?_,?_⟩
  · let L := (lp M.dim).symm
    refine ⟨fun p => G (p.1,L p.2),?_,?_⟩
    · have h : ContDiffAt ℝ 1 G (a,L 0) := by rw [map_zero]; exact hG
      exact h.comp (f := fun p : Params M.dim × Flat M.dim => (p.1,L p.2)) (a,0)
        (contDiffAt_fst.prodMk (L.contDiff.contDiffAt.comp _ contDiffAt_snd))
    · have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.continuousAt (x := 0) |>.tendsto
      filter_upwards [hA.prod_mk (hl.eventually hB)] with p h
      unfold J
      rw [ite_eq_left h.1,indicator_of_mem (show p.2.ofLp ∈ B from h.2)]
      rfl
  · filter_upwards [hA,hx.eventually (c.val.open_source.mem_nhds ho)] with j hj hxj
    have heq : ∀ᶠ y in 𝓝 (0 : Euclidean M.dim), (c.val (E j y)).val = H (t j,y) := by
      filter_upwards [hB] with y hy using (hgood hj (hb' hy)).2.2.2.choose_spec.1
    have hwt := (hgood hj (hb' (mem_of_mem_nhds hB))).2.2.2.choose_spec.2
    have hw0 : D (H (t j,0)) = weight s c ⟨s.x j,hxj⟩ := by
      simpa only [E,exp_zero] using hwt
    change J j (lp M.dim 0) = 1
    unfold J
    rw [ite_eq_left hj,indicator_of_mem (show (lp M.dim 0).ofLp ∈ B from mem_of_mem_nhds hB)]
    change |(jac H (t j,0)).det| * D (H (t j,0)) = 1
    rw [hw0]
    exact origin s c j hxj (fun y => H (t j,y)) heq
  · intro j f hf hn
    by_cases hj : A j
    · have h := fun y (hy : y ∈ B) => hgood hj (hb' hy)
      simp only [J,ite_eq_left hj]
      apply flat_test s c j (fun y => H (t j,y)) D B Metric.isOpen_ball _ _ _ _ f hf hn
      · intro x hx' y hy' he'
        exact congrArg Prod.snd (hui (h x hx').1 (h y hy').1 (Prod.ext rfl he'))
      · intro y hy
        exact ((h y hy).2.1.differentiableAt one_ne_zero).comp
          (f := fun z => (t j,z)) y ((differentiableAt_const _).prodMk differentiableAt_id)
      · exact fun y hy => (h y hy).2.2.2
      · intro y hy
        exact ((h y hy).2.2.1.comp (f := fun z => (t j,z))
          (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    · simp [J,hj]
end IndexGeometry.GEO12.Yamabe.NormalFamily

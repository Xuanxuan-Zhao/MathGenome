import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0501
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarGradientTest
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialWeightIntegrable
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RayInequality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity
import MathGenome.Internal.LinearPDE.P201.Elliptic.LocalW2p

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PolarGradientTest
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialWeightIntegrable
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RayInequality
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Geo0701.C0501

open Set Filter TopologicalSpace MeasureTheory
open scoped ENNReal ContDiff Topology
open SmoothManifolds (mem_globalSmoothAlgebra_iff scalarContDiffAt_iff)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.CutTimeData P202.CutPolarData P202.PolarVolumeData P202.PolarIntegrationData
  P202.PolarComparisonData P202.Geometry
open Geo0701.WeakLaplacianSpec Specs.Geo0701.C0501 Specs.Geo0701.ModelFunctions
open Specs.Geo0701.PolarGradientTest (rayInterval)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem weakGradient_restrict {g : RiemannianMetric S} {U V : Opens M}
    {r : M → ℝ} {G : (x : M) → TangentSpace S x} (hVU : V ≤ U)
    (hG : isWeakGradient g U r G) : isWeakGradient g V r G := by
  intro d
  obtain ⟨hr, hd⟩ := hG d
  have hdom : chartDomain d V ≤ chartDomain d U :=
    fun _ hx => ⟨hx.1, hVU hx.2⟩
  refine ⟨hr.mono_set hdom, fun i => ?_⟩
  obtain ⟨hcomp, hcov, heq⟩ := hd i
  refine ⟨hcomp.mono_set hdom, hcov.mono_set hdom, ?_⟩
  have h := congrArg (P102.U4.restrictDistribution (𝕜 := ℝ) hdom) heq
  rw [P201.Elliptic.LocalW2p.restrict_derivative,
    P201.Heat.regularDistribution_restrict hdom hr,
    P201.Heat.regularDistribution_restrict hdom hcov] at h
  exact h

private theorem testPairing_eq_zero {g : RiemannianMetric S}
    {G : (x : M) → TangentSpace S x} {φ : GlobalSmooth S} {x : M}
    (hx : x ∉ tsupport φ.val) : testPairing g G φ x = 0 := by
  have he : φ.val =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport (f := φ.val)).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd := ScalarCalculus.scalarDerivative_congr
    ((scalarContDiffAt_iff _ _ _ _).mp ((mem_globalSmoothAlgebra_iff S _).mp φ.property x))
    he (G x)
  change pairing g x (G x) ((P202.ScalarData.gradient g φ).val x) = 0
  have hs : pairing g x (G x) ((P202.ScalarData.gradient g φ).val x) =
      pairing g x ((P202.ScalarData.gradient g φ).val x) (G x) := g.symmetric x _ _
  rw [hs, ScalarCalculus.gradient_characterization g φ x (G x), hd]
  let z : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) 0
  exact (ConnectionForms.scalarDerivative_representative (fun _ => 0) z x
    (Eventually.of_forall (fun _ => rfl)) (G x)).trans
    (SmoothManifolds.derivation_kills_constants (germEvaluation S x) (G x) 0)

variable [ConnectedSpace M]

private theorem exists_cutoff (g : RiemannianMetric S) (p : M) (k : ℝ)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ comparisonBall g p k) :
    ∃ L : ℝ, 0 < L ∧ ENNReal.ofReal L < bValue k ∧ K ⊆ metricBall g p L := by
  have hb : 0 < bValue k := by
    by_cases hk : 0 < k
    · simp [bValue, rho, hk, Real.pi_pos, Real.sqrt_pos.2 hk]
    · simp [bValue, rho, hk]
  have hr := (CompleteExponentialMinimizers.lengthDistance_continuous g).comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : M => (p, x)))
  let a : M → ℝ≥0∞ := ENNReal.ofReal ∘ lengthDistance g p
  let K' := K ∪ {p}
  have hK' : IsCompact K' := hK.union isCompact_singleton
  have hK'U : ∀ x ∈ K', a x < bValue k := by
    intro x hx
    rcases hx with hx | hx
    · exact hKU hx
    · rw [mem_singleton_iff.mp hx]
      simpa [a, CompleteExponentialMinimizers.lengthDistance_self] using hb
  obtain ⟨x, hx, hmax⟩ := hK'.exists_isMaxOn
    ⟨p, Or.inr (mem_singleton p)⟩ (ENNReal.continuous_ofReal.comp hr).continuousOn
  obtain ⟨l, hxl, hlb⟩ := exists_between (hK'U x hx)
  have hltop : l ≠ ⊤ := ne_top_of_lt hlb
  have hlpos : 0 < l := bot_le.trans_lt hxl
  have hL : ENNReal.ofReal l.toReal = l := ENNReal.ofReal_toReal hltop
  refine ⟨l.toReal, ENNReal.toReal_pos (ne_of_gt hlpos) hltop, by simpa only [hL] using hlb, ?_⟩
  intro y hy
  have hyl : ENNReal.ofReal (lengthDistance g p y) < ENNReal.ofReal l.toReal := by
    rw [hL]
    exact (hmax (Or.inl hy)).trans_lt hxl
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt hlpos) hltop)).mp hyl

omit [ConnectedSpace M] in
private theorem rayInterval_eq {g : RiemannianMetric S} (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) {L : ℝ} (hL : 0 < L) :
    rayInterval g F p L v = Ioo 0 (min (ENNReal.ofReal L) (cutTime g F p v)).toReal := by
  have hf : min (ENNReal.ofReal L) (cutTime g F p v) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  ext t
  change ((0 < t ∧ t < L) ∧ ENNReal.ofReal t < cutTime g F p v) ↔
    (0 < t ∧ t < (min (ENNReal.ofReal L) (cutTime g F p v)).toReal)
  constructor
  · rintro ⟨⟨ht, htL⟩, hcut⟩
    refine ⟨ht, ?_⟩
    have hm := lt_min ((ENNReal.ofReal_lt_ofReal_iff hL).mpr htL) hcut
    simpa only [ENNReal.toReal_ofReal ht.le] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf).mpr hm
  · rintro ⟨ht, htT⟩
    have hm := (ENNReal.ofReal_lt_ofReal_iff (ht.trans htT)).mpr htT
    rw [ENNReal.ofReal_toReal hf] at hm
    exact ⟨⟨ht, (ENNReal.ofReal_lt_ofReal_iff hL).mp (hm.trans_le (min_le_left _ _))⟩,
      hm.trans_le (min_le_right _ _)⟩

private theorem polar_integral {g : RiemannianMetric S} (hn : 2 ≤ n)
    (hc : LengthMetricComplete g) {C : Connection (tangentBundle S)}
    (hC : IsLeviCivita g C) {R : CurvatureTensor S} (hR : RepresentsCurvature C R)
    {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F) (p : M) :
    letI : MeasurableSpace M := borel M
    ∀ f : M → ℝ, Integrable f (P202.CutNullData.volume g) →
      let H := fun tv => f (polarMap g F p tv) * truncatedDensity g F p tv
      Integrable H (volume.prod (sphereMeasure g p)) ∧
        (∫ x, f x ∂P202.CutNullData.volume g) = ∫ v, ∫ t, H (t, v) ∂volume ∂sphereMeasure g p := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let _ : IsFiniteMeasure (sphereMeasure g p) := (PolarVolumeDensity.sphere_measure S g hn p).1
  intro f hf
  let μ := P202.CutNullData.volume g
  let ν := (volume : Measure ℝ).prod (sphereMeasure g p)
  let j := truncatedDensity g F p
  let P := polarMap g F p
  have hμ := PolarVolumeIntegration.volume_properties g
  have hmap := PolarVolumeDensity.polar_measure S g hn hc C hC R hR F hF p μ hμ.2.2 hμ.1 hμ.2.1
  rw [PolarVolumeIntegration.volume_regularDomain g (by omega) hc C hC F hF p] at hmap
  have hm : Measurable P := (PolarVolumeIntegration.polarMap_continuous g hc C hC F hF p).measurable
  have hreg := PolarVolumeDensity.regularity S g hn hc C hC R hR F hF p
  have hj : Measurable (fun tv => ENNReal.ofReal (j tv)) := hreg.2.2.1.ennreal_ofReal
  have hjr : ∀ tv, (ENNReal.ofReal (j tv)).toReal = j tv :=
    fun tv => ENNReal.toReal_ofReal (hreg.2.2.2.1 tv)
  have hp : MeasurePreserving P (ν.withDensity fun tv => ENNReal.ofReal (j tv)) μ :=
    ⟨hm, hmap⟩
  have hi := hp.integrable_comp_of_integrable hf
  have hH : Integrable (fun tv => f (P tv) * j tv) ν := by
    simpa only [hjr, smul_eq_mul, mul_comm, Function.comp_apply] using
      (integrable_withDensity_iff_integrable_smul' hj (by simp)).mp hi
  refine ⟨hH, ?_⟩
  calc
    ∫ x, f x ∂μ = ∫ tv, f (P tv) ∂ν.withDensity (fun tv => ENNReal.ofReal (j tv)) := by
      have hfm : AEStronglyMeasurable f (Measure.map P (ν.withDensity
          fun tv => ENNReal.ofReal (j tv))) := hmap.symm ▸ hf.aestronglyMeasurable
      have he := integral_map hm.aemeasurable hfm
      rw [hp.map_eq] at he
      exact he
    _ = ∫ tv, f (P tv) * j tv ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul hj (by simp)]
      simp only [hjr, smul_eq_mul, mul_comm]
    _ = _ := integral_prod_symm _ hH

private theorem compare_tests
    (hgrad : Specs.Geo0701.PolarGradientTest.integral_formulaType.{u})
    (hweight : Specs.Geo0701.RadialWeightIntegrable.integrableOn_ballType.{u})
    (hray : Specs.Geo0701.RayInequality.rayInequalityType.{u})
    {g : RiemannianMetric S} (hn : 2 ≤ n) (hc : LengthMetricComplete g)
    {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
    {R : CurvatureTensor S} (hR : RepresentsCurvature C R)
    {k : ℝ} (hk : RicciLowerBound g R k)
    {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F)
    (p : M) {G : (x : M) → TangentSpace S x}
    (hG : isWeakGradient g ⊤ (lengthDistance g p) G)
    (φ : GlobalSmooth S) (hφ : isTest (comparisonBall g p k) φ)
    (hφ0 : ∀ x, 0 ≤ φ.val x) :
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let c := comparisonCotangentValue k ∘ lengthDistance g p
    Integrable (testPairing g G φ) μ ∧ Integrable (fun x => c x * φ.val x) μ ∧
      -(∫ x, testPairing g G φ x ∂μ) ≤ ((n - 1 : ℕ) : ℝ) * ∫ x, c x * φ.val x ∂μ := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : SecondCountableTopology M := S.topologicalManifold.secondCountable
  let _ : IsFiniteMeasure (sphereMeasure g p) := (PolarVolumeDensity.sphere_measure S g hn p).1
  let μ := P202.CutNullData.volume g
  let angular := sphereMeasure g p
  let c := comparisonCotangentValue k
  let f := fun x => c (lengthDistance g p x) * φ.val x
  obtain ⟨L, hL, hLb, hKL⟩ := exists_cutoff g p k hφ.1 hφ.2
  have hφs := (mem_globalSmoothAlgebra_iff S φ.val).mp φ.property
  have hφc : Continuous φ.val := continuous_iff_continuousAt.mpr fun x => ((scalarContDiffAt_iff _ _ _ _).mp (hφs x)).1
  have hφL : ∀ x ∉ metricBall g p L, φ.val x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hKL h))
  have hf : Integrable f μ := by
    have hi : IntegrableOn (c ∘ lengthDistance g p) (metricBall g p L) μ :=
      hweight S g hn hc C hC R hR k hk F hF p L hL hLb
    have hK : IsCompact (tsupport φ.val ∪ {p}) := hφ.1.union isCompact_singleton
    obtain ⟨x, _, hx⟩ := hK.exists_isMaxOn ⟨p, Or.inr (mem_singleton p)⟩ hφc.norm.continuousOn
    have hb : ∀ y, ‖φ.val y‖ ≤ ‖φ.val x‖ := by
      intro y
      by_cases hy : y ∈ tsupport φ.val
      · exact hx (Or.inl hy)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hi' : IntegrableOn f (metricBall g p L) μ :=
      hi.mul_bdd hφc.measurable.aestronglyMeasurable (Eventually.of_forall hb)
    have hz : (metricBall g p L).indicator f = f := by
      funext x
      by_cases hx : x ∈ metricBall g p L
      · simp [hx]
      · simp [hx, f, hφL x hx]
    rw [← hz]
    exact hi'.integrable_indicator (PolarVolumeIntegration.metricBall_open g p L).measurableSet
  obtain ⟨hgi, hder, _, hleft⟩ := hgrad S g hn hc C hC R hR F hF p G hG φ L hL hφ.1 hKL
  obtain ⟨hweighted, hright⟩ := polar_integral hn hc hC hR hF p f hf
  refine ⟨hgi, hf, ?_⟩
  have hfull := HopfRinow.full_exponential_of_geodesicallyComplete C
    ((HopfRinow.hopf_rinow S g C hC).1.mp hc) F hF p
  let ψ := fun (v : UnitDirection g p) => φ.val ∘ fun t => (F.curve ⟨p, v.val⟩ t).1
  let j := fun (v : UnitDirection g p) (t : ℝ) => radialDensity g F p (t, v)
  let gradientRayIntegral := fun v => ∫ t in rayInterval g F p L v, deriv (ψ v) t * j v t
  let weightRayIntegral := fun v => ∫ t, f (polarMap g F p (t, v)) * truncatedDensity g F p (t, v)
  have hdiff (v : UnitDirection g p) : ContDiff ℝ ∞ (ψ v) := by
    have hdom : (univ : Set ℝ) ⊆ (F.interval ⟨p, v.val⟩).carrier := by
      rw [CompleteExponentialMinimizers.full_interval C F hF p hfull v.val]
    have hs := GeodesicCriticalityCorners.maximal_position_smoothCurveOn C F hF ⟨p, v.val⟩ hdom
    apply contDiff_iff_contDiffAt.mpr
    intro t
    obtain ⟨y, hy, he⟩ := GeodesicCriticalityCorners.scalar_smooth_extension hs (mem_univ t)
      ((scalarContDiffAt_iff _ _ _ _).mp (hφs _))
    exact hy.congr_of_eventuallyEq (by simpa only [nhdsWithin_univ] using he)
  -- The truncated density vanishes off the polar domain, and the test vanishes beyond L.
  have hWeightRay (v : UnitDirection g p) :
      weightRayIntegral v = ∫ t in rayInterval g F p L v, ψ v t * c t * j v t := by
    have hI : MeasurableSet (rayInterval g F p L v) := by
      rw [rayInterval_eq F p v hL]
      exact measurableSet_Ioo
    rw [← integral_indicator hI]
    apply integral_congr_ae
    filter_upwards with t
    have heq : polarMap g F p (t, v) = (F.curve ⟨p, v.val⟩ t).1 := by
      have ht : t ∈ (F.interval ⟨p, v.val⟩).carrier := by
        rw [CompleteExponentialMinimizers.full_interval C F hF p hfull v.val]
        exact mem_univ t
      exact (ExponentialNormalCoordinates.radial_identity_at C F hF p v.val t ht).2
    by_cases ht : (t, v) ∈ polarDomain g F p
    · have hd := PolarVolumeIntegration.polar_distance g (by omega) hc C hC F hF p (t, v) ht
      have hJ : t ∈ rayInterval g F p L v ↔ t < L :=
        ⟨fun h => h.1.2, fun h => ⟨⟨ht.1, h⟩, ht.2⟩⟩
      rw [show truncatedDensity g F p (t, v) = j v t from indicator_of_mem ht _]
      by_cases htl : t < L
      · rw [indicator_of_mem (hJ.mpr htl)]
        dsimp only [f, ψ, Function.comp_apply]
        rw [hd, heq, mul_comm (c t)]
      · rw [indicator_of_notMem (fun h => htl (hJ.mp h))]
        have hz := hφL (polarMap g F p (t, v)) (by simpa [metricBall, hd] using htl)
        simp [f, hz]
    · rw [show truncatedDensity g F p (t, v) = 0 from indicator_of_notMem ht _,
        mul_zero, indicator_of_notMem (fun h => ht ⟨h.1.1, h.2⟩)]
  have hGradientIntegral : Integrable gradientRayIntegral angular := by
    convert hder.integral_prod_right using 1
    funext v
    have hI : MeasurableSet (rayInterval g F p L v) := by
      rw [rayInterval_eq F p v hL]
      exact measurableSet_Ioo
    exact (integral_indicator hI).symm
  have hWeightIntegral : Integrable weightRayIntegral angular := hweighted.integral_prod_right
  have hRayComparison : ∀ v, -gradientRayIntegral v ≤ ((n - 1 : ℕ) : ℝ) * weightRayIntegral v := by
    intro v
    have h := (hray g hn hc C hC R hR F hF k hk p v L hL hLb (ψ v)
      (hdiff v).contDiffOn (fun t _ => hφ0 _)).2.2
    rw [hWeightRay]
    dsimp only [gradientRayIntegral]
    simp_rw [rayInterval_eq F p v hL, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    exact h
  have hmono := integral_mono hGradientIntegral.neg (hWeightIntegral.const_mul ((n - 1 : ℕ) : ℝ)) hRayComparison
  change (∫ v, -gradientRayIntegral v ∂angular) ≤ ∫ v, ((n - 1 : ℕ) : ℝ) * weightRayIntegral v ∂angular at hmono
  rw [integral_neg, integral_const_mul] at hmono
  exact hleft.symm ▸ hright.symm ▸ hmono

/-- C05.01 assembled from the weak-gradient, radial-integrability, and ray estimates. -/
theorem distributional_comparison_conditional
    (hex : Specs.Geo0701.PolarGradientTest.exists_weak_gradientType.{u})
    (hgrad : Specs.Geo0701.PolarGradientTest.integral_formulaType.{u})
    (hweight : Specs.Geo0701.RadialWeightIntegrable.integrableOn_ballType.{u})
    (hloc : Specs.Geo0701.RadialWeightIntegrable.locallyIntegrableOn_comparisonBallType.{u})
    (hray : Specs.Geo0701.RayInequality.rayInequalityType.{u}) :
    distributional_comparisonType.{u} := by
  intro n M _ _ S g hn hc C hC R hR k hk p
  let _ : MeasurableSpace M := borel M
  let U := comparisonBall g p k
  let μ := P202.CutNullData.volume g
  let c := comparisonCotangentValue k ∘ lengthDistance g p
  let m : ℝ := (n - 1 : ℕ)
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  obtain ⟨G, hG⟩ := hex S g hn hc p
  have hl : LocallyIntegrableOn c U μ := hloc S g hn hc C hC R hR k hk F hF p
  have htests := compare_tests hgrad hweight hray hn hc hC hR hk hF p hG
  refine ⟨hl, ?_, ⟨G, hG, htests⟩⟩
  refine ⟨hl.smul m, G, weakGradient_restrict le_top hG, ?_⟩
  intro φ hφ hφ0
  have hp0 : ∀ x, 0 ≤ φ.val x := by
    intro x
    by_cases hx : x ∈ U
    · exact hφ0 x hx
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2 h))]
  obtain ⟨hi, hj, hle⟩ := htests φ hφ hp0
  refine ⟨hi.integrableOn, ?_, ?_⟩
  · simpa only [mul_assoc] using (hj.const_mul m).integrableOn (s := (U : Set M))
  · have ha : ∀ x ∉ (U : Set M), testPairing g G φ x = 0 :=
      fun x hx => testPairing_eq_zero (fun h => hx (hφ.2 h))
    have hb : ∀ x ∉ (U : Set M), c x * φ.val x = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2 h)), mul_zero]
    change -(∫ x in (U : Set M), testPairing g G φ x ∂μ) ≤
      ∫ x in (U : Set M), (m * c x) * φ.val x ∂μ
    simp_rw [mul_assoc]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero ha, integral_const_mul,
      setIntegral_eq_integral_of_forall_compl_eq_zero hb]
    exact hle

end Geo0701.C0501

universe v8_closure_e4d7f814fe741408_u0
theorem _root_.«Geo0701».«C0501».«distributional_comparison» : _root_.«Specs».«Geo0701».«C0501».«distributional_comparisonType».{v8_closure_e4d7f814fe741408_u0} :=
  @_root_.«Geo0701».«C0501».«distributional_comparison_conditional».{v8_closure_e4d7f814fe741408_u0} (@_root_.«Geo0701».«PolarGradientTest».«exists_weak_gradient».{v8_closure_e4d7f814fe741408_u0}) (@_root_.«Geo0701».«PolarGradientTest».«integral_formula».{v8_closure_e4d7f814fe741408_u0}) (@_root_.«Geo0701».«RadialWeightIntegrable».«integrableOn_ball».{v8_closure_e4d7f814fe741408_u0}) (@_root_.«Geo0701».«RadialWeightIntegrable».«locallyIntegrableOn_comparisonBall».{v8_closure_e4d7f814fe741408_u0}) (@_root_.«Geo0701».«RayInequality».«rayInequality».{v8_closure_e4d7f814fe741408_u0})

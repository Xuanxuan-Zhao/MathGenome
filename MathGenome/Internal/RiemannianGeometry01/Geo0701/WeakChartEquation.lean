import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakChartEquation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricEllipticity
import MathGenome.Internal.LinearPDE.P201.Elliptic.InteriorH2
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus

import MathGenome.Internal.RiemannianGeometry01.Geo0701.MetricEllipticity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakGradientField
noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData P202.MetricData
open Geo0701.WeakLaplacianSpec
open P201Specs (Space Domain H Test domainMeasure hUnderlying hFirstDerivative hGradient
  distributionDerivative regularDistribution)
open P201Specs.InteriorH2
open scoped NNReal ENNReal InnerProductSpace Topology

namespace Geo0701.WeakChartEquation

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem continuousOn_of_locallyLipschitz [PreconnectedSpace M]
    {g : RiemannianMetric S} {U : Opens M} {f : M → ℝ}
    (hf : locallyLipschitz g U f) : ContinuousOn f U := by
  intro p hp
  obtain ⟨V, hpV, _, C, hC⟩ := hf p hp
  apply ContinuousAt.continuousWithinAt
  apply (Metric.nhds_basis_ball.tendsto_right_iff).mpr
  intro ε hε
  have hd : ContinuousAt (fun q => P202.CompleteExponentialData.lengthDistance g q p) p :=
    P202.Geometry.CompleteExponentialMinimizers.lengthDistance_continuous g |>.continuousAt.comp
      (continuous_id.prodMk continuous_const).continuousAt
  have hd0 : P202.CompleteExponentialData.lengthDistance g p p = 0 :=
    P202.Geometry.CompleteExponentialMinimizers.lengthDistance_self g p
  have hb : ∀ᶠ q in 𝓝 p, (C : ℝ) * P202.CompleteExponentialData.lengthDistance g q p < ε :=
    ((continuousAt_const.mul hd).eventually_lt continuousAt_const) (by simpa [hd0] using hε)
  filter_upwards [V.isOpen.mem_nhds hpV, hb] with q hq hq'
  exact ((Real.dist_eq _ _).le.trans (hC q hq p hpV)).trans_lt hq'

private def covectorComponent (g : RiemannianMetric S)
    (G : (p : M) → TangentSpace S p) (c : TangentIndex S) (j : Fin n) (x : Space n) : ℝ :=
  pairing g ((chart c).symm x) (G ((chart c).symm x))
    (P202.LeviCivitaData.coordinateVector c j ((chart c).symm x))

private theorem exists_representative [PreconnectedSpace M]
    (bounds : WeakGradientFieldSpec.component_boundsType.{u})
    {g : RiemannianMetric S} {U : Opens M} {f : M → ℝ} {G : (p : M) → TangentSpace S p}
    (hn : 1 ≤ n) (hf : locallyLipschitz g U f) (hG : isWeakGradient g U f G)
    (c : TangentIndex S) (V : Domain n) (hV : RelativelyCompactIn V (chartDomain c U)) :
    ∃ v : H ℝ V 1, (hUnderlying V 1 v : Space n → ℝ) =ᵐ[domainMeasure V]
      (f ∘ (chart c).symm) ∧ ∀ j,
        (hFirstDerivative v j : Space n → ℝ) =ᵐ[domainMeasure V] covectorComponent g G c j := by
  let w := f ∘ (chart c).symm
  have hsub : V ≤ chartDomain c U := subset_closure.trans hV.2
  have hw : ContinuousOn w (chartDomain c U) :=
    (continuousOn_of_locallyLipschitz hf).comp
      ((chart c).symm.continuousOn.mono inter_subset_left) (fun _ hx => hx.2)
  have : IsFiniteMeasure (domainMeasure V) := ⟨by
    rw [domainMeasure, Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt (hV.1.measure_lt_top (μ := volume))⟩
  obtain ⟨C, hC⟩ := hV.1.exists_bound_of_continuousOn (hw.mono hV.2)
  have hw2 : MemLp w 2 (domainMeasure V) :=
    MemLp.of_bound ((hw.mono hsub).aestronglyMeasurable V.isOpen.measurableSet) C
      ((ae_restrict_mem V.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))
  have hd2 (j : Fin n) : MemLp (covectorComponent g G c j) 2 (domainMeasure V) :=
    (bounds g U f G hn hf hG c V hV j).2.2.1
  have hwR : regularDistribution V (hw2.toLp w) = regularDistribution V w :=
    (P102.U4.regular_injectivity n ℝ V _ _
      (P102.U4.domainLp_locallyIntegrable V 2 _)
      ((hG c).1.mono_set hsub)).mpr hw2.coeFn_toLp
  have hdR (j : Fin n) :
      regularDistribution V ((hd2 j).toLp _) = regularDistribution V (covectorComponent g G c j) :=
    (P102.U4.regular_injectivity n ℝ V _ _
      (P102.U4.domainLp_locallyIntegrable V 2 _)
      (((hG c).2 j).2.1.mono_set hsub)).mpr (hd2 j).coeFn_toLp
  obtain ⟨v, hv, hdv⟩ := P201.InteriorH2.h1FromWeakDerivatives V (hw2.toLp w)
    (fun j => (hd2 j).toLp _) (fun j => by
      change distributionDerivative {j} (regularDistribution V (hw2.toLp w)) =
        regularDistribution V ((hd2 j).toLp _) 
      rw [hwR, hdR j]
      exact P102.U4.DifferenceQuotient.weak_derivative_restrict hsub
        (hG c).1 ((hG c).2 j).2.1 ((hG c).2 j).2.2)
  refine ⟨v, ?_, fun j => ?_⟩
  · rw [hv]
    exact hw2.coeFn_toLp
  · change (P201.hFirstDerivative v j : Space n → ℝ) =ᵐ[domainMeasure V] _
    rw [hdv j]
    exact (hd2 j).coeFn_toLp

/-- Local H¹ classes obtained from the weak-gradient construction and component bounds. -/
theorem locallyH1_conditional (existsGradient : WeakGradientFieldSpec.exists_weak_gradientType.{u})
    (bounds : WeakGradientFieldSpec.component_boundsType.{u}) :
    WeakChartEquationSpec.LocallyH1Statement.{u} := by
  intro n M _ S _ g U f c hn hf V hV
  obtain ⟨G, hG, _⟩ := existsGradient g U f hn hf
  obtain ⟨v, hv, _⟩ := exists_representative bounds hn hf hG c V hV
  exact ⟨v, hv⟩


private theorem chart_source (c : TangentIndex S) : (chart c).source = c.val.source := rfl

private theorem coordinateDerivative_test (c : TangentIndex S)
    (V : Domain n) (ψ : Test ℝ V) (φ : GlobalSmooth S)
    (hφ : EqOn φ.val (ψ ∘ chart c) (chart c).source)
    {x : Space n} (hx : x ∈ (chart c).target) (i : Fin n) :
    P202.ScalarData.coordinateDerivative c i φ.val ((chart c).symm x) =
      fderiv ℝ (⇑ψ) x (P201Specs.coordinate n i) := by
  let p := (chart c).symm x
  let L : Euclidean n ≃L[ℝ] Space n := (PiLp.continuousLinearEquiv 2 ℝ _).symm
  have hp : p ∈ c.val.source := chart_source c ▸ (chart c).map_target hx
  have hp' : chart c p = x := (chart c).right_inv hx
  have hF : ContDiff ℝ (⊤ : ℕ∞) (⇑ψ ∘ L) :=
    ψ.contDiff.comp L.toContinuousLinearMap.contDiff
  have he : (fun q => (ψ ∘ L) (c.val q).val) =ᶠ[𝓝 p] φ.val := by
    filter_upwards [c.val.open_source.mem_nhds hp] with q hq
    exact (hφ (chart_source c ▸ hq)).symm
  have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp φ.property p
  have hv := P202.Geometry.GreenDivergenceCore.coordinateDerivative_ambient c p hp i
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs) (ψ ∘ L) univ isOpen_univ
      (mem_univ _) hF.contDiffOn he
  rw [hv]
  change (fderiv ℝ (⇑ψ ∘ ⇑L.toContinuousLinearMap) (c.val p).val) (Pi.single i 1) = _
  rw [fderiv_comp _ (ψ.contDiff.differentiable (by simp)).differentiableAt
    L.toContinuousLinearMap.differentiableAt, L.toContinuousLinearMap.fderiv]
  · change fderiv ℝ (⇑ψ) (chart c p) (L (Pi.single i 1)) = _
    rw [hp']
    congr 1
    apply WithLp.ofLp_injective
    ext j
    simp [L, P201Specs.coordinate, P102.U4.coordinateVector,
      EuclideanSpace.basisFun_apply]

private theorem extend_test (U : Opens M) (c : TangentIndex S) (V : Domain n)
    (hV : V ≤ chartDomain c U) (ψ : Test ℝ V) :
    ∃ φ : GlobalSmooth S, isTest U φ ∧ tsupport φ.val ⊆ (chart c).source ∩ U ∧
      EqOn φ.val (ψ ∘ chart c) (chart c).source ∧
      ((∀ x, 0 ≤ ψ x) → ∀ p, 0 ≤ φ.val p) := by
  classical
  let K := (chart c).symm '' tsupport (⇑ψ)
  have ht : tsupport (⇑ψ) ⊆ (chart c).target :=
    fun _ hx => (hV (ψ.tsupport_subset hx)).1
  have hK : IsCompact K := ψ.hasCompactSupport.isCompact.image_of_continuousOn
    ((chart c).symm.continuousOn.mono ht)
  have : T2Space M := S.topologicalManifold.hausdorff
  have hKs : K ⊆ (chart c).source ∩ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(chart c).map_target (ht hx), (hV (ψ.tsupport_subset hx)).2⟩
  let f : M → ℝ := (chart c).source.indicator (ψ ∘ chart c)
  have hsupport : Function.support f ⊆ K := by
    intro p hp
    by_cases hs : p ∈ (chart c).source
    · refine ⟨chart c p, subset_tsupport _ ?_, (chart c).left_inv hs⟩
      simpa [f, hs] using hp
    · simp [f, hs] at hp
  have hts : tsupport f ⊆ K := closure_minimal hsupport hK.isClosed
  have hsm (p : M) : SmoothManifolds.PartitionData.ScalarContDiffAt
      (⊤ : ℕ∞) S.smoothStructure.val f p := by
    by_cases hp : p ∈ c.val.source
    · apply SmoothManifolds.scalarContDiffAt_of_chart S.smoothStructure.property.1
        c.property hp
      let L : Euclidean n ≃L[ℝ] Space n := (PiLp.continuousLinearEquiv 2 ℝ _).symm
      refine ⟨univ, isOpen_univ, mem_univ _, ⇑ψ ∘ L,
        (ψ.contDiff.comp L.toContinuousLinearMap.contDiff).contDiffOn, ?_⟩
      filter_upwards [c.val.open_source.mem_nhds hp] with q hq
      change ψ (chart c q) = (chart c).source.indicator (ψ ∘ chart c) q
      exact (indicator_of_mem (show q ∈ (chart c).source from chart_source c ▸ hq) (ψ ∘ chart c)).symm
    · have hpK : p ∉ K := fun h => hp (chart_source c ▸ (hKs h).1)
      have hzero : f =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq
        exact Function.notMem_support.mp (fun h => hq (hsupport h))
      apply SmoothManifolds.ScalarContDiffAt.congr _ hzero.symm
      exact (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
        (0 : GlobalSmooth S).property p
  refine ⟨⟨f, (SmoothManifolds.mem_globalSmoothAlgebra_iff S f).mpr hsm⟩,
    ⟨hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans (hKs.trans inter_subset_right)⟩,
    hts.trans hKs, fun _ hp => indicator_of_mem hp _, ?_⟩
  intro hψ p
  change 0 ≤ (chart c).source.indicator (ψ ∘ chart c) p
  by_cases hp : p ∈ (chart c).source <;> simp [hp, hψ]


private theorem testPairing_eq_zero_off_support (g : RiemannianMetric S)
    (G : (p : M) → TangentSpace S p) (φ : GlobalSmooth S) (p : M)
    (hp : p ∉ tsupport φ.val) : testPairing g G φ p = 0 := by
  let zeroSmooth : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) 0
  have he : φ.val =ᶠ[𝓝 p] zeroSmooth.val := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hp] with q hq
    have hz : φ.val q = 0 := Function.notMem_support.mp (fun h => hq (subset_tsupport _ h))
    exact hz
  have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp φ.property p
  unfold testPairing
  rw [show pairing g p (G p) ((P202.ScalarData.gradient g φ).val p) =
    pairing g p ((P202.ScalarData.gradient g φ).val p) (G p) from g.symmetric p _ _, P202.Geometry.ScalarCalculus.gradient_pairing,
    P202.Geometry.ScalarCalculus.scalarDerivative_congr
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs) he]
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative _ zeroSmooth _ EventuallyEq.rfl]
  change (G p).val (SmoothManifolds.globalToGerm S p (algebraMap ℝ (GlobalSmooth S) 0)) = 0
  rw [(SmoothManifolds.globalToGerm S p).commutes]
  exact SmoothManifolds.derivation_kills_constants _ _ _

private theorem integral_on_chart (g : RiemannianMetric S) (c : TangentIndex S)
    (F : M → ℝ) (hF : Function.support F ⊆ (chart c).source)
    (hInt : Integrable[borel M] F (P202.CutNullData.volume g)) :
    (∫ p, F p ∂P202.CutNullData.volume g) =
      ∫ x in (chart c).target, chartDensity g c x * F ((chart c).symm x)
        ∂P201Specs.spatialMeasure n := by
  classical
  let : MeasurableSpace M := borel M
  obtain ⟨μ, hreg, hfin, hrep, hformula⟩ :=
    P202.Geometry.RiemannianVolume.measure_chart_exists g
  have hμ : μ = P202.CutNullData.volume g :=
    (P202.Geometry.RiemannianVolume.measure_representation_exists g).choose_spec.2
      μ ⟨hreg, hfin, hrep⟩
  let K := (tangentStructure S).fiberCoordinates
  have hint := (hformula K c.val c.property).2 F (hμ ▸ hInt) (chart_source c ▸ hF)
  rw [hμ] at hint
  rw [hint, ← integral_indicator (chart c).open_target.measurableSet]
  let L : Euclidean n ≃ₜ Space n := (PiLp.homeomorph 2 _).symm
  have hL : MeasurePreserving L := PiLp.volume_preserving_toLp _
  rw [← hL.integral_comp L.measurableEmbedding]
  congr 1
  ext x
  let y : ModelSpace n .euclidean := ⟨x, Set.mem_univ x⟩
  have he : ((chart c).symm (L x)) = c.val.symm y := rfl
  have ht : L x ∈ (chart c).target ↔ y ∈ c.val.target := Iff.rfl
  unfold P202.VolumeData.chartIntegrand SmoothManifolds.LocalIntegrationData.extendModel
  rw [dite_eq_left (show x ∈ modelSet n .euclidean from Set.mem_univ x)]
  change (if hy : y ∈ c.val.target then _ else 0) = _
  by_cases hy : y ∈ c.val.target
  · rw [dite_eq_left hy, indicator_of_mem (ht.mpr hy), P202.Geometry.GreenDivergenceCore.CoordinateForms.gramMatrix_eq_metricMatrix]
    change F (c.val.symm y) * Real.sqrt (P202.LeviCivitaData.metricMatrix g c (c.val.symm y)).det =
      Real.sqrt (P202.LeviCivitaData.metricMatrix g c ((chart c).symm (L x))).det *
        F ((chart c).symm (L x))
    rw [he, mul_comm]
  · rw [dite_eq_right hy, indicator_of_notMem (mt ht.mp hy)]


private theorem pairing_in_coordinates (matrixPairing : MetricEllipticitySpec.PairingStatement)
    (g : RiemannianMetric S) (G : (p : M) → TangentSpace S p) (c : TangentIndex S)
    (V : Domain n) (ψ : Test ℝ V) (φ : GlobalSmooth S)
    (hφ : EqOn φ.val (ψ ∘ chart c) (chart c).source) {x : Space n}
    (hx : x ∈ (chart c).target) :
    chartDensity g c x * testPairing g G φ ((chart c).symm x) =
      inner ℝ (coefficientOperator g c x (WithLp.toLp 2 (fun j => covectorComponent g G c j x)))
        (P201Specs.gradient ψ x) := by
  let p := (chart c).symm x
  let B := P202.ConnectionData.tangentBundle S
  have hp : p ∈ B.baseSet c := by
    rw [show B.baseSet c = c.val.source from (tangentRealization S).baseSet c]
    exact chart_source c ▸ (chart c).map_target hx
  let e := B.fiberCoordinates c p hp
  let basis := (Pi.basisFun ℝ (Fin n)).map e.symm
  let H := (P202.ScalarData.gradient g φ).val p
  have hb (i : Fin n) : basis i = P202.LeviCivitaData.coordinateVector c i p := by
    simp only [basis, e, B, Module.Basis.map_apply, Pi.basisFun_apply,
      P202.LeviCivitaData.coordinateVector, SmoothManifolds.BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply]
  have hh : H = ∑ i, (e H) i • P202.LeviCivitaData.coordinateVector c i p := by
    have h := basis.sum_equivFun H
    change ∑ i, ((Pi.basisFun ℝ (Fin n)).equivFun (e H)) i • basis i = H at h
    simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, hb] using h.symm
  let A := P202.LeviCivitaData.metricMatrix g c p
  have hs : A.IsSymm := by
    exact P202.Geometry.ScalarCalculus.metric_matrix_symmetry g c p
  have hsym (i j : Fin n) : A⁻¹ i j = A⁻¹ j i := hs.inv.apply j i
  have hcoeff (i : Fin n) :
      (e H) i = ∑ j, A⁻¹ i j * P201Specs.gradient ψ x j := by
    have hc := P202.Geometry.ScalarCalculus.gradient_coordinate_formula g φ c ⟨p, hp⟩ i
    change (e H) i = ∑ j, A⁻¹ i j *
      P202.ScalarData.coordinateDerivative c j φ.val ((chart c).symm x) at hc
    rw [hc]
    apply Finset.sum_congr rfl
    intro j _
    rw [coordinateDerivative_test c V ψ φ hφ hx j]
  change chartDensity g c x * pairing g p (G p) H = _
  rw [show coefficientOperator g c x = P201Specs.Dirichlet.matrixOperator
    (coefficientMatrix g c x) from rfl, matrixPairing]
  conv_lhs => rw [hh]
  simp only [map_sum, map_smul, smul_eq_mul,
    hcoeff, coefficientMatrix, Matrix.smul_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change chartDensity g c x * (A⁻¹ j i * _ * _) = chartDensity g c x * A⁻¹ i j * _ * _
  rw [hsym j i]
  unfold covectorComponent
  ring

private theorem chart_energy
    (matrixPairing : MetricEllipticitySpec.PairingStatement)
    (bounds : WeakGradientFieldSpec.component_boundsType.{u}) :
    WeakChartEquationSpec.CoordinateIdentityStatement.{u} := by
  intro n M _ S _ g U f G c
  let : MeasurableSpace M := borel M
  intro hn hf hG V hV v hv ψ φ hφsupp hφ hInt
  let : BorelSpace M := ⟨rfl⟩
  let F := testPairing g G φ
  let μ := P202.CutNullData.volume g
  let W := fun x => inner ℝ (coefficientOperator g c x
    (WithLp.toLp 2 (fun j => covectorComponent g G c j x))) (P201Specs.gradient ψ x)
  have hzero : ∀ p, p ∉ tsupport φ.val → F p = 0 :=
    testPairing_eq_zero_off_support g G φ
  have hF : Function.support F ⊆ (chart c).source := fun p hp =>
    (hφsupp (by by_contra hh; exact hp (hzero p hh))).1
  have hzeroU : ∀ p, p ∉ (U : Set M) → F p = 0 :=
    fun p hp => hzero p (fun h => hp (hφsupp h).2)
  have hFint : Integrable F μ := by
    have hind : (U : Set M).indicator F = F := by
      ext p
      by_cases hp : p ∈ (U : Set M) <;> simp [hp, hzeroU]
    rw [← hind]
    exact (integrable_indicator_iff U.isOpen.measurableSet).mpr hInt
  have hVt : (V : Set (Space n)) ⊆ (chart c).target :=
    fun x hx => (hV.2 (subset_closure hx)).1
  calc
    (∫ p in (U : Set M), F p ∂μ) = ∫ p, F p ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU
    _ = ∫ x in (chart c).target, chartDensity g c x * F ((chart c).symm x)
            ∂P201Specs.spatialMeasure n := integral_on_chart g c F hF hFint
    _ = ∫ x in (chart c).target, W x ∂P201Specs.spatialMeasure n :=
      setIntegral_congr_fun (chart c).open_target.measurableSet
        (fun _ hx => pairing_in_coordinates matrixPairing g G c V ψ φ hφ hx)
    _ = ∫ x in V, W x ∂P201Specs.spatialMeasure n := by
      have hW (x : Space n) (hx : x ∉ (V : Set (Space n))) : W x = 0 := by
        have hd : fderiv ℝ (⇑ψ) x = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun h => hx (ψ.tsupport_subset h))
        have hz : P201Specs.gradient ψ x = 0 := by
          apply WithLp.ofLp_injective
          ext i
          change fderiv ℝ (⇑ψ) x (P201Specs.coordinate n i) = 0
          simp [hd]
        simp [W, hz]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hW x (fun hy => hx (hVt hy)))).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero hW).symm
    _ = ∫ x in V, inner ℝ (coefficientOperator g c x (hGradient v x)) (P201Specs.gradient ψ x) := by
      obtain ⟨w, hw, hdw⟩ := exists_representative bounds hn hf hG c V hV
      have h : v = w :=
        P201.hilbertUnderlyingInjective V 1 (MeasureTheory.Lp.ext (hv.trans hw.symm))
      subst w
      have hd := ae_all_iff.mpr hdw
      apply integral_congr_ae
      filter_upwards [P201.InteriorH2.hGradient_ae v, hd] with x hx hx'
      dsimp only [W]
      rw [hx]
      simp_rw [hx']

/-- The Riemannian energy pairing in coordinates, including the volume density. -/
theorem coordinateIdentity_conditional
    (matrixPairing : MetricEllipticitySpec.PairingStatement)
    (bounds : WeakGradientFieldSpec.component_boundsType.{u}) :
    WeakChartEquationSpec.CoordinateIdentityStatement.{u} :=
  chart_energy matrixPairing bounds


/-- A distributionally harmonic function solves the local P201 weak equation. -/
theorem harmonic_conditional (matrixPairing : MetricEllipticitySpec.PairingStatement)
    (bounds : WeakGradientFieldSpec.component_boundsType.{u}) :
    WeakChartEquationSpec.HarmonicStatement.{u} := by
  intro n M _ S _ g U f c hn hf hΔ V hV v hv ψ
  obtain ⟨_, G, hG, hΔ⟩ := hΔ
  obtain ⟨φ, ht, hts, he, _⟩ := extend_test U c V (subset_closure.trans hV.2) ψ
  obtain ⟨hInt, _, hEq⟩ := hΔ φ ht
  have h := chart_energy matrixPairing bounds g U f G c hn hf hG V hV v hv ψ φ hts he hInt
  change (∫ x in V, inner ℝ (coefficientOperator g c x (hGradient v x))
    (P201Specs.gradient ψ x)) = _
  rw [← h]
  have hz : -(∫ p in (U : Set M), testPairing g G φ p ∂P202.CutNullData.volume g) = 0 := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hEq
  simp [neg_eq_zero.mp hz]

/-- The negative distributional Laplacian gives the nonnegative test energy. -/
theorem superharmonic_conditional (matrixPairing : MetricEllipticitySpec.PairingStatement)
    (bounds : WeakGradientFieldSpec.component_boundsType.{u}) :
    WeakChartEquationSpec.SuperharmonicStatement.{u} := by
  intro n M _ S _ g U f c hn hf hΔ V hV v hv ψ hψ
  obtain ⟨_, G, hG, hΔ⟩ := hΔ
  obtain ⟨φ, ht, hts, he, hp⟩ := extend_test U c V (subset_closure.trans hV.2) ψ
  obtain ⟨hInt, _, hLe⟩ := hΔ φ ht (fun p _ => hp hψ p)
  have h := chart_energy matrixPairing bounds g U f G c hn hf hG V hV v hv ψ φ hts he hInt
  have hz : -(∫ p in (U : Set M), testPairing g G φ p ∂P202.CutNullData.volume g) ≤ 0 := by
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hLe
  have henergy :
      (∫ x in V, inner ℝ (coefficientOperator g c x (hGradient v x)) (P201Specs.gradient ψ x)) =
        P201Specs.WeakComparison.testEnergy V (coefficientMatrix g c) 0 v ψ := by
    apply integral_congr_ae
    filter_upwards [P201.InteriorH2.hGradient_ae v] with x hx
    rw [hx]
    change inner ℝ (P201Specs.Dirichlet.matrixOperator (coefficientMatrix g c x) _)
      (P201Specs.gradient ψ x) = _
    rw [matrixPairing]
    simp
  change 0 ≤ P201Specs.WeakComparison.testEnergy V (coefficientMatrix g c) 0 v ψ
  rw [← henergy, ← h]
  exact neg_nonpos.mp hz

end Geo0701.WeakChartEquation

universe v8_closure_afb866391305e09d_u0
theorem _root_.«Geo0701».«WeakChartEquation».«coordinateIdentity» : _root_.«Geo0701».«WeakChartEquationSpec».«CoordinateIdentityStatement».{v8_closure_afb866391305e09d_u0} :=
  @_root_.«Geo0701».«WeakChartEquation».«coordinateIdentity_conditional».{v8_closure_afb866391305e09d_u0} (@_root_.«Geo0701».«MetricEllipticity».«matrixPairing») (@_root_.«Geo0701».«WeakGradientField».«component_bounds».{v8_closure_afb866391305e09d_u0})
theorem _root_.«Geo0701».«WeakChartEquation».«harmonic» : _root_.«Geo0701».«WeakChartEquationSpec».«HarmonicStatement».{v8_closure_afb866391305e09d_u0} :=
  @_root_.«Geo0701».«WeakChartEquation».«harmonic_conditional».{v8_closure_afb866391305e09d_u0} (@_root_.«Geo0701».«MetricEllipticity».«matrixPairing») (@_root_.«Geo0701».«WeakGradientField».«component_bounds».{v8_closure_afb866391305e09d_u0})
theorem _root_.«Geo0701».«WeakChartEquation».«locallyH1» : _root_.«Geo0701».«WeakChartEquationSpec».«LocallyH1Statement».{v8_closure_afb866391305e09d_u0} :=
  @_root_.«Geo0701».«WeakChartEquation».«locallyH1_conditional».{v8_closure_afb866391305e09d_u0} (@_root_.«Geo0701».«WeakGradientField».«exists_weak_gradient».{v8_closure_afb866391305e09d_u0}) (@_root_.«Geo0701».«WeakGradientField».«component_bounds».{v8_closure_afb866391305e09d_u0})
theorem _root_.«Geo0701».«WeakChartEquation».«superharmonic» : _root_.«Geo0701».«WeakChartEquationSpec».«SuperharmonicStatement».{v8_closure_afb866391305e09d_u0} :=
  @_root_.«Geo0701».«WeakChartEquation».«superharmonic_conditional».{v8_closure_afb866391305e09d_u0} (@_root_.«Geo0701».«MetricEllipticity».«matrixPairing») (@_root_.«Geo0701».«WeakGradientField».«component_bounds».{v8_closure_afb866391305e09d_u0})

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDriving
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainVelocity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPoissonMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open D12Complex.PoissonHarmonic (complexKernel)
open private chain_transition_data chain_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private complex_radial_formula complex_poisson_real radial_test_limit radialRadius
  radialRadius_pos radialRadius_lt_one scaled_mem_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPoissonMeasure

abbrev chainArcMeasure : Specs.YeChenExp.CDriving.chainArcMeasure_type :=
  Specs.YeChenExp.CDriving.chainArcMeasure

private def stepSize (n : ℕ) : ℝ := 1 / (n + 1)

private theorem stepSize_pos (n : ℕ) : 0 < stepSize n := Nat.one_div_pos_of_nat

private theorem stepSize_tendsto : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem arc_herglotz {z : ℂ} (hz : z ∈ unitDisk) :
    (∫ ξ : Circle, complexKernel z ξ ∂circleArcMeasure) = 1 := by
  have h := complex_radial_formula (p := fun _ => (1 : ℂ))
    ⟨Metric.isOpen_ball, fun _ _ => differentiableAt_const _⟩ rfl
    (r := 1 / 2) (by norm_num) (by norm_num) hz
  simpa using h.symm

/-- Radial Poisson smoothing recovers the integrals of continuous circle tests. -/
private theorem driving_weakly_measurable {p : ℝ → ℂ → ℂ} {μ : ℝ → ProbabilityMeasure Circle}
    (hp : ∀ K, HolomorphicOn unitDisk (p K))
    (hm : ∀ z ∈ unitDisk, Measurable (fun K => p K z))
    (hr : ∀ K z, z ∈ unitDisk → p K z = ∫ ξ : Circle, complexKernel z ξ ∂(μ K : Measure Circle))
    (f : Circle → ℝ) (hf : Continuous f) :
    Measurable (fun K => ∫ ξ, f ξ ∂(μ K : Measure Circle)) := by
  let w (n : ℕ) (ξ : Circle) := (radialRadius n : ℂ) * (ξ : ℂ)
  have hw (n : ℕ) (ξ : Circle) : w n ξ ∈ unitDisk :=
    scaled_mem_disk (radialRadius_pos n).le (radialRadius_lt_one n) ξ
  let a (n : ℕ) (K : ℝ) := ∫ ξ : Circle, f ξ * (p K (w n ξ)).re ∂circleArcMeasure
  apply measurable_of_tendsto_metrizable (f := a)
  · intro n
    have hcont (K : ℝ) : Continuous fun ξ : Circle => f ξ * (p K (w n ξ)).re := by
      refine hf.mul (Complex.continuous_re.comp ?_)
      exact (show ContinuousOn (p K) unitDisk from fun z hz =>
        ((hp K).2 z hz).continuousAt.continuousWithinAt).comp_continuous
          (continuous_const.mul continuous_subtype_val) (hw n)
    have hmeas (ξ : Circle) : Measurable fun K => f ξ * (p K (w n ξ)).re :=
      measurable_const.mul (Complex.continuous_re.measurable.comp (hm _ (hw n ξ)))
    have h := (measurable_uncurry_of_continuous_of_measurable hcont hmeas).stronglyMeasurable
    exact (h.integral_prod_left (μ := circleArcMeasure)).measurable
  · rw [tendsto_pi_nhds]
    intro K
    refine (radial_test_limit (μ K : Measure Circle) f hf).congr fun n => ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun ξ => by
      change f ξ * (∫ η, circlePoissonKernel (w n ξ) η ∂(μ K : Measure Circle)) =
        f ξ * (p K (w n ξ)).re
      rw [hr K _ (hw n ξ), complex_poisson_real _ (hw n ξ)]

/-- Continuous tests give measurable evaluations of closed sets by approximation,
and closed sets generate the Borel sigma-algebra. -/
private theorem driving_measure_measurable {μ : ℝ → ProbabilityMeasure Circle}
    (hweak : ∀ f : Circle → ℝ, Continuous f → Measurable (fun K => ∫ ξ, f ξ ∂(μ K : Measure Circle))) :
    Measurable (fun K => (μ K : Measure Circle)) := by
  let m : ℝ → Measure Circle := fun K => μ K
  have (K : ℝ) : IsProbabilityMeasure (m K) := inferInstanceAs (IsProbabilityMeasure (μ K : Measure Circle))
  change Measurable m
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
  intro F hF
  change IsClosed F at hF
  have hm : Measurable (fun K => (m K).real F) := by
    apply measurable_of_tendsto_metrizable
      (f := fun n K => ∫ ξ : Circle, (thickenedIndicator (stepSize_pos n) F ξ : ℝ) ∂m K)
    · intro n
      exact hweak _ (NNReal.continuous_coe.comp (thickenedIndicator (stepSize_pos n) F).continuous)
    · exact tendsto_pi_nhds.mpr fun K =>
        tendsto_integral_thickenedIndicator_of_isClosed (m K) hF stepSize_pos stepSize_tendsto
  simpa only [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hm.ennreal_ofReal

private theorem initial_transition_holomorphic {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U)
    {K : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) :
    HolomorphicOn unitDisk (chainInitialTransition U K) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (chainEndTime Ω) := ⟨le_rfl, hK.1.trans hK.2⟩
  exact (chain_transition_data (hU.2.1 0 h0).1 (hU.2.1 K hK).1 (hU.1 h0 hK hK.1)).1

private theorem initial_transition_deriv_ne_zero {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U)
    {K : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) {z : ℂ} (hz : z ∈ unitDisk) :
    deriv (chainInitialTransition U K) z ≠ 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 (chainEndTime Ω) := ⟨le_rfl, hK.1.trans hK.2⟩
  have p0 := chain_pair (hU.2.1 0 h0).1
  have pK := chain_pair (hU.2.1 K hK).1
  have hm : chainInverseChart U K z ∈ U 0 :=
    hU.1 h0 hK hK.1 (pK.2.2.1 hz)
  have nonzero {a b : ℂ} (hab : a * b = 1) : b ≠ 0 := fun hb => by simp [hb] at hab
  change deriv (chainChart U 0 ∘ chainInverseChart U K) z ≠ 0
  rw [deriv_comp z (p0.2.1.2 _ hm) (pK.1.2 z hz)]
  have q0 : BiholomorphicPair (U 0) unitDisk (chainChart U 0) (chainInverseChart U 0) :=
    ⟨p0.2.1, p0.1, p0.2.2.2.1, p0.2.2.1, p0.2.2.2.2.2, p0.2.2.2.2.1⟩
  exact mul_ne_zero (nonzero (pair_deriv_mul q0 hm)) (nonzero (pair_deriv_mul pK hz))

private theorem velocity_measurable {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {E : Set ℝ} (hE : MeasurableSet E) (hEI : E ⊆ Ioo 0 (chainEndTime Ω))
    {p V : ℝ → ℂ → ℂ}
    (hp0 : ∀ K, p K 0 = 1) (hpout : ∀ K ∉ E, p K = fun _ => 1)
    (hrel : ∀ K ∈ E, ∀ z ∈ unitDisk,
      V K z = -(z * deriv (chainInitialTransition U K) z * p K z))
    (hV : ∀ K ∈ E, TendstoLocallyUniformlyOn
      (fun t : ℝ => fun z => (chainInitialTransition U t z - chainInitialTransition U K z) /
        (↑(t - K) : ℂ)) (V K) (𝓝[≠] K) unitDisk)
    {z : ℂ} (hz : z ∈ unitDisk) : Measurable (fun K => p K z) := by
  classical
  by_cases hz0 : z = 0
  · subst z
    simp only [hp0]
    exact measurable_const
  let J := chainEndTime Ω
  let H := chainInitialTransition U
  let Hbar (K : ℝ) (w : ℂ) := if K ∈ Icc 0 J then H K w else 0
  have hbar (w : ℂ) (hw : w ∈ unitDisk) : Measurable fun K => Hbar K w := by
    obtain ⟨C, hC⟩ := chainInitialTransition_lipschitz hΩ hU
      {w} isCompact_singleton (singleton_subset_iff.mpr hw)
    have hc := (hC w (mem_singleton w)).continuousOn
    exact hc.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have htime (K : ℝ) : Tendsto (fun i => K + stepSize i) atTop (𝓝 K) := by
    simpa using (tendsto_const_nhds (x := K)).add stepSize_tendsto
  have hshift (K : ℝ) : Tendsto (fun i => K + stepSize i) atTop (𝓝[≠] K) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨htime K, Eventually.of_forall fun i => ?_⟩
    exact ne_of_gt (lt_add_of_pos_right K (stepSize_pos i))
  have hVmeas : Measurable (E.indicator fun K => V K z) := by
    let q (i : ℕ) (K : ℝ) :=
      (Hbar (K + stepSize i) z - Hbar K z) / (↑(K + stepSize i - K) : ℂ)
    apply measurable_of_tendsto_metrizable (f := fun i => E.indicator (q i))
    · intro i
      apply Measurable.indicator _ hE
      have ht : Measurable (fun K : ℝ => K + stepSize i) := measurable_id.add_const _
      exact (((hbar z hz).comp ht).sub (hbar z hz)).div
        (Complex.continuous_ofReal.measurable.comp (ht.sub measurable_id))
    · rw [tendsto_pi_nhds]
      intro K
      by_cases hK : K ∈ E
      · simp only [indicator_of_mem hK]
        refine (((hV K hK).tendsto_at hz).comp (hshift K)).congr' ?_
        filter_upwards [(htime K).eventually (isOpen_Ioo.mem_nhds (hEI hK))] with i hi
        have hit : K + stepSize i ∈ Icc 0 J := Ioo_subset_Icc_self hi
        have hKt : K ∈ Icc 0 J := Ioo_subset_Icc_self (hEI hK)
        simp only [q, Hbar, Function.comp_apply, ite_eq_left hit, ite_eq_left hKt, H]
      · simp only [indicator_of_notMem hK]
        exact tendsto_const_nhds
  let dz (i : ℕ) := z + (stepSize i : ℂ)
  have hdz : Tendsto dz atTop (𝓝 z) := by
    simpa [dz] using (tendsto_const_nhds (x := z)).add
      (Complex.continuous_ofReal.continuousAt.tendsto.comp stepSize_tendsto)
  let w (i : ℕ) := if dz i ∈ unitDisk then dz i else z
  have hw (i : ℕ) : w i ∈ unitDisk := by
    dsimp [w]
    split <;> assumption
  have hwev : ∀ᶠ i in atTop, w i = dz i :=
    (hdz.eventually (Metric.isOpen_ball.mem_nhds hz)).mono fun i hi => ite_eq_left hi
  have hwlim : Tendsto w atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hdz.congr' (hwev.mono fun _ h => h.symm), ?_⟩
    filter_upwards [hwev] with i hi
    simp [hi, dz, (stepSize_pos i).ne']
  have hdmeas : Measurable (E.indicator fun K => deriv (H K) z) := by
    let q (i : ℕ) (K : ℝ) := (Hbar K (w i) - Hbar K z) / (w i - z)
    apply measurable_of_tendsto_metrizable (f := fun i => E.indicator (q i))
    · exact fun i => (((hbar _ (hw i)).sub (hbar _ hz)).div_const _).indicator hE
    · rw [tendsto_pi_nhds]
      intro K
      by_cases hK : K ∈ E
      · have hKi : K ∈ Icc 0 J := Ioo_subset_Icc_self (hEI hK)
        have hd := ((initial_transition_holomorphic hU hKi).2 z hz).hasDerivAt
        simp only [indicator_of_mem hK]
        refine (hd.tendsto_slope.comp hwlim).congr fun i => ?_
        change slope (chainInitialTransition U K) z (w i) = q i K
        change _ = ((if K ∈ Icc 0 J then H K (w i) else 0) -
          (if K ∈ Icc 0 J then H K z else 0)) / (w i - z)
        rw [ite_eq_left hKi, ite_eq_left hKi, slope_def_field]
      · simp only [indicator_of_notMem hK]
        exact tendsto_const_nhds
  let P := E.piecewise (fun K => -(E.indicator (fun t => V t z) K) /
    (z * E.indicator (fun t => deriv (H t) z) K)) (fun _ => 1)
  have hm : Measurable P :=
    (hVmeas.neg.div (measurable_const.mul hdmeas)).piecewise hE measurable_const
  suffices P = (fun K => p K z) by rwa [← this]
  funext K
  by_cases hK : K ∈ E
  · simp only [P, piecewise_eq_of_mem _ _ _ hK, indicator_of_mem hK, hrel K hK z hz, neg_neg, H]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hz0
      (initial_transition_deriv_ne_zero hU (Ioo_subset_Icc_self (hEI hK)) hz))
  · simp [P, hK, hpout K hK]

theorem chainDriving : Specs.YeChenExp.CDriving.chainDriving_type := by
  intro n Ω U hΩ hU
  classical
  obtain ⟨E, hE, hEI, hEae, good⟩ := chainVelocity hΩ hU
  choose Vgood pgood hvhol hphol hp0 hrel hV hright using fun K : E => good K K.property
  let V (K : ℝ) := if h : K ∈ E then Vgood ⟨K, h⟩ else fun _ => 0
  let p (K : ℝ) := if h : K ∈ E then pgood ⟨K, h⟩ else fun _ => 1
  have hpout (K : ℝ) (hK : K ∉ E) : p K = fun _ => 1 := dite_eq_right hK
  have hp (K : ℝ) : HolomorphicOn unitDisk (p K) ∧ p K 0 = 1 ∧
      ∀ z ∈ unitDisk, 0 ≤ (p K z).re := by
    by_cases hK : K ∈ E
    · simpa only [p, dite_eq_left hK] using
        ⟨hphol ⟨K, hK⟩, hp0 ⟨K, hK⟩, fun z hz => (hrel ⟨K, hK⟩ z hz).1⟩
    · rw [hpout K hK]
      exact ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_const _⟩, rfl,
        fun _ _ => by simp⟩
  have hm (z : ℂ) (hz : z ∈ unitDisk) : Measurable (fun K => p K z) := by
    apply velocity_measurable hΩ hU hE hEI (V := V) (fun K => (hp K).2.1) hpout
    · intro K hK z hz
      simpa only [p, V, dite_eq_left hK] using (hrel ⟨K, hK⟩ z hz).2
    · intro K hK
      simpa only [V, dite_eq_left hK] using hV ⟨K, hK⟩
    · exact hz
  have representation (K : ℝ) :
      ∃! m : ProbabilityMeasure Circle, ∀ z ∈ unitDisk,
        p K z = ∫ ξ : Circle, complexKernel z ξ ∂(m : Measure Circle) :=
    herglotz_representation (p K) (hp K).1 (hp K).2.2 (hp K).2.1
  let arc : ProbabilityMeasure Circle := ⟨circleArcMeasure, circleArcMeasure_isProbability⟩
  let μ := E.piecewise (fun K => (representation K).exists.choose) (fun _ => arc)
  have μgood (K : ℝ) (hK : K ∈ E) : μ K = (representation K).exists.choose :=
    E.piecewise_eq_of_mem _ _ hK
  have μout (K : ℝ) (hK : K ∉ E) : μ K = arc :=
    E.piecewise_eq_of_notMem _ _ hK
  have hr (K : ℝ) (z : ℂ) (hz : z ∈ unitDisk) :
      p K z = ∫ ξ : Circle, complexKernel z ξ ∂(μ K : Measure Circle) := by
    by_cases hK : K ∈ E
    · rw [μgood K hK]
      exact (representation K).exists.choose_spec z hz
    · rw [μout K hK, hpout K hK]
      exact (arc_herglotz hz).symm
  have hweak := driving_weakly_measurable (fun K => (hp K).1) hm hr
  let ν : ChainDrivingKernel := ⟨fun K => (μ K : Measure Circle), driving_measure_measurable hweak⟩
  have hν : IsChainDrivingProbability ν :=
    ⟨fun K => inferInstanceAs (IsProbabilityMeasure (μ K : Measure Circle))⟩
  refine ⟨E, p, ν, hE, hEI, hEae, hν, ?_, ?_, ?_, ?_, hm, hweak⟩
  · intro K hK
    exact ⟨V K, by simpa [V, hK] using hvhol ⟨K, hK⟩,
      fun z hz => by simpa [V, p, hK] using (hrel ⟨K, hK⟩ z hz).2,
      by simpa [V, hK] using hV ⟨K, hK⟩, by simpa [p, hK] using hright ⟨K, hK⟩⟩
  · exact fun K => ⟨(hp K).1, (hp K).2.1,
      fun z hz => ⟨(hp K).2.2 z hz, hr K z hz⟩⟩
  · intro K m hrep
    let m' : ProbabilityMeasure Circle := m
    change (m' : Measure Circle) = (μ K : Measure Circle)
    have hrep' : ∀ z ∈ unitDisk,
        p K z = ∫ ξ : Circle, complexKernel z ξ ∂(m' : Measure Circle) := hrep
    exact congrArg ProbabilityMeasure.toMeasure ((representation K).unique hrep' (hr K))
  · intro K hK
    refine ⟨hpout K hK, ?_⟩
    change (μ K : Measure Circle) = _
    rw [μout K hK]
    rfl

theorem chainDrivingMeasure_integrals : Specs.YeChenExp.CDriving.chainDrivingMeasure_integrals_type := by
  intro J ν hν
  let : IsMarkovKernel ν := hν
  have hmass : chainTimeMeasure J univ = ENNReal.ofReal J := by
    simp [chainTimeMeasure, Specs.YeChenExp.CChainDef.chainTimeMeasure, Real.volume_Icc]
  let : IsFiniteMeasure (chainTimeMeasure J) := ⟨hmass ▸ ENNReal.ofReal_lt_top⟩
  change IsFiniteMeasure ((chainTimeMeasure J).compProd ν) ∧ _
  refine ⟨inferInstance, (Measure.compProd_apply_univ).trans hmass, ?_, ?_⟩
  · exact fun _ hf => Measure.lintegral_compProd hf
  · exact fun _ hf => Measure.integral_compProd hf

end YeChenExp
